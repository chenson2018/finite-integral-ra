/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_45 of $2997_{3013}$

The board of the chart 45 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_45.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_45. -/
def board8_45 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0xb1ac841908318c1b, 0x6818de37906318c6,
        0xc6420c6304d6b5ad, 0x8c6478c6b1ad6422, 0x18c131ad6b5ad0f7, 0xf1ad642116b20c83,
        0x635ad6b5a1ef1bde, 0x16b22c8b20c6304c, 0xad6b40c6f7bdeb21, 0x22c6318c1318c8b5,
        0x87bdef78c8b22c8b, 0x6304c632116b5ad6, 0xc831ac8b22d6318c, 0x8c841ad6b5ad0f7b,
        0x22d6318c63190131, 0x45ad6b5a06323c6f, 0x6b1ac630506320c6, 0xdef190837bc6318d,
        0xbc1318c6b22c8f7b, 0x7bdef78def78c637, 0x31ac8b22def7bde3, 0xe37bc637bc6307c6,
        0xd641bdef7bc6f7bd, 0xbc6f1bc137ac6322, 0x7bdef78def7bc6f1, 0x307c6318d6b2116b,
        0xef1bdef7bdef18c6, 0xc6b1ac8b22c6f7bd, 0xbdef7bc6f18c131b, 0x22d6418def7bde37,
        0xf7bc6f04c6f78d63, 0x6b1bdef7bc6f7bc6, 0xc1f18c6378d6b211, 0xbdef78def7bdef18,
        0x1bc6f1ac8b22c637, 0xf1bdef1bdef04c6f, 0xe322c8b18c6f7bde, 0xc6f7bc1f1bc6f1bd,
        0x8def791ef7bde37b, 0x87def7bdef78c6f1, 0x47bdef7bc6ffffff, 0xef7bc637bc637bde,
        0xdef78dffffe1ffbd, 0xbdef7bc8f7bc637b, 0x1bfff87fff1bc6f7, 0x323def18def7bdef,
        0x1fffe6f7bdef7bde, 0xc6f78def7bde37fe, 0xfdef7bdef7bc837b, 0x1bdef7bc6307ffff,
        0xf7bdef7906f78def, 0x137fffffbde]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x100d80, 0x0, 0x4066000000, 0x0, 0x7280000000000, 0x0, 0xa000000000000000, 0x32, 0x0,
        0xaa0080, 0x0, 0x8a003000000, 0x0, 0x22010c0000000000, 0x0, 0x2400000000000000, 0x18001])⟩

/-- A part of `db8_45`. -/
def db8_45_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x2ae2d28))
      (.leaf 0x512e1cb08b)) (.fork (.leaf 0x50641ae0af) (.leaf 0x18c0bd1))) (.fork (.fork (.fork
      (.leaf 0x213d09c) (.leaf 0x21760ad)) (.leaf 0x167084f3df182c78f)) (.fork (.leaf 0x431d87ebe5)
      (.leaf 0x4255ca2d2f)))) (.fork (.fork (.fork (.fork (.leaf 0x1836c15) (.leaf 0x186091))
      (.leaf 0x5dfe83340f)) (.fork (.leaf 0x5994f5678d) (.leaf 0x77e))) (.fork (.fork
      (.leaf 0xb2b5952ca5650) (.leaf 0x54f2370aeb)) (.fork (.leaf 0x4255ca2e29)
      (.leaf 0x844b51c1960b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11608ae)
      (.leaf 0x84534a580e08f)) (.leaf 0x50b66172cf)) (.fork (.leaf 0x5e241c20cd)
      (.leaf 0x1d5ecf73ef1d2ea12))) (.fork (.fork (.leaf 0x25cf2e5) (.leaf 0x9724b421049b5)) (.fork
      (.leaf 0x4205a36d07) (.leaf 0x4b5dc9e783)))) (.fork (.fork (.fork (.fork (.leaf 0x1d0ee81)
      (.leaf 0x1571)) (.leaf 0x6c6ed27675)) (.fork (.leaf 0x5ec54329dd)
      (.leaf 0x14276adb509a80bc5))) (.fork (.fork (.leaf 0x429c19608f)
      (.leaf 0x284140c9fc4b31802778)) (.fork (.leaf 0x4fe5ee2f67) (.leaf 0x2416bf3)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1df8ef4778) (.leaf 0x5039ea8d5b))
      (.leaf 0x4c063bf1a3)) (.fork (.leaf 0x553c1d60b9) (.leaf 0x1448a103d99c8e89a))) (.fork (.fork
      (.fork (.leaf 0x8dd46e236d1b4) (.leaf 0x10c1)) (.leaf 0x8ae45222690f8843)) (.fork
      (.leaf 0x2f66c61) (.leaf 0x117c8aa)))) (.fork (.fork (.fork (.fork (.leaf 0x1a66d2f)
      (.leaf 0x457229113487c)) (.leaf 0x5e1ea8752f)) (.fork (.leaf 0x50c51ba8a1)
      (.leaf 0x39b1c88e30))) (.fork (.fork (.leaf 0xbda5ecaf617ae) (.leaf 0x2781370979)) (.fork
      (.leaf 0x62e5d0ee73) (.leaf 0x6ab3509a5cd1a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1430a16) (.leaf 0x5016116e47)) (.leaf 0x549e80b3fb)) (.fork (.leaf 0x396cf1e749)
      (.leaf 0x356962c0e1))) (.fork (.fork (.leaf 0xa1850ba85942a) (.leaf 0x1664aa150821749f1))
      (.fork (.leaf 0x508daaed25) (.leaf 0x5eba84f422a07b911a8ed29)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f0cf84) (.leaf 0x1542)) (.leaf 0x1d0c749)) (.fork (.leaf 0x2caaaf9)
      (.leaf 0xb4755b28950e4))) (.fork (.fork (.leaf 0x4b841820a3) (.leaf 0x2881418a02348d13877a))
      (.fork (.leaf 0x46b6117077) (.leaf 0xb8))))))

/-- A part of `db8_45`. -/
def db8_45_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac0d4) (.leaf 0x1ab6d28))
      (.leaf 0x55b61cb095)) (.fork (.leaf 0x54941820b7) (.leaf 0x9054789c629ae))) (.fork (.fork
      (.fork (.leaf 0x217b0bb) (.leaf 0x1527)) (.leaf 0x19d685e3e69aac7ad)) (.fork
      (.leaf 0x2656c61) (.leaf 0x2806f7a60a030415e08e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a20d0e) (.leaf 0xa154252116f68694b01c1820ad)) (.leaf 0x6c5689342b)) (.fork
      (.leaf 0x427d16287f) (.leaf 0xe68))) (.fork (.fork (.leaf 0x2cd3667) (.leaf 0xb1f)) (.fork
      (.leaf 0x4b85cb2e3b) (.leaf 0x676aaa530e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1304980) (.leaf 0x83fb89da0acf3)) (.leaf 0x55b66532d9)) (.fork (.leaf 0x6c5c2120eb)
      (.leaf 0x3d99c88d226002268ef00af))) (.fork (.fork (.leaf 0x2831416)
      (.leaf 0x2ca152ea064299cc49e1)) (.fork (.leaf 0x468da36d11) (.leaf 0x1667a13c301c88d5a))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ec6f5f) (.leaf 0x2cd142785442998348a0))
      (.leaf 0x13fc71f)) (.fork (.leaf 0x23d6b21) (.leaf 0xb374271ef4c14))) (.fork (.fork
      (.leaf 0x472c19a09b) (.leaf 0xb3459525c8c15)) (.fork (.leaf 0x512df86f69)
      (.leaf 0x1440a0c5011a4689c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ac854)
      (.leaf 0x55ae81c091)) (.leaf 0x596e3a71bf)) (.fork (.leaf 0x599c1c20c3)
      (.leaf 0x168cb323de9cb68ae))) (.fork (.fork (.leaf 0x8f647aa3d11e6) (.leaf 0x34c9a50981))
      (.fork (.leaf 0x391da4acf3) (.leaf 0xa98d4967f7095844b93c16e08f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1c64e30) (.leaf 0xaa2b0181860ad)) (.leaf 0x6c6eae3553)) (.fork
      (.leaf 0x47b53fe9af) (.leaf 0xc6b5ed2414b3e))) (.fork (.fork (.leaf 0x41fc14608f)
      (.leaf 0x10bc8544252100be3)) (.fork (.leaf 0x42edf32f49) (.leaf 0x55c2ad956a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x17a0bce) (.leaf 0x4302159084)) (.leaf 0x55ae8933f9))
      (.fork (.leaf 0x4c04f5a771) (.leaf 0xe83))) (.fork (.fork (.leaf 0x2a89542)
      (.leaf 0x168eab6512a1c8a19)) (.fork (.leaf 0x315ad5b) (.leaf 0x4249c9e0b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x210707f) (.leaf 0xe50)) (.leaf 0x285908a7b4349180477f)) (.fork
      (.leaf 0x389d7c6bcf) (.leaf 0x42741720af))) (.fork (.fork (.leaf 0x4ca42120a5)
      (.leaf 0x1b10c5c59d1ac28dc)) (.fork (.leaf 0x4cb61d3085) (.leaf 0x550e5ae783))))))

/-- A part of `db8_45`. -/
def db8_45_2 : Bank ℕ :=
  .fork db8_45_0 db8_45_1

/-- A part of `db8_45`. -/
def db8_45_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x2a6340e))
      (.leaf 0x54c6153095)) (.fork (.leaf 0x50b41d60af) (.leaf 0x10e485e3d29c5287e))) (.fork (.fork
      (.fork (.leaf 0x215b0a7) (.leaf 0x42f60fe0ad)) (.leaf 0xbcb42b1a8c799)) (.fork
      (.leaf 0x474d852bed) (.leaf 0x59aa84d0c0)))) (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0)
      (.leaf 0x55c6846c07)) (.leaf 0x5ec689740f)) (.fork (.leaf 0x36267d9) (.leaf 0x156f))) (.fork
      (.fork (.leaf 0xb3559a2ccd664) (.leaf 0xc57509a3c4b11)) (.fork (.leaf 0x46b5c8ee33)
      (.leaf 0x153185e3911a480b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11888c2)
      (.leaf 0x5015ed0d2960122801860ad)) (.leaf 0x54c65db2d9)) (.fork (.leaf 0x5ec42120cd)
      (.leaf 0x5f926b8ed4099))) (.fork (.fork (.leaf 0x27f53f8) (.leaf 0x59521549db)) (.fork
      (.leaf 0x4255a5ed07) (.leaf 0x4c9a5fd08471da6d136476f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e96f49) (.leaf 0x2d1d68c996cb8a5c10a88533569a8e8a0)) (.leaf 0x6c6f1af8b9)) (.fork
      (.leaf 0x2156ac7) (.leaf 0x2fc935c76a))) (.fork (.fork (.leaf 0x438c20e08f)
      (.leaf 0x284540e9fd4b3980677a)) (.fork (.leaf 0x5035f0af67) (.leaf 0x3622e9b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0xf447a0) (.leaf 0x168eb4659adf02e5b))
      (.leaf 0x512e40f1ad)) (.fork (.leaf 0x594c19a0c3) (.leaf 0x156aaa13dc1ca28a4))) (.fork (.fork
      (.fork (.leaf 0x8f147823bd1dc) (.leaf 0x1422)) (.leaf 0x57c2bb958c96f)) (.fork
      (.leaf 0x38c5a1ecf1) (.leaf 0x54c612b0893a3837c16e08f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ab6d55) (.leaf 0x2f13527a1042a0f06091)) (.leaf 0x5ec6adb531)) (.fork
      (.leaf 0x596d1868af) (.leaf 0x117c8a0))) (.fork (.fork (.leaf 0xced67633ad9d4)
      (.leaf 0xd566a134b9a34bc7)) (.fork (.leaf 0x422ded2f4b) (.leaf 0x4cb2651326))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c59624b10) (.leaf 0x55c6a8b3f8713b05580e08f))
      (.leaf 0x550e8433f9)) (.fork (.leaf 0x4b64f0a771) (.leaf 0x1b19))) (.fork (.fork
      (.leaf 0x2897449) (.leaf 0x168cab551221c4a17)) (.fork (.leaf 0x55c5b06d33)
      (.leaf 0x9fdc256112e51)))) (.fork (.fork (.fork (.fork (.leaf 0x1f84fc0) (.leaf 0x1421))
      (.leaf 0x9874211ec4771)) (.fork (.leaf 0x31aab3f) (.leaf 0x4fee13a0af))) (.fork (.fork
      (.leaf 0x4bfc1be0a3) (.leaf 0xcf762bacd4d55)) (.fork (.leaf 0x4b6612b081)
      (.leaf 0x156ca1050367f2f66722346180089a))))))

/-- A part of `db8_45`. -/
def db8_45_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0x281cf69))
      (.leaf 0x62be1830b7)) (.fork (.leaf 0x54ec1ae0b9) (.leaf 0x13289803d79c769b4))) (.fork (.fork
      (.fork (.leaf 0x874439a1c90e2) (.leaf 0x91)) (.leaf 0x50e25a089d)) (.fork (.leaf 0x2adec61)
      (.leaf 0x431da0ebe5)))) (.fork (.fork (.fork (.fork (.leaf 0x1a52d23)
      (.leaf 0x1571a1042241820ad)) (.leaf 0x59bea9b525)) (.fork (.leaf 0x23728ab)
      (.leaf 0xa92c24dc9ee29))) (.fork (.fork (.leaf 0xb495a42d1d68c) (.leaf 0x18d6bda513a414b3f))
      (.fork (.leaf 0x5015cb6e47) (.leaf 0x1c880b7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26e13689b2) (.leaf 0x59beae2c07)) (.leaf 0x5e266032ed)) (.fork (.leaf 0x38f4ee2749)
      (.leaf 0x7c030695f00c1))) (.fork (.fork (.leaf 0x284f421) (.leaf 0x2cb953aa0c42c9cdc9eb))
      (.fork (.leaf 0x4feda5ed25)
      (.leaf 0x166aaa6508280b3fa97f4bae1250898403911c527ad08383a41c20af)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1eeef71) (.leaf 0x5996a8b525)) (.leaf 0xe8271433c97a0747)) (.fork
      (.leaf 0x2872b2b) (.leaf 0x19dbc5c509dc62b17))) (.fork (.fork (.leaf 0x4b3415a0a3)
      (.leaf 0x19dabcb554a61cc3d)) (.fork (.leaf 0x5945f0af7b) (.leaf 0x1f0cd424ee22e8f300cb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114289b) (.leaf 0x140e))
      (.leaf 0x676e3db1e3)) (.fork (.leaf 0x5a3c2120c3) (.leaf 0x2f64e65))) (.fork (.fork
      (.leaf 0x25a72cd) (.leaf 0xf7a7b83d99e90997)) (.fork (.leaf 0x3d2da0ecfd)
      (.leaf 0x54967f7095844b93c16e08f)))) (.fork (.fork (.fork (.fork (.leaf 0x1ca0e4e)
      (.leaf 0x2ae20ad)) (.leaf 0x62cecdf65b)) (.fork (.leaf 0x2886a13)
      (.leaf 0x120a874c2de15aac7))) (.fork (.fork (.leaf 0x424c16e08f) (.leaf 0x86042b2108be5))
      (.fork (.leaf 0x472df0ef55) (.leaf 0x6c6b62db14))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3019804c00) (.leaf 0x422dc8e0ad)) (.leaf 0x59be857403)) (.fork (.leaf 0x54bcf2e783)
      (.leaf 0x1551))) (.fork (.fork (.leaf 0x2aa754f) (.leaf 0x3519a50aa3)) (.fork
      (.leaf 0x4205c7ae29) (.leaf 0x27f20b7)))) (.fork (.fork (.fork (.fork (.leaf 0x2115088)
      (.leaf 0x15a091)) (.leaf 0x154e84a3dc9a5c785)) (.fork (.leaf 0x3d4d7dabd9)
      (.leaf 0x62bacced5a))) (.fork (.fork (.leaf 0x50141860af) (.leaf 0xfb0749)) (.fork
      (.leaf 0x501613f08b) (.leaf 0xa98d08e81af68))))))

/-- A part of `db8_45`. -/
def db8_45_5 : Bank ℕ :=
  .fork db8_45_3 db8_45_4

/-- A part of `db8_45`. -/
def db8_45_6 : Bank ℕ :=
  .fork db8_45_2 db8_45_5

/-- A part of `db8_45`. -/
def db8_45_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x1cdab16))
      (.leaf 0x549e13f095)) (.fork (.leaf 0x508c1c20af) (.leaf 0x3609ab4cf3))) (.fork (.fork (.fork
      (.leaf 0x21530a7) (.leaf 0x41fdc4ed05)) (.leaf 0xbcb42b1a8c797)) (.fork (.leaf 0x2372bf3)
      (.leaf 0xb32d516a4e0b9)))) (.fork (.fork (.fork (.fork (.leaf 0x30b9854c28)
      (.leaf 0x55c5ef4c07)) (.leaf 0x5e2684740f)) (.fork (.leaf 0x5e1cf56797) (.leaf 0xc60)))
      (.fork (.fork (.leaf 0x2caf653) (.leaf 0xb2b4711f00af5)) (.fork (.leaf 0x427dcb6e29)
      (.leaf 0x42241960b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x117e8b9)
      (.leaf 0x166fa92c27da52c07)) (.leaf 0x549e5c72d9)) (.fork (.leaf 0x5e4c1d60cd)
      (.leaf 0x2b1910408f))) (.fork (.fork (.leaf 0x26012fe) (.leaf 0x2ca152ea064299cc49db)) (.fork
      (.leaf 0x422da4ad07) (.leaf 0xa11503a7f52ce)))) (.fork (.fork (.fork (.fork
      (.leaf 0x74d3a61d2ce94) (.leaf 0x17aea24508a84140560122841860ad)) (.leaf 0x6c56f5f791))
      (.fork (.leaf 0x20f2ac7) (.leaf 0x18b8bda2c5d140882))) (.fork (.fork (.leaf 0x42ec1be08f)
      (.leaf 0x50925a0c01)) (.fork (.leaf 0x500def6f67) (.leaf 0x31aec2f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0x18d4c69482240d1d37a930a97e4bee))
      (.leaf 0x50363931ab)) (.fork (.leaf 0x55b42120b9) (.leaf 0xa275099c8e8a0))) (.fork (.fork
      (.fork (.leaf 0x23951c8) (.leaf 0x1667)) (.leaf 0x4552281104843)) (.fork (.leaf 0x389da0acf1)
      (.leaf 0xb2954c281d0a8)))) (.fork (.fork (.fork (.fork (.leaf 0x1a8ed43)
      (.leaf 0x5e26a86783)) (.leaf 0x5e46a9b52f)) (.fork (.leaf 0x549d1628a7)
      (.leaf 0x4205c52d07))) (.fork (.fork (.leaf 0xc5c62db1698b2) (.leaf 0xd566a134b9a34bc5))
      (.fork (.leaf 0x6c45d36e87) (.leaf 0x2a8a0b7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x155caac) (.leaf 0x5e1e7f00ad)) (.leaf 0x54c681f3fb)) (.fork (.leaf 0x482cfb276b)
      (.leaf 0x10e7))) (.fork (.fork (.leaf 0x2887441) (.leaf 0xb35509a1809f1)) (.fork
      (.leaf 0x2a7ad33) (.leaf 0xb2854ba8190a6)))) (.fork (.fork (.fork (.fork (.leaf 0x1f20f8e)
      (.leaf 0x508617408f)) (.leaf 0x130a8403d79a3476f)) (.fork (.leaf 0x315ab17)
      (.leaf 0x427e12a091))) (.fork (.fork (.leaf 0x4bac1960a3) (.leaf 0x287d416a0134a5134778))
      (.fork (.leaf 0x48161c7075) (.leaf 0xaa74251ee4d2e))))))

/-- A part of `db8_45`. -/
def db8_45_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210106) (.leaf 0x50167f6e47))
      (.leaf 0x5e2617b0a9)) (.fork (.leaf 0x54bc1960b7) (.leaf 0x9054789c669ae))) (.fork (.fork
      (.fork (.leaf 0x21830bd) (.leaf 0x1524)) (.leaf 0x2ca95b484b)) (.fork (.leaf 0x5065856c03)
      (.leaf 0x50925a0c06)))) (.fork (.fork (.fork (.fork (.leaf 0x1a36d19)
      (.leaf 0x14279fc34a41820ad)) (.leaf 0x757e89b443)) (.fork (.leaf 0x42b517e883)
      (.leaf 0xd8862e2ce88dc))) (.fork (.fork (.leaf 0xb3a59cace166e) (.leaf 0x18d6bda513a414b3b))
      (.fork (.leaf 0x4fedca2e47) (.leaf 0x85e3911a480b7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x135e9a9) (.leaf 0x42ee12608f)) (.leaf 0x5a4e65b2e7)) (.fork (.leaf 0x22bcf1a715)
      (.leaf 0x3dc9ca0d2e5752298f080b7))) (.fork (.fork (.leaf 0x2847421)
      (.leaf 0x2cb953aa0c42c9cdc9e5)) (.fork (.leaf 0x4bfdaaad19)
      (.leaf 0x6c52d1966eaa6508a8414059fccc2259f092844c2020fce44714b00980076f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1ed2f67) (.leaf 0x1665aa2d4968448a1)) (.leaf 0x2c8158c729)) (.fork
      (.leaf 0x4b9d5f2adb) (.leaf 0x676a180d5a))) (.fork (.fork (.leaf 0x47741be099)
      (.leaf 0xb3459525c8c17)) (.fork (.leaf 0x54bdf0af71) (.leaf 0x1ed0e4669230091380ad))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687d) (.leaf 0x281c0c1))
      (.leaf 0x5df63a71c9)) (.fork (.leaf 0x59c41d60c3) (.leaf 0xb4959a9f00e5b))) (.fork (.fork
      (.leaf 0x9694b4259d2cc) (.leaf 0x34c9a50983)) (.fork (.leaf 0x3945a5ecf3)
      (.leaf 0x55165b2785)))) (.fork (.fork (.fork (.fork (.leaf 0x1c8ce44) (.leaf 0x2846c06))
      (.leaf 0x5e26ccf653)) (.fork (.leaf 0x4c3d3fe9b9) (.leaf 0x1a8cd28))) (.fork (.fork
      (.leaf 0x422415a08f) (.leaf 0x10ba853424a0fcbe5)) (.fork (.leaf 0x46adecef53)
      (.leaf 0x5ed2f617ae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x17c8be2)
      (.leaf 0xaa250aa12908872334a580e0ad)) (.leaf 0x594e81f405)) (.fork (.leaf 0x5494f1a783)
      (.leaf 0x9fe))) (.fork (.fork (.leaf 0xaa95542a9d54c) (.leaf 0x22f914084b)) (.fork
      (.leaf 0x3aaed83) (.leaf 0x21240b7)))) (.fork (.fork (.fork (.fork (.leaf 0x2107081)
      (.leaf 0x21120ad)) (.leaf 0x154e84a3dc9a5c783)) (.fork (.leaf 0x396d82ebd1)
      (.leaf 0x7bd3dc1eccf48))) (.fork (.fork (.leaf 0x4fec1720af) (.leaf 0x2100e0)) (.fork
      (.leaf 0x4fee12b08b) (.leaf 0x156caa23dc9ed0d246012270f0a0af))))))

/-- A part of `db8_45`. -/
def db8_45_9 : Bank ℕ :=
  .fork db8_45_7 db8_45_8

/-- A part of `db8_45`. -/
def db8_45_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x282f40e))
      (.leaf 0x551617b095)) (.fork (.leaf 0x512420e0ad) (.leaf 0x12048ee3d49c629a8))) (.fork (.fork
      (.fork (.leaf 0x215b0a9) (.leaf 0x422c15a08f)) (.leaf 0xc5c42d985c7a3)) (.fork
      (.leaf 0x25a2c07) (.leaf 0x59968072d0849b0041820af)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19f8cfa) (.leaf 0x59d6849422845bdeded2d2960003ac1860ad)) (.leaf 0x6756857421))
      (.fork (.leaf 0x2106883) (.leaf 0xe63))) (.fork (.fork (.leaf 0x2cd3665)
      (.leaf 0x18b8bcb50c23d8b1b)) (.fork (.leaf 0x4b5dc9ee3b) (.leaf 0x6973491a0ccf2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x12dc96c) (.leaf 0x5015ed0e46694b0081860ad))
      (.leaf 0x55166032d9)) (.fork (.leaf 0x675c1d60e1) (.leaf 0x3d99c88d226002268ef00ad))) (.fork
      (.fork (.leaf 0x281d40c) (.leaf 0x2ca5530a0742a1cc89dd)) (.fork (.leaf 0x42f5aaed07)
      (.leaf 0x4b965a5084)))) (.fork (.fork (.fork (.fork (.leaf 0x1eaaf53)
      (.leaf 0x17aeb46512284f422a10501617509260104241860ad)) (.leaf 0x1d008e)) (.fork
      (.leaf 0x43a567eac7) (.leaf 0x5a4aae10e8))) (.fork (.fork (.leaf 0x4684146099)
      (.leaf 0x284140c9fc4b3180e778)) (.fork (.leaf 0x5065f22f69) (.leaf 0x142c8453da1a48c02))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1084840) (.leaf 0x281cd5b))
      (.leaf 0x554e3db1bb)) (.fork (.leaf 0x59741ae0c3) (.leaf 0x168cb323de9cb28ae))) (.fork (.fork
      (.leaf 0x23c31df) (.leaf 0x306980c979)) (.fork (.leaf 0x38f5a36cf3)
      (.leaf 0x1095844b94416e0af)))) (.fork (.fork (.fork (.fork (.leaf 0x1ac0d5e)
      (.leaf 0xab8a2841820ad)) (.leaf 0x635eae353f)) (.fork (.leaf 0x21569e1) (.leaf 0x1ab4b16)))
      (.fork (.fork (.leaf 0x33e99f2) (.leaf 0x3dd9ec4bdb)) (.fork (.leaf 0x429df0af49)
      (.leaf 0x5132895448))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x59f2cf1674b38)
      (.leaf 0x1571a01bde980e08f)) (.leaf 0x55368573f9)) (.fork (.leaf 0x4bb4f32771)
      (.leaf 0xe86))) (.fork (.fork (.leaf 0x2a6152e) (.leaf 0x1692ab8513a1d0a17)) (.fork
      (.leaf 0x2d22d83) (.leaf 0x4fee1240b7)))) (.fork (.fork (.fork (.fork (.leaf 0x842420a10107e)
      (.leaf 0x1c9e0af)) (.leaf 0x285c77b)) (.fork (.leaf 0x341d7cabc7) (.leaf 0xa93a2bd14e785)))
      (.fork (.fork (.leaf 0x4c241d20a3) (.leaf 0xcf762bacd4d57)) (.fork (.leaf 0x4b8e13f081)
      (.leaf 0x4225c8a0af))))))

/-- A part of `db8_45`. -/
def db8_45_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe90746) (.leaf 0x50167f708b))
      (.leaf 0x4b3e35b1a3)) (.fork (.leaf 0x55141c20b9) (.leaf 0x144aa113da1c8a89c))) (.fork (.fork
      (.fork (.leaf 0x23451a0) (.leaf 0x8e)) (.leaf 0x8b045322710fc841)) (.fork (.leaf 0x2cd2c1b)
      (.leaf 0x38a19e4bd0)))) (.fork (.fork (.fork (.fork (.leaf 0x1a5ed2d) (.leaf 0x4c3a108f62))
      (.leaf 0x5a36ad7525)) (.fork (.leaf 0x501516289d) (.leaf 0xb4655aa8910e2))) (.fork (.fork
      (.leaf 0x2efd77c) (.leaf 0x22f9154857)) (.fork (.leaf 0x549dcb6e51)
      (.leaf 0xa1050327f12cc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27a93cc9e4)
      (.leaf 0x845830415a08f)) (.leaf 0x635e65b2fb)) (.fork (.leaf 0x3944f0a749)
      (.leaf 0x3e11cc4d404ed22e0f2c0cd))) (.fork (.fork (.leaf 0x284f423)
      (.leaf 0x1666aa2508a1789ef)) (.fork (.leaf 0x503da86d25) (.leaf 0x599e180e44)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1f02f7b) (.leaf 0x2a8b420)) (.leaf 0xe8071333c179c749)) (.fork
      (.leaf 0x549d5eaaeb) (.leaf 0x2be15dcac6))) (.fork (.fork (.leaf 0x4b5c16e0a3)
      (.leaf 0x3f01a80c0)) (.fork (.leaf 0x5e1df32f85) (.leaf 0x281e0b7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11568a5) (.leaf 0x59be13e08e)) (.leaf 0x4fee5b32cf)) (.fork
      (.leaf 0x5dfc1ae0cd) (.leaf 0x6353158e6f))) (.fork (.fork (.leaf 0x25b12d6)
      (.leaf 0x9724b421049b3)) (.fork (.leaf 0x3e6daaecfd) (.leaf 0xa97cfe416e0af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x39a1cc8e62) (.leaf 0x550ea4e0af)) (.leaf 0x676eceb66b)) (.fork
      (.leaf 0x2ce69ff) (.leaf 0x158c882))) (.fork (.fork (.leaf 0x427418208f)
      (.leaf 0x8f146e97da76a)) (.fork (.leaf 0x4b9df02f63) (.leaf 0x23da9af))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x180ec03) (.leaf 0x1571aa23de980e0ad)) (.leaf 0x5a3e897405))
      (.fork (.leaf 0x550cf56783) (.leaf 0x779))) (.fork (.fork (.leaf 0x2ae356b)
      (.leaf 0xe6c7313911c60aad)) (.fork (.leaf 0x422dc8ee29) (.leaf 0x6aa3501a58d18)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2129092) (.leaf 0x784)) (.leaf 0x167084f3df182c78d)) (.fork
      (.leaf 0x4225802be3) (.leaf 0x3911ab48a0))) (.fork (.fork (.leaf 0x503c19a0af)
      (.leaf 0x2cf962caaf)) (.fork (.leaf 0x503e15308b) (.leaf 0x1c8a0af))))))

/-- A part of `db8_45`. -/
def db8_45_12 : Bank ℕ :=
  .fork db8_45_10 db8_45_11

/-- A part of `db8_45`. -/
def db8_45_13 : Bank ℕ :=
  .fork db8_45_9 db8_45_12

/-- A part of `db8_45`. -/
def db8_45_14 : Bank ℕ :=
  .fork db8_45_6 db8_45_13

/-- A part of `db8_45`. -/
def db8_45_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12208f) (.leaf 0xa06cbb659f1a3))
      (.leaf 0x549613b093)) (.fork (.leaf 0x50841be0ad) (.leaf 0x3609ab4cf1))) (.fork (.fork (.fork
      (.leaf 0x85642aa1510a6) (.leaf 0x1c20ad)) (.leaf 0x17908533e11a80797)) (.fork
      (.leaf 0x46b5806bef) (.leaf 0x5496126e4f)))) (.fork (.fork (.fork (.fork (.leaf 0x1836c17)
      (.leaf 0x509e180d29)) (.leaf 0x5e1e84340d)) (.fork (.leaf 0x599cf5a78f) (.leaf 0x144f)))
      (.fork (.fork (.leaf 0x2caf651) (.leaf 0xb2b4711f00af3)) (.fork (.leaf 0x4275cb2e27)
      (.leaf 0x85e42a2129080))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11628af)
      (.leaf 0x1654ada)) (.leaf 0x50c661f2d3)) (.fork (.leaf 0x5e441d20cb) (.leaf 0x3aace99)))
      (.fork (.fork (.leaf 0x25d92ea) (.leaf 0x9734b4a1089b5)) (.fork (.leaf 0x4225a46d05)
      (.leaf 0x5516a632d9)))) (.fork (.fork (.fork (.fork (.leaf 0x1d0ee83) (.leaf 0x5516a4a0af))
      (.leaf 0x67d6f63789)) (.fork (.leaf 0x67cd42e9ef) (.leaf 0x635f1710e9))) (.fork (.fork
      (.leaf 0x42a419a091) (.leaf 0x284540e9fd4b3980277a)) (.fork (.leaf 0x4fedee6f69)
      (.leaf 0x2d26c1b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782)
      (.leaf 0x9024771ea49a8)) (.leaf 0x4fee36f1ad)) (.fork (.leaf 0x55ac20e0b7)
      (.leaf 0x144aa113da1c8e89c))) (.fork (.fork (.fork (.leaf 0x23771b5) (.leaf 0xdf))
      (.leaf 0x8b045322710fc843)) (.fork (.leaf 0x635d8c2c2f) (.leaf 0x54c65b2785)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a8ed41) (.leaf 0x22ad142883)) (.leaf 0x5e26a8b531)) (.fork
      (.leaf 0x549515e8a5) (.leaf 0xf66722348980089a))) (.fork (.fork (.leaf 0x315f8ad)
      (.leaf 0xd546a034b1a30bc5)) (.fork (.leaf 0x33b2e87) (.leaf 0x5515ed20b7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1548aa2) (.leaf 0x5496116e47)) (.leaf 0x54be81b3f9)) (.fork
      (.leaf 0x21ce7d9) (.leaf 0x7d8))) (.fork (.fork (.leaf 0x285b42b)
      (.leaf 0x1666aa2508a1789f1)) (.fork (.leaf 0x509dab6d29)
      (.leaf 0xbc4d4c6a4f422a07cfe614f09272d39401820b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f0ef85) (.leaf 0x27f0e51)) (.leaf 0x130883f3d71a3076f)) (.fork (.leaf 0x59d5642af9)
      (.leaf 0x427e12ae29))) (.fork (.fork (.leaf 0x4b8c1860a5) (.leaf 0x2884d23)) (.fork
      (.leaf 0x478e18307b) (.leaf 0x2a632d9))))))

/-- A part of `db8_45`. -/
def db8_45_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf 0x284340e))
      (.leaf 0x59be18b09d)) (.fork (.leaf 0x549c1860b9) (.leaf 0x12048ee3d49c669a8))) (.fork (.fork
      (.fork (.leaf 0x21830bb) (.leaf 0xae)) (.leaf 0xced4301ab47ad)) (.fork (.leaf 0x500d82ac01)
      (.leaf 0x284c8a0)))) (.fork (.fork (.fork (.fork (.leaf 0x1a34d18) (.leaf 0x55c5ed0c07))
      (.leaf 0x6c5e89742d)) (.fork (.leaf 0x429d17287d) (.leaf 0x1797))) (.fork (.fork
      (.leaf 0x2cd7667) (.leaf 0x18d6bda513a414b39)) (.fork (.leaf 0x4fe5c9ee45)
      (.leaf 0x108172234b9a480b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x132c994)
      (.leaf 0xb37d495a52c07)) (.leaf 0x59d661f2e7)) (.fork (.leaf 0x229cf0a717)
      (.leaf 0x3da1c8cd246012270ef40af))) (.fork (.fork (.leaf 0xa135092845420)
      (.leaf 0x2ca5530a0742a1cc89e1)) (.fork (.leaf 0x4b65a5ed1b) (.leaf 0x1eecf62)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ed0f66) (.leaf 0x5ed2cd5668aa7551684f422a10422dc8a8a1))
      (.leaf 0x13fc721)) (.fork (.leaf 0x2412b3f) (.leaf 0x109f71333c182a749))) (.fork (.fork
      (.leaf 0x474c1aa099) (.leaf 0xb35595a5ccc15)) (.fork (.leaf 0x5495ef6f71)
      (.leaf 0x143ea0b5009a5289a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x22090fc87c) (.leaf 0x506680a89d)) (.leaf 0x59ae3c71c5)) (.fork (.leaf 0x59bc1d20c1)
      (.leaf 0x168eb333df1cb68b0))) (.fork (.fork (.leaf 0x905482240d204)
      (.leaf 0xd2e69234199e4983)) (.fork (.leaf 0x393da5acf1) (.leaf 0x54be5ae0b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1c78e3a) (.leaf 0xaa1d0827f00ad)) (.leaf 0x5dfecbb653)) (.fork
      (.leaf 0x25ca9b9) (.leaf 0x62e216cc2e))) (.fork (.fork (.leaf 0x420414a091)
      (.leaf 0x86042b2108be3)) (.fork (.leaf 0x438df82f49) (.leaf 0x59d2ce166e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17b4bd8) (.leaf 0xaa2508a1790b785642a2128d5a))
      (.leaf 0x55b68973fb)) (.fork (.leaf 0x513cfb277f) (.leaf 0x19d9))) (.fork (.fork
      (.leaf 0x2a8b543) (.leaf 0x1692ab8513a1d0a19)) (.fork (.leaf 0x31aad83)
      (.leaf 0x549e12ae51)))) (.fork (.fork (.fork (.fork (.leaf 0x210b07f) (.leaf 0x13f8))
      (.leaf 0x154c8493dc1a58783)) (.fork (.leaf 0x396582abcf) (.leaf 0xb3355128450bc))) (.fork
      (.fork (.leaf 0x4fe416e0ad) (.leaf 0x20c0de)) (.fork (.leaf 0x4fe6127089)
      (.leaf 0xa98d08e81ad18))))))

/-- A part of `db8_45`. -/
def db8_45_17 : Bank ℕ :=
  .fork db8_45_15 db8_45_16

/-- A part of `db8_45`. -/
def db8_45_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x281d1ab))
      (.leaf 0x550e177093)) (.fork (.leaf 0x50fc1fa0ad) (.leaf 0x8744301c52882))) (.fork (.fork
      (.fork (.leaf 0x21570a9) (.leaf 0x214c0ad)) (.leaf 0xc5c42d985c7a1)) (.fork
      (.leaf 0x482d8c2bf3) (.leaf 0x5a4acd4f80)))) (.fork (.fork (.fork (.fork (.leaf 0x19e6cf1)
      (.leaf 0xb3ad0ae84d424a1103ac1860ad)) (.leaf 0x634e897419)) (.fork (.leaf 0x36327d9)
      (.leaf 0x17b3))) (.fork (.fork (.leaf 0x2ccf665) (.leaf 0xc57509a3c4b13)) (.fork
      (.leaf 0x4b3dc8ee3d) (.leaf 0x10bc7b33911a8c0b7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x119c8cc) (.leaf 0xa02c276116e47)) (.leaf 0x550e5ff2d7)) (.fork (.leaf 0x62d41d60d7)
      (.leaf 0x5f926b8ed409b))) (.fork (.fork (.leaf 0x2809402) (.leaf 0x2ca152ea064299cc49dd))
      (.fork (.leaf 0x42edaaad05) (.leaf 0x4c9a5fd2d296841fdc7676f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ea8f52) (.leaf 0x284ed5b)) (.leaf 0x6c473df9db)) (.fork (.leaf 0x430562eac7)
      (.leaf 0x24171e0))) (.fork (.fork (.leaf 0x4394212091) (.leaf 0x50925a0c03)) (.fork
      (.leaf 0x503df0ef69) (.leaf 0x142a8443d99a44c00)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf587aa) (.leaf 0x5039ab6090)) (.leaf 0x54be3931b5)) (.fork
      (.leaf 0x596c1aa0c1) (.leaf 0x156caa23dc9ca28a6))) (.fork (.fork (.fork (.leaf 0x23c31dd)
      (.leaf 0x0)) (.leaf 0x306980c977)) (.fork (.leaf 0x38eda32cf1) (.leaf 0xa989e141c20b7))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ab6d57) (.leaf 0x5e1ea86783)) (.leaf 0x62deaa753d))
      (.fork (.leaf 0x5e1d19a8b9) (.leaf 0x42f612a091))) (.fork (.fork (.leaf 0x33df9ed)
      (.leaf 0x3dd9ec4bd9)) (.fork (.leaf 0x4275ef6f49) (.leaf 0x50c285942a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x5902c79638b1a) (.leaf 0xbc4d50ea5f2d7)) (.leaf 0x55168473fb))
      (.fork (.leaf 0x4bacf2e76f) (.leaf 0x1b04d5a))) (.fork (.fork (.leaf 0x2a4d524)
      (.leaf 0x168eab6512a1c8a17)) (.fork (.leaf 0x2caad47) (.leaf 0xf0a0b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x83d41e20ed074) (.leaf 0x393c15a08f)) (.leaf 0x285c779)) (.fork
      (.leaf 0x676d642b17) (.leaf 0xb32550a8410ba))) (.fork (.fork (.leaf 0x4c041c20a5)
      (.leaf 0xcf662b2cd0d57)) (.fork (.leaf 0x4b8613b07f) (.leaf 0x55c5a50d18))))))

/-- A part of `db8_45`. -/
def db8_45_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe54728) (.leaf 0xbbed03a806d5b))
      (.leaf 0x635e1d30b7)) (.fork (.leaf 0x550c1be0b7) (.leaf 0x1448a103d99c8a89a))) (.fork (.fork
      (.fork (.leaf 0x21cb0e3) (.leaf 0x10ba)) (.leaf 0x8ae45222690f8841)) (.fork (.leaf 0x2caac1b)
      (.leaf 0x16927373569a8ed33)))) (.fork (.fork (.fork (.fork (.leaf 0x1a52d25)
      (.leaf 0x2f13545a93d082150091)) (.leaf 0x59c6a9f527)) (.fork (.leaf 0x25a28a1)
      (.leaf 0xa01c27e1120ad))) (.fork (.fork (.leaf 0x2d2768f) (.leaf 0x22f9154855)) (.fork
      (.leaf 0x5495cb2e4f) (.leaf 0x217a0b7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27813b89da) (.leaf 0x1571845b00015e08f)) (.leaf 0x5ec66532ed)) (.fork
      (.leaf 0x393cf06747) (.leaf 0x3e19cc8d424ee22e8f300cb))) (.fork (.fork (.leaf 0x284b423)
      (.leaf 0x1664aa150821749ef)) (.fork (.leaf 0x5035a82d23) (.leaf 0xb33d09e180e44)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1eeef73) (.leaf 0x2a8b525)) (.leaf 0x1d0c747)) (.fork
      (.leaf 0x289ab3f) (.leaf 0xb384279ef8c16))) (.fork (.fork (.leaf 0x4b3c15e0a5)
      (.leaf 0x19dabcb554a61cc3f)) (.fork (.leaf 0x5dfdf22f87) (.leaf 0x1f08d404ed22e0f2c0cd))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114289d) (.leaf 0x140d))
      (.leaf 0x6c5640b1e7)) (.fork (.leaf 0x5df41aa0cb) (.leaf 0x6353158e6d))) (.fork (.fork
      (.leaf 0x25a72cf) (.leaf 0x237d1b48d541d1c609af)) (.fork (.leaf 0x3e65aaacfb)
      (.leaf 0x152584ac22416e0af)))) (.fork (.fork (.fork (.fork (.leaf 0x1cb4e58)
      (.leaf 0xaa1d4961740af)) (.leaf 0x675ece3667)) (.fork (.leaf 0x2aa29ff)
      (.leaf 0x43a2180882))) (.fork (.fork (.leaf 0x4254172091) (.leaf 0x4782370bed)) (.fork
      (.leaf 0x474df1ef53) (.leaf 0x241676b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x180ec01) (.leaf 0x500e1120ad)) (.leaf 0x59c685b405)) (.fork (.leaf 0x54c4f32785)
      (.leaf 0x1673))) (.fork (.fork (.leaf 0xab855baad956a) (.leaf 0x3519a50aa5)) (.fork
      (.leaf 0x4225c8ae27) (.leaf 0x1ca20b7)))) (.fork (.fork (.fork (.fork (.leaf 0x2117089)
      (.leaf 0x783)) (.leaf 0x166e84e3de982878d)) (.fork (.leaf 0x41d57dabe3)
      (.leaf 0x18aec5659aacd0d55))) (.fork (.fork (.leaf 0x50341960ad) (.leaf 0x2cf962caad)) (.fork
      (.leaf 0x503614f089) (.leaf 0xa245081ecc89a))))))

/-- A part of `db8_45`. -/
def db8_45_20 : Bank ℕ :=
  .fork db8_45_18 db8_45_19

/-- A part of `db8_45`. -/
def db8_45_21 : Bank ℕ :=
  .fork db8_45_17 db8_45_20

/-- A part of `db8_45`. -/
def db8_45_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x140d9fcb559aa8d23))
      (.leaf 0x54be14f093)) (.fork (.leaf 0x50ac1d20ad) (.leaf 0x8744301c4e882))) (.fork (.fork
      (.fork (.leaf 0x21570a7) (.leaf 0x284c0ad)) (.leaf 0x17928543e19a84799)) (.fork
      (.leaf 0x4715836bf3) (.leaf 0xb32d5141720af)))) (.fork (.fork (.fork (.fork (.leaf 0x187cc3c)
      (.leaf 0xa11b4a580e091)) (.leaf 0x5ebe89340d)) (.fork (.leaf 0x5e24f5a799) (.leaf 0x132b)))
      (.fork (.fork (.leaf 0x2cb965a) (.leaf 0xb2b4711f00af9)) (.fork (.leaf 0x4685c76e31)
      (.leaf 0x2a6308a7b3b8eda480b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x117e8bb)
      (.leaf 0x165ca9d5062164e6e)) (.leaf 0x54be5d72d7)) (.fork (.leaf 0x5ebc20e0cb)
      (.leaf 0x2b19104091))) (.fork (.fork (.leaf 0x9964caa651326) (.leaf 0x2ca5530a0742a1cc89db))
      (.fork (.leaf 0x424da5ad05) (.leaf 0x9694b420fe9b5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e94f48) (.leaf 0x13c09b8)) (.leaf 0x676f1738af)) (.fork (.leaf 0x42155b6ac7)
      (.leaf 0x635af6920a))) (.fork (.fork (.leaf 0x42f41c2091) (.leaf 0x284140c9fc4b31806778))
      (.fork (.leaf 0x5015efaf69) (.leaf 0x3172e73)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf30796) (.leaf 0x5039f00d5b)) (.leaf 0x50663ab1ad)) (.fork (.leaf 0x59441960c1)
      (.leaf 0x156caa23dc9c9e8a6))) (.fork (.fork (.fork (.leaf 0x23a91d2) (.leaf 0xe0))
      (.leaf 0x57c2bb958c96d)) (.fork (.leaf 0x38a5a0ecf3) (.leaf 0x2a635257279d241c20b7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3569aacd54) (.leaf 0x549dca2785)) (.leaf 0x5ebead752f)) (.fork
      (.leaf 0x54c51768a7) (.leaf 0x2158d46))) (.fork (.fork (.leaf 0xc6b63531a58d0)
      (.leaf 0xd546a034b1a30bc7)) (.fork (.leaf 0x4225ecef49) (.leaf 0x43a21c90e2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2be15e8af2) (.leaf 0x1668a13cb4a5a10a884a356982a89d))
      (.leaf 0x54ee8333fb)) (.fork (.leaf 0x4b5cf0676f) (.leaf 0x1b13))) (.fork (.fork
      (.leaf 0xa275132895448) (.leaf 0x2ce154ea164319d049ff)) (.fork (.leaf 0x5515aaed2f)
      (.leaf 0x849422416e0af)))) (.fork (.fork (.fork (.fork (.leaf 0x1f34f98) (.leaf 0x27f0091))
      (.leaf 0x9874211ec476f)) (.fork (.leaf 0x316eb21) (.leaf 0x50167f60af))) (.fork (.fork
      (.leaf 0x4bb419a0a5) (.leaf 0xcf662b2cd0d55)) (.fork (.leaf 0x4b3611307f)
      (.leaf 0x2a63423a06bda1a5cd1b))))))

/-- A part of `db8_45`. -/
def db8_45_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x281ce47))
      (.leaf 0x5ed61d30ad)) (.fork (.leaf 0x54c419a0b9) (.leaf 0x132697f3d71c769b2))) (.fork (.fork
      (.fork (.leaf 0x218d0c4) (.leaf 0xe45)) (.leaf 0x2ca95b484d)) (.fork (.leaf 0x284ac07)
      (.leaf 0x849c22415e08f)))) (.fork (.fork (.fork (.fork (.leaf 0x34a1a48d22)
      (.leaf 0x2ae2c07)) (.leaf 0x594ea63527)) (.fork (.leaf 0x42f519e87f) (.leaf 0x1640ac6)))
      (.fork (.fork (.leaf 0x2ce366f) (.leaf 0xb3d)) (.fork (.leaf 0x500dcb2e45)
      (.leaf 0x42f1c880b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x135e9ab)
      (.leaf 0x156aa25830415e08f)) (.leaf 0x5e1e5ff2eb)) (.fork (.leaf 0x38ecede747)
      (.leaf 0x3df1cb4c1657a22c0f1c0c1))) (.fork (.fork (.leaf 0x284b421)
      (.leaf 0x2cb953aa0c42c9cdc9e7)) (.fork (.leaf 0x4fe5a5ad23) (.leaf 0x85d429a12507e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ee6f71) (.leaf 0xb32d516a4b422)) (.leaf 0x2c8158c72b)) (.fork
      (.leaf 0x284ab17) (.leaf 0xc5c50c23d8b20))) (.fork (.fork (.leaf 0x47a41d609b)
      (.leaf 0xb35595a5ccc17)) (.fork (.leaf 0x54c5f0ef73) (.leaf 0x1ed0e4669230091380af))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687f) (.leaf 0x281cc1b))
      (.leaf 0x634640b1d3)) (.fork (.leaf 0x5a3420e0c1) (.leaf 0x2f64e63))) (.fork (.fork
      (.leaf 0x25a32cd) (.leaf 0xf7a7b83d99e90995)) (.fork (.leaf 0x3d25a0acfb)
      (.leaf 0x5495c9e783)))) (.fork (.fork (.fork (.fork (.leaf 0x1c8ee45)
      (.leaf 0x59c2a89525603228415a08f)) (.leaf 0x5ed6d27657)) (.fork (.leaf 0x285e9ff)
      (.leaf 0x22a9140882))) (.fork (.fork (.leaf 0x422c15e091) (.leaf 0x10bc8544252100be5)) (.fork
      (.leaf 0x46b5ed2f55) (.leaf 0x676b3ad9d4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fc97dcbec) (.leaf 0x2ae35447bd391980e0ad)) (.leaf 0x5976833405)) (.fork
      (.leaf 0x549cf1e785) (.leaf 0x142f))) (.fork (.fork (.leaf 0x2aa754d) (.leaf 0x22f914084d))
      (.fork (.leaf 0x41fdc76e27) (.leaf 0x2a4a0b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x210b081) (.leaf 0xa93c2a0f06091)) (.leaf 0x154c8493dc1a58785)) (.fork
      (.leaf 0x3d2d7cabdb) (.leaf 0xc5762b2cced57))) (.fork (.fork (.leaf 0x500c1820ad)
      (.leaf 0xfb0747)) (.fork (.leaf 0x500e13b089) (.leaf 0x508da4ad1a))))))

/-- A part of `db8_45`. -/
def db8_45_24 : Bank ℕ :=
  .fork db8_45_22 db8_45_23

/-- A part of `db8_45`. -/
def db8_45_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x4bb63960cd))
      (.leaf 0x55ae1c7093)) (.fork (.leaf 0x512c2120af) (.leaf 0x12068ef3d51c629aa))) (.fork (.fork
      (.fork (.leaf 0x216f0b3) (.leaf 0xad)) (.leaf 0xced4301ab47ab)) (.fork (.leaf 0x25cac1b)
      (.leaf 0x1834c06)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04) (.leaf 0x55c580e090))
      (.leaf 0x676e863427)) (.fork (.leaf 0x424d14a87d) (.leaf 0xe65))) (.fork (.fork
      (.leaf 0x2cd7665) (.leaf 0x18b8bcb50c23d8b1d)) (.fork (.leaf 0x4b65ca2e3d)
      (.leaf 0x85e3911a8c0b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12f0976)
      (.leaf 0x1b1aa24d0ac1d60ad)) (.leaf 0x55ae64f2d7)) (.fork (.leaf 0x6c5420e0e9)
      (.leaf 0x3da1c8cd246012270ef40ad))) (.fork (.fork (.leaf 0x281f40d) (.leaf 0x59521549dd))
      (.fork (.leaf 0x431dac2d07) (.leaf 0x4c2259f08984041f9ec6e44714b00980076f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1ec6f5d) (.leaf 0x2a8b531)) (.leaf 0x1d4090)) (.fork (.leaf 0x23c2b17)
      (.leaf 0xaa64249ee0d2c))) (.fork (.fork (.leaf 0x46ac15a099) (.leaf 0x284540e9fd4b3980e77a))
      (.fork (.leaf 0x508df36f69) (.leaf 0xb38553a8590c6)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x109884a) (.leaf 0x281c0e1)) (.leaf 0x55c64171bb)) (.fork (.leaf 0x59941be0c1)
      (.leaf 0xb4959a9f00e59))) (.fork (.fork (.leaf 0x23c71e1) (.leaf 0xd2e69234199e4981)) (.fork
      (.leaf 0x3915a46cf1) (.leaf 0x1531a92b93c1c20b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c50e26) (.leaf 0x55c41820ad)) (.leaf 0x6c56ad754d)) (.fork (.leaf 0x23729af)
      (.leaf 0x84ec225c8ee27))) (.fork (.fork (.leaf 0x1b1ad8c6c5b629b12)
      (.leaf 0x10ba853424a0fcbe3)) (.fork (.leaf 0x42a5f0ef4b) (.leaf 0x554aa9d54c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x178cbc4) (.leaf 0xab8bde980e08f)) (.leaf 0x553e85b3fb))
      (.fork (.leaf 0x4bfcf5676f) (.leaf 0xe81))) (.fork (.fork (.leaf 0xa9f54f2a75538)
      (.leaf 0x168cab551221c4a19)) (.fork (.leaf 0x5ed5b06d47)
      (.leaf 0x15319fd4b6617b0927279eb420e0eb070833415e08f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x210307f) (.leaf 0xe4f)) (.leaf 0x28550887b3348980077f)) (.fork (.leaf 0x357d87abc5)
      (.leaf 0x9fc82e415e091))) (.fork (.fork (.leaf 0x4c9c20e0a3) (.leaf 0x1b10c5c59d1abe8dc))
      (.fork (.leaf 0x4ca61cb081) (.leaf 0x1423a06bd99a300af))))))

/-- A part of `db8_45`. -/
def db8_45_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xee076e) (.leaf 0x595a388f80))
      (.leaf 0x4bb63971a3)) (.fork (.leaf 0x55341d20b7) (.leaf 0xa275099c8a8a0))) (.fork (.fork
      (.fork (.leaf 0x23591aa) (.leaf 0x10bd)) (.leaf 0x4552281104841)) (.fork (.leaf 0x5a4d8c2c1b)
      (.leaf 0x167cb16)))) (.fork (.fork (.fork (.fork (.leaf 0x1a66d2d) (.leaf 0x430167e882))
      (.leaf 0x5df6a7352f)) (.fork (.leaf 0x506518a89d) (.leaf 0x1a64d28))) (.fork (.fork
      (.leaf 0x2f11786) (.leaf 0x2781370977)) (.fork (.leaf 0x5e5dd0ee69) (.leaf 0x5515a300b7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13e09ee) (.leaf 0x28473fb)) (.leaf 0x54968073f9))
      (.fork (.leaf 0x3964f1a747) (.leaf 0x356962c0df))) (.fork (.fork (.leaf 0x284f425)
      (.leaf 0xb35509a1809ef)) (.fork (.leaf 0x5085aaad23)
      (.leaf 0x5532a6340f9fcc29e124e506999e601960b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f02f7d) (.leaf 0x1545)) (.leaf 0xe8271433c97a0749)) (.fork (.leaf 0x554d642aef)
      (.leaf 0x458229913887e))) (.fork (.fork (.leaf 0x4b641720a5) (.leaf 0x9914bea5ccd19)) (.fork
      (.leaf 0x5e25f36f87) (.leaf 0xb7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11568a7) (.leaf 0x5496806e59)) (.leaf 0x500e5c32cd)) (.fork (.leaf 0x5e1c1be0cb)
      (.leaf 0x1d5ecf73ef1d2aa12))) (.fork (.fork (.leaf 0x9734b925c52e0) (.leaf 0x9734b4a1089b3))
      (.fork (.leaf 0x41fda32d05) (.leaf 0x54c4f0a0b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x39c9cdce6c) (.leaf 0x2ae3544)) (.leaf 0x6c56d1b66f)) (.fork (.leaf 0x5e253e29dd)
      (.leaf 0x509da8c8a0))) (.fork (.fork (.leaf 0x427c186091) (.leaf 0x4782370bef)) (.fork
      (.leaf 0x4c8df7af63) (.leaf 0x261e9b9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x306982cc14) (.leaf 0x15e091)) (.leaf 0x5df682f40d)) (.fork (.leaf 0x5514f5a785)
      (.leaf 0x77b))) (.fork (.fork (.leaf 0x2ae356d) (.leaf 0xe6c7313911c60aaf)) (.fork
      (.leaf 0x424dc9ee27) (.leaf 0x17b5844b51c1960b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x212b093) (.leaf 0x2f0e0ad)) (.leaf 0x166e84e3de982878f)) (.fork (.leaf 0x427d82ebe5)
      (.leaf 0x1c888a0))) (.fork (.fork (.leaf 0x505c1aa0ad) (.leaf 0x18c0bcf)) (.fork
      (.leaf 0x51261c7089) (.leaf 0x54c684740d))))))

/-- A part of `db8_45`. -/
def db8_45_27 : Bank ℕ :=
  .fork db8_45_25 db8_45_26

/-- A part of `db8_45`. -/
def db8_45_28 : Bank ℕ :=
  .fork db8_45_24 db8_45_27

/-- A part of `db8_45`. -/
def db8_45_29 : Bank ℕ :=
  .fork db8_45_21 db8_45_28

/-- A part of `db8_45`. -/
def db8_45_30 : Bank ℕ :=
  .fork db8_45_14 db8_45_29

/-- The clauses of the refutation of the board 8_45. -/
def db8_45 : Bank ℕ :=
  db8_45_30

end RACatalog.S4N0.RA2997
