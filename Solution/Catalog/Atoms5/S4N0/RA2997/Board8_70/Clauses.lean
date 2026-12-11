/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_70 of $2997_{3013}$

The board of the chart 70 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_70.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_70. -/
def board8_70 : Board :=
  ⟨30,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6110820a0c6318, 0x7bdef7bdeb5ad6b5,
        0x10448f7bdef7bdef, 0xef7ad6b5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdeb5, 0xb584111088f7bdef, 0xef7bdef7ad6b5ad6, 0x84123def7bdef7bd,
        0xbdeb5ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x320c6306d6b5ad0f, 0xef7bc831ac6420c8,
        0x26b5ad6b43de378d, 0x8d6b20d632106318, 0x5ad0f78c6f7bc847, 0x320c6418c131ad6b,
        0xef1bdef7bde42116, 0xc6098c6b5ad6b43d, 0x11ef78d645ad6420, 0x22d6b5ad0318def2,
        0xb22c831906304c63, 0x6b40c6f791ef7bc6, 0x64182632106b5ad, 0xbc8f7bc6378c6319,
        0x1906422d6b5ad031, 0x318c6458c6318c13, 0x6b5ad6b43de47bc6, 0xc6318d609908418c,
        0xbc6423c6318def7a, 0x6c631ac8b23def7, 0xf7bdef7bc6318de3, 0x6b18c8f7bdef1bde,
        0xdef1bdef78263190, 0xbdef7bc6f7bc6f7b, 0x1bc1f78c6322d641, 0xf1bdef78def18def,
        0x6318d6422d6f7bde, 0xdef18def78c60fbc, 0x2c8b1bdef7bc6f7b, 0x7bde304c6f18d632,
        0xf7bdef1bdef78def, 0x637bc6b20d6320c6, 0xc6f78def7bdef782, 0xbc6f1bdef23def7b,
        0xfffffffe1f7bde31, 0xf791ef7bdef1bfff, 0x60ffdef1bdef18de, 0xdef7bc6ffffffffe,
        0xbc6f7bc637bde47b, 0x1bffffffff84dff7, 0x31bde47bdef7bdef, 0xff983ffffde37bde,
        0x1ef7bdef7bc6ffff, 0xffff78def78c6f79, 0x7bdef1bfffffe137, 0xf1bde37bc8f7bc6f,
        0x6fffff0fffffffc6, 0xde47bc637bdef7bc, 0x7ffffffff7bde378, 0x78c6f7bdef1bfff8,
        0xffcdef7bdef23de3, 0xef7bc6ffc3ffffff, 0xdef791e318def7bd, 0x8c1fffffffffff7b,
        0x78c637bdef7bdef1, 0xffffffffdef7bde4, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x4350000000000, 0x0, 0x8000000000000000, 0x611, 0x0, 0x39200000, 0x0, 0x182300000000000,
        0x0, 0x1000000000000000, 0x8148, 0x0, 0x400a180000, 0x0, 0x20200b0000000000, 0x0, 0x0,
        0x30000e])⟩

/-- A part of `db8_70`. -/
def db8_70_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x540a9fd4fc))
      (.leaf 0x61de087007)) (.fork (.leaf 0x5d2c20e0c1) (.leaf 0x40098fc0c3))) (.fork (.fork (.fork
      (.leaf 0x2006fff) (.leaf 0x2bc5135880b5cd88e0ad)) (.leaf 0x30ed29a8b73c5997c815)) (.fork
      (.leaf 0x5d2d726b4d) (.leaf 0x1882c405c42e1c905)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15fcafc) (.leaf 0x30c15e091)) (.leaf 0x7e2654b29b)) (.fork (.leaf 0x52e52028e3)
      (.leaf 0x199cc7e))) (.fork (.fork (.fork (.leaf 0x2e2b711) (.leaf 0xcc))
      (.leaf 0x11708813f31aea8c4)) (.fork (.leaf 0x621dbf6db5) (.leaf 0x2ea170f895842418609a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x118a8c3) (.leaf 0xb87c4a4182091))
      (.leaf 0x5d562f3129)) (.fork (.leaf 0x31e51ea89b) (.leaf 0x162d))) (.fork (.fork (.fork
      (.leaf 0x24af255) (.leaf 0x5ac2c99638af4)) (.leaf 0x27053789b74431b10a05)) (.fork
      (.leaf 0x52bd8f6c67) (.leaf 0x2bc925f925a4151d88cd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ae8d72) (.leaf 0x92544a9aea8c5)) (.leaf 0x7e2eeaf74d)) (.fork (.leaf 0x4a6d4ce9f9)
      (.leaf 0xba6841c1820b7))) (.fork (.fork (.leaf 0x492c16e099) (.leaf 0x117a8953a7d6388c4))
      (.fork (.leaf 0x44adffefcd) (.leaf 0xc405c45db6b59)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xecc764) (.leaf 0x2ea1174)) (.leaf 0x52b6253115)) (.fork (.leaf 0x26f5122887)
      (.leaf 0x1623))) (.fork (.fork (.fork (.leaf 0x8ba45ca2e116e) (.leaf 0x4405aea0ad))
      (.leaf 0x2d216409bf)) (.fork (.leaf 0x3aad8a6c35)
      (.leaf 0x3f17621955ca764ab17a895c136012ffe7f53f31992b57595a3dd19e89d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1854c28) (.leaf 0xb88576e25510147b23141720ad)) (.leaf 0x620e9ff4b9)) (.fork
      (.leaf 0x7e2528a93b) (.leaf 0xc3cca6e4c3009))) (.fork (.fork (.fork (.leaf 0x445415a08f)
      (.leaf 0x8e3)) (.leaf 0xba8496a004da7)) (.fork (.leaf 0x44d5dbaea1)
      (.leaf 0x1750b885796202fe974fa334212099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x120a8ff) (.leaf 0x49281720af)) (.leaf 0x540e557247)) (.fork (.leaf 0x44d52028c5)
      (.leaf 0x7ba))) (.fork (.fork (.fork (.leaf 0x29734b7) (.leaf 0xfd0))
      (.leaf 0x129092548d9fa8c53)) (.fork (.leaf 0x445db26d75) (.leaf 0x57924ad24c89a030c15e09b))))
      (.fork (.fork (.fork (.fork (.leaf 0x1d7cebc) (.leaf 0xaf1c928172091)) (.leaf 0x4031fa078d))
      (.fork (.leaf 0x35d563aaff) (.leaf 0x174db88c5d420e0c3))) (.fork (.fork (.leaf 0x52e419a0af)
      (.leaf 0xb173b356908f0)) (.fork (.leaf 0x52bdffefeb)
      (.leaf 0x2ea14f3a56c9524852407f4b1e0212099))))))

/-- A part of `db8_70`. -/
def db8_70_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x2ea2c7f))
      (.leaf 0x495e257103)) (.fork (.leaf 0x198a813) (.leaf 0x1f8d))) (.fork (.fork (.fork
      (.leaf 0x2207101) (.leaf 0x44ae243117)) (.leaf 0xf7475b)) (.fork (.leaf 0x35d5892c2b)
      (.leaf 0x3f17883c3bdd36c3d17a8b7251d276905)))) (.fork (.fork (.fork (.fork (.leaf 0x1692b43)
      (.leaf 0x124a47b23b11880af)) (.leaf 0x587e9e74a3)) (.fork (.leaf 0x588527a8ed)
      (.leaf 0xa2d))) (.fork (.fork (.fork (.leaf 0x187cc3d61e30ed874) (.leaf 0xc2))
      (.leaf 0xb124941b368f0)) (.fork (.leaf 0x401ddb6e95) (.leaf 0x3a85aeac49))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11ce8e3) (.leaf 0x88aba7db26d73)) (.leaf 0x528e497241)) (.fork
      (.leaf 0x411527a8bb) (.leaf 0x8b74401f948c2))) (.fork (.fork (.fork (.leaf 0x25572a7)
      (.leaf 0xba54951ff88f4)) (.leaf 0x2ead62aa7f45e9beca77)) (.fork (.leaf 0x3a85aead61)
      (.leaf 0x930c9522f0ebc74f332588c9c749ea33820e091)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b6adb1) (.leaf 0x30416e0ad)) (.leaf 0x146075b)) (.fork (.leaf 0x30a55faaf3)
      (.leaf 0xfc4dd2ac552ab92d495a49916e881299d3f2107))) (.fork (.fork (.leaf 0x4a9c22609b)
      (.leaf 0x14fca563af51c07b4)) (.fork (.leaf 0x497e00efd5)
      (.leaf 0xc405c464a92439203fa599ccca466842415e099)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf827bf) (.leaf 0x1fd4ebe6c931991c40ad)) (.leaf 0x579626b121)) (.fork
      (.leaf 0x2bd513a893) (.leaf 0x1875))) (.fork (.fork (.fork (.leaf 0x247b237)
      (.leaf 0x576519c0af)) (.leaf 0xffe7fa3fa9f989e7)) (.fork (.leaf 0x44a58f2c47)
      (.leaf 0x620255729d92ac5e226b1037e8b32519e107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1908c82) (.leaf 0x124a894c4791840b7)) (.leaf 0x61e6c435e5)) (.fork
      (.leaf 0x3a5d3ce9dd) (.leaf 0x12088c8))) (.fork (.fork (.fork (.leaf 0x459c1fe091)
      (.leaf 0x15e8)) (.leaf 0x33398fcc33)) (.fork (.leaf 0x5895e3aecd)
      (.leaf 0x3101710af24a924af2408b844a6202099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13f49f8) (.leaf 0x1f88b8ad886bc94b8a56c97e4ad2428bc45ba24209b))
      (.leaf 0x58be557251)) (.fork (.leaf 0x49852028cf) (.leaf 0x5c524b4c7e))) (.fork (.fork (.fork
      (.leaf 0x2bcb5e3) (.leaf 0xb7)) (.leaf 0x102877b)) (.fork (.leaf 0x5295b3ad93)
      (.leaf 0x4484198099)))) (.fork (.fork (.fork (.fork (.leaf 0x1facfd4) (.leaf 0x124d))
      (.leaf 0x170e92a44a18f07c9)) (.fork (.leaf 0x4f35732b35)
      (.leaf 0xc4061e654929b92b45c226b12a880b1e96480c3))) (.fork (.fork (.leaf 0x579419a0b9)
      (.leaf 0x1654099)) (.fork (.leaf 0x578e00eff3) (.leaf 0x24112008fe))))))

/-- A part of `db8_70`. -/
def db8_70_2 : Bank ℕ :=
  .fork db8_70_0 db8_70_1

/-- A part of `db8_70`. -/
def db8_70_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x5c52e2170e))
      (.leaf 0x490622b101)) (.fork (.leaf 0x62042220cb) (.leaf 0xdf7))) (.fork (.fork (.fork
      (.leaf 0x2075038) (.leaf 0x2202c53623ac691840af)) (.leaf 0x188695545f999c819)) (.fork
      (.leaf 0x7e2d73eb95) (.leaf 0x116e881bf298a68cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1642b1d) (.leaf 0x925238c1840af)) (.leaf 0x62167ab391)) (.fork (.leaf 0x53fd28e8e3)
      (.leaf 0x4aaa2fccce))) (.fork (.fork (.fork (.leaf 0x2ea374d) (.leaf 0x8e))
      (.leaf 0x14f29203fa1b268e0)) (.fork (.leaf 0x3f55d52e95) (.leaf 0x9258334132091))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x119e8cd) (.leaf 0x30c1720af)) (.leaf 0x61e62e3135))
      (.fork (.leaf 0x3f5519a8b9) (.leaf 0x2004c7e))) (.fork (.fork (.fork (.leaf 0x253929a)
      (.leaf 0xb8a578e242099)) (.leaf 0x1750b1253e22e8a67)) (.fork (.leaf 0x5d4598ac7f)
      (.leaf 0x24bf254899b33919a107)))) (.fork (.fork (.fork (.fork (.leaf 0x1b38d9a)
      (.leaf 0x92544a813008f)) (.leaf 0x32813008e)) (.fork (.leaf 0x2a02a77)
      (.leaf 0x3f1374ab154aae4ab24c8b744094d2107))) (.fork (.fork (.leaf 0x497c196099)
      (.leaf 0x12a492a3aa56488cc)) (.fork (.leaf 0x492dfe6fd5)
      (.leaf 0xb88c9322e116e894c405fd2cca475042416e099)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf587aa) (.leaf 0xc3c4982010900)) (.leaf 0x53fe2f7117)) (.fork
      (.leaf 0x27ed19e889) (.leaf 0xdaf))) (.fork (.fork (.fork (.leaf 0x22eb171)
      (.leaf 0xb8a5792250ea9665044c19a09b)) (.leaf 0xffc7f93fa1f949e5)) (.fork (.leaf 0x44058a2c47)
      (.leaf 0x3f16cc95caa4ed13a887)))) (.fork (.fork (.fork (.fork (.leaf 0x31a98ccc64)
      (.leaf 0x2e23129890a3141720ad)) (.leaf 0x5c46bcb5db)) (.fork (.leaf 0x30cd3b69c7)
      (.leaf 0x4a6d3f28cd))) (.fork (.fork (.fork (.leaf 0x44a418208f) (.leaf 0x1876))
      (.leaf 0x2200c0)) (.fork (.leaf 0x497ddb6ea9) (.leaf 0x5d424b5002))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x137c9bc) (.leaf 0xaecc4ae242d75)) (.leaf 0x57964c324d)) (.fork
      (.leaf 0x490d1c68cf) (.leaf 0x14bb))) (.fork (.fork (.fork (.leaf 0xa8154029fd4fc)
      (.leaf 0x1128)) (.leaf 0x1e60b164f520a0cc9)) (.fork (.leaf 0x44adb4ed75)
      (.leaf 0xc404a922f0107)))) (.fork (.fork (.fork (.fork (.leaf 0x1e3af17) (.leaf 0x2494091))
      (.leaf 0x15e29254479d8c7bf)) (.fork (.leaf 0x44d56b2b1d) (.leaf 0x52ba4ad24388bc40564c8ce)))
      (.fork (.fork (.leaf 0x53fc2260af) (.leaf 0x1880b873b756ac8fe)) (.fork (.leaf 0x53ce086fe9)
      (.leaf 0xc404a922f0fe9))))))

/-- A part of `db8_70`. -/
def db8_70_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224110) (.leaf 0x61da53516e))
      (.leaf 0x4a962f3101)) (.fork (.leaf 0x248a7bb) (.leaf 0xcc1))) (.fork (.fork (.fork
      (.leaf 0x2255128) (.leaf 0x44a622ad73)) (.leaf 0x8f44752381184889)) (.fork
      (.leaf 0x369d8f6c2b) (.leaf 0xfc5e20f0ef74db0f45ea2dd04d7ff3f31276905)))) (.fork (.fork
      (.fork (.fork (.leaf 0x16bab57) (.leaf 0x24940af)) (.leaf 0x5d369eb4af)) (.fork
      (.leaf 0x5d5528a8f5) (.leaf 0x1173))) (.fork (.fork (.fork (.leaf 0x1f8efc67e2bf11f86)
      (.leaf 0x1255)) (.leaf 0x174c92b3ff9b4a8f6)) (.fork (.leaf 0x4435d6aea1) (.leaf
      (words [0x9e54e3830c170091, 0x86ac2b5ca2d65656, 0x675abecc9629b11d, 0xea3f31d42e946d33,
      0x4c92544d6240fe97, 0xd574bb104e464b52, 0x62030])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11ec8f4) (.leaf 0x5c56bc7171890841c15e08f)) (.leaf 0x53be52f247)) (.fork
      (.leaf 0x44551c28c3) (.leaf 0xf19))) (.fork (.fork (.fork (.leaf 0x29494a2)
      (.leaf 0x2e295e8)) (.leaf 0xde06cd3619856778)) (.fork (.leaf 0x2016db5)
      (.leaf 0x4a753f68cf)))) (.fork (.fork (.fork (.fork (.leaf 0x1d2ce94)
      (.leaf 0xb87492a254099)) (.leaf 0xb565922c695e4767)) (.fork (.leaf 0x31ed69eaf5)
      (.leaf 0xba84a9226b10263c041c18208f))) (.fork (.fork (.leaf 0x52941720af) (.leaf 0x2c58ec7))
      (.fork (.leaf 0x4ef6072fdf) (.leaf 0x14f3925c91a486cce4702338212099)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1110886) (.leaf 0x2c3f5e38b74481fea8cd))
      (.leaf 0x5c3e267129)) (.fork (.leaf 0x312518a89d) (.leaf 0xa76))) (.fork (.fork (.fork
      (.leaf 0x248f243) (.leaf 0x253a0af)) (.leaf 0x92d494248c9f9)) (.fork (.leaf 0x497d906c51)
      (.leaf 0x953495964c8ce)))) (.fork (.fork (.fork (.fork (.leaf 0x1996cc9)
      (.leaf 0x124a895231416e099)) (.leaf 0x61e6e9b711)) (.fork (.leaf 0x3f5d3f69e7)
      (.leaf 0x2018fd0))) (.fork (.fork (.fork (.leaf 0x45ec226091) (.leaf 0x8c8))
      (.leaf 0x1bf4d61)) (.fork (.leaf 0x4455fd2fcb) (.leaf 0xb88c92e252099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x14d0a66) (.leaf 0x925041c15e08f)) (.leaf 0x5d3653b257)) (.fork
      (.leaf 0x4a9d28e8cf) (.leaf 0x44ce202e9f))) (.fork (.fork (.fork (.leaf 0xb1758b2c55628)
      (.leaf 0x161e)) (.leaf 0x1e38d61)) (.fork (.leaf 0x576db4ed9d) (.leaf 0x12558bc44cd99c106))))
      (.fork (.fork (.fork (.fork (.leaf 0x1fe8ff2) (.leaf 0x8ed)) (.leaf 0x171092b44a98f47cb))
      (.fork (.leaf 0x57a56bab49) (.leaf 0x31012a48bc44d6204107))) (.fork (.fork
      (.leaf 0x58a42220b7) (.leaf 0x3fa9d7cd926332388f6c0ad)) (.fork (.leaf 0x58a609aff3)
      (.leaf 0x45fa2f5178))))))

/-- A part of `db8_70`. -/
def db8_70_5 : Bank ℕ :=
  .fork db8_70_3 db8_70_4

/-- A part of `db8_70`. -/
def db8_70_6 : Bank ℕ :=
  .fork db8_70_2 db8_70_5

/-- A part of `db8_70`. -/
def db8_70_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x136099) (.leaf 0x2c4161e))
      (.leaf 0x620e09f009)) (.fork (.leaf 0x61dc20e0cb) (.leaf 0xdfa))) (.fork (.fork (.fork
      (.leaf 0x201b007) (.leaf 0x2242c7a623841c1820b7)) (.leaf 0x188095245e1990819)) (.fork
      (.leaf 0x61e572ab59) (.leaf 0x2e2afd0)))) (.fork (.fork (.fork (.fork (.leaf 0x2c81638b1a)
      (.leaf 0xa52c47e22ad73)) (.leaf 0x53ae77f36f)) (.fork (.leaf 0x53cd2768e1)
      (.leaf 0x254d2a492b4951d56b2b))) (.fork (.fork (.fork (.leaf 0x2e9b74b) (.leaf 0x15e5))
      (.leaf 0x14f49213fa9b228e2)) (.fork (.leaf 0x3f1adfb) (.leaf 0x92a492a481100))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x11928c5) (.leaf 0x295f25692a492a250ffe06082bc134090))
      (.leaf 0x61be2cf135)) (.fork (.leaf 0x332528a89b) (.leaf 0xec9))) (.fork (.fork (.fork
      (.leaf 0x24b7257) (.leaf 0xb2a)) (.leaf 0x2e215e4a5c44d1b60a31)) (.fork (.leaf 0x540d99ec6b)
      (.leaf 0x30f329b92fc92d20a8cd)))) (.fork (.fork (.fork (.fork (.leaf 0x1b12d87)
      (.leaf 0x492a2548c5)) (.leaf 0x7e27103877)) (.fork (.leaf 0x4e45462a09)
      (.leaf 0x620254917889ac40820e08e))) (.fork (.fork (.leaf 0x4954182099)
      (.leaf 0x117a8953a856388c4)) (.fork (.leaf 0x45fe0a6fd1)
      (.leaf 0x1880b88c4a6202cce4668424172099)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xef6779) (.leaf 0xbab58aa9fd17a)) (.leaf 0x52e626b117)) (.fork (.leaf 0x272513a889)
      (.leaf 0xde1))) (.fork (.fork (.fork (.leaf 0x22eb16f) (.leaf 0x1101))
      (.leaf 0xc7a63331218549c7)) (.fork (.leaf 0x3b6d906c33) (.leaf 0x5caa4ed122887)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1890c46) (.leaf 0x2bc7129890c40416e0ad)) (.leaf 0x7e2e9ff4f5))
      (.fork (.leaf 0x2bcd38e9bd) (.leaf 0x4a6dfaa8cd))) (.fork (.fork (.fork (.leaf 0x447c16e08f)
      (.leaf 0x187d)) (.leaf 0x30f126080436d5458900)) (.fork (.leaf 0x4905d7aea9) (.leaf
      (words [0xb945a20418170091, 0xaead5f641b14d88e, 0xff9fd4fd476db66d, 0xec4a6e495120803b,
      0x58a2c3f5e8a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x127893a)
      (.leaf 0x24bf16e89ac40df9489b)) (.leaf 0x576e4af24d)) (.fork (.leaf 0x45ed28e8c5)
      (.leaf 0x7b7))) (.fork (.fork (.fork (.leaf 0xa7c53da9e94f2) (.leaf 0x44a0132091))
      (.leaf 0x53b26e0c67)) (.fork (.leaf 0x4485b3ad75) (.leaf 0x4956499134895c48418609b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3b31d90ec6) (.leaf 0x24940b7)) (.leaf 0x296d24088a3af18c87bb))
      (.fork (.leaf 0x44a569ab1b) (.leaf 0x94dc5c12028cd))) (.fork (.fork (.leaf 0x53d42120af)
      (.leaf 0x1882b883b6d6b0900)) (.fork (.leaf 0x52e6012feb)
      (.leaf 0xa7ed3ce2f1175470042415a091))))))

/-- A part of `db8_70`. -/
def db8_70_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210106) (.leaf 0x14b69204451d78c64))
      (.leaf 0x498626b103)) (.fork (.leaf 0x366cf7e779) (.leaf 0xcc4))) (.fork (.fork (.fork
      (.leaf 0x224111e) (.leaf 0x894c45e2040af)) (.leaf 0x8f44752381184887)) (.fork
      (.leaf 0x364d8cec2b) (.leaf 0x1877b0fc95420e0c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x169cb4c) (.leaf 0x92545e91880af)) (.leaf 0x58a69fb4a3)) (.fork (.leaf 0x5c452028f7)
      (.leaf 0xba64959ffc8f6))) (.fork (.fork (.fork (.leaf 0x1886c42620b10187e) (.leaf 0x15d8))
      (.leaf 0xb124941b3a8f0)) (.fork (.leaf 0x4405d52e9f) (.leaf 0x2e2170eaf2c4ca006fe9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x11e28eb) (.leaf 0x44d6206ea1))
      (.leaf 0x52de4bf241)) (.fork (.leaf 0x440519a8c3) (.leaf 0xf1c))) (.fork (.fork (.fork
      (.leaf 0x277d3bc) (.leaf 0x2e28904)) (.leaf 0x29894109c7)) (.fork (.leaf 0x3af5b22d5f)
      (.leaf 0x25492548bc44cd992107)))) (.fork (.fork (.fork (.fork (.leaf 0x1bf6df5)
      (.leaf 0x170eaf144c815a091)) (.leaf 0xb565922c695e4765)) (.fork (.leaf 0x311d636af3)
      (.leaf 0x30415a08f))) (.fork (.fork (.leaf 0x4f242120a5) (.leaf 0x14fca563afd1c07b4)) (.fork
      (.leaf 0x4a6e086fd5) (.leaf 0x1880b884a924951787f4a3891c00af)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x40a204902080e) (.leaf 0x1fe8d9c5a223b0f800b7))
      (.leaf 0x58862e3121)) (.fork (.leaf 0x2e7528a891) (.leaf 0x1873))) (.fork (.fork (.fork
      (.leaf 0x2487241) (.leaf 0x4a75d528cf)) (.leaf 0x125492549022009f9)) (.fork
      (.leaf 0x44d590ac49) (.leaf 0x31012a48bc44d519e107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x198acc1) (.leaf 0x2495129880231416e099)) (.leaf 0x7e2ec57621)) (.fork
      (.leaf 0x3aad3f69dd) (.leaf 0x3101879b874a9a53717a89abaa5d42c8463c2c9919a0cb))) (.fork (.fork
      (.fork (.leaf 0x45c4212091) (.leaf 0x905)) (.leaf 0xdf66d3357d5fc77a)) (.fork
      (.leaf 0x61b5e1aedb) (.leaf 0x6202e214f295249022f0fe9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1462a2b) (.leaf 0x3f17621a57497e4ad25492145c226b1178813f31994b24))
      (.leaf 0x5c464c3257)) (.fork (.leaf 0x4a7527a8cf) (.leaf 0x4405d3ec47))) (.fork (.fork (.fork
      (.leaf 0x2c2d614) (.leaf 0xb8)) (.leaf 0x1988c2b)) (.fork (.leaf 0x52bdb4ed93)
      (.leaf 0x5c52bd317a899c4a9d3e904)))) (.fork (.fork (.fork (.fork (.leaf 0x1fd4fe8)
      (.leaf 0x8f0)) (.leaf 0xb8a49698fc7c9)) (.fork (.leaf 0x578d6aeb43) (.leaf 0x578a49511e)))
      (.fork (.fork (.leaf 0x587c20e0b7) (.leaf 0x2cd14100a3)) (.fork (.leaf 0x585e076ff5)
      (.leaf 0x4032011006))))))

/-- A part of `db8_70`. -/
def db8_70_9 : Bank ℕ :=
  .fork db8_70_7 db8_70_8

/-- A part of `db8_70`. -/
def db8_70_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x61f30f1876))
      (.leaf 0x4936243103)) (.fork (.leaf 0x7e24222107) (.leaf 0x12a9))) (.fork (.fork (.fork
      (.leaf 0x829414209d04c) (.leaf 0x440415e099)) (.leaf 0x188295345e999481b)) (.fork
      (.leaf 0x358586ac2b) (.leaf 0x30ef4f3a5c24ed20a8e2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1656b27) (.leaf 0x8bd44a96388c4)) (.leaf 0x576e95f4a5)) (.fork (.leaf 0x578d1fe8eb)
      (.leaf 0xa30))) (.fork (.fork (.fork (.leaf 0x2eaf755) (.leaf 0x1115))
      (.leaf 0xa7c4919b268e6)) (.fork (.leaf 0x3f85d6ae97)
      (.leaf 0x5d42e214f292a4902256fe963c2338212099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11c68e1) (.leaf 0x58aa9594a3953490622a09b)) (.leaf 0x7e3e2ff175)) (.fork
      (.leaf 0x3fad1c68bb) (.leaf 0xba858929f1174))) (.fork (.fork (.fork (.leaf 0x9554aa254d2a4)
      (.leaf 0x2bca09b)) (.leaf 0x1750b1253e22e8a69)) (.fork (.leaf 0x7e3d99ecc5)
      (.leaf 0x24a917888ab3258cac4949ea31420e0cb)))) (.fork (.fork (.fork (.fork (.leaf 0x1b4cda4)
      (.leaf 0x894830c172091)) (.leaf 0x2411190751)) (.fork (.leaf 0x2c5aa77)
      (.leaf 0x174d952495226b128880b1e018209b))) (.fork (.fork (.leaf 0x4a441fa099)
      (.leaf 0x12a492a3aad6488cc)) (.fork (.leaf 0x4955ffafd5) (.leaf 0x31014f295249022f0fe9))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf767b7) (.leaf 0xb8a3b6d6b8904))
      (.leaf 0x576e257121)) (.fork (.leaf 0x29a527a889) (.leaf 0x903))) (.fork (.fork (.fork
      (.leaf 0x22f7179) (.leaf 0x3041720af)) (.leaf 0x4009fa09e5)) (.fork (.leaf 0x44558cac47)
      (.leaf 0x1880b885c3a55729d92ac5e226b009801bf45992905467a27510e107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18fec79) (.leaf 0x2e2312988fa41416e0ad)) (.leaf 0x5d36c435db)) (.fork
      (.leaf 0x314d3f69c9) (.leaf 0x62030f32a494dc4d6202c7a065830c136091))) (.fork (.fork (.fork
      (.leaf 0x44cc19608f) (.leaf 0x15e3)) (.leaf 0x14ec9db)) (.fork (.leaf 0x4a45e1aea9)
      (.leaf 0xaf2495e253120))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13b89da)
      (.leaf 0x1710a56c97e2dd135890c40df9409b)) (.leaf 0x588653b24d)) (.fork (.leaf 0x49551ea8cd)
      (.leaf 0xc415c416b0900))) (.fork (.fork (.fork (.leaf 0x2bb55d8) (.leaf 0x9b))
      (.leaf 0x21009a)) (.fork (.leaf 0x4dddb36d87) (.leaf 0x926448019a08f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1fa2fcb) (.leaf 0x2495103)) (.leaf 0x15e29254479d8c7c1)) (.fork
      (.leaf 0x4945692b2b) (.leaf 0x2549256921c5e22e1135881044420e08f))) (.fork (.fork
      (.leaf 0x576c1860b9) (.leaf 0x1886b8a3b756b8904)) (.fork (.leaf 0x53f609afe9)
      (.leaf 0x52be4a911563c0330182099))))))

/-- A part of `db8_70`. -/
def db8_70_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea4750) (.leaf 0xb87578a96d132))
      (.leaf 0x528e23f115)) (.fork (.leaf 0x29767bb) (.leaf 0x813))) (.fork (.fork (.fork
      (.leaf 0x2269132) (.leaf 0x44d6202d73)) (.leaf 0x2d216409bd)) (.fork (.leaf 0x3a85892c35)
      (.leaf 0x3f174fca7acaae53b240)))) (.fork (.fork (.fork (.fork (.leaf 0x5cc2e59728b92)
      (.leaf 0x15d9894c45d1c00ad)) (.leaf 0x61de9e74b7)) (.fork (.leaf 0x61dd2768ff)
      (.leaf 0xfc5ca9e536947))) (.fork (.fork (.fork (.leaf 0x440c136091) (.leaf 0x174b))
      (.leaf 0x174a92a3ff1b4e8f4)) (.fork (.leaf 0x445dd7eea1)
      (.leaf 0x1880b8857964b524c9254405fd2ea16d33675aeacc94668424170099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x48224092008fe) (.leaf 0x576e241102462030417208f))
      (.leaf 0x53f654b241)) (.fork (.leaf 0x44a51ea8c3) (.leaf 0x1625))) (.fork (.fork (.fork
      (.leaf 0x295f4ad) (.leaf 0x170f)) (.leaf 0xf0c7633ac9d28c35)) (.fork (.leaf 0x4435b12d75)
      (.leaf 0xa51c48622ad91)))) (.fork (.fork (.fork (.fork (.leaf 0x1d54ea8)
      (.leaf 0x578a49512a)) (.leaf 0x1b68779)) (.fork (.leaf 0x332573aaf3) (.leaf 0x496a4a1246)))
      (.fork (.fork (.leaf 0x52bc1860af) (.leaf 0x2c515d8766ad091d47be)) (.fork
      (.leaf 0x5295feafeb) (.leaf 0x31012a492345e1fd28e0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x113889a) (.leaf 0xb87495248116e894c401184099)) (.leaf 0x5d2e2df129)) (.fork
      (.leaf 0x314d19e89d) (.leaf 0x117d))) (.fork (.fork (.fork (.leaf 0x24a324b) (.leaf 0xaf))
      (.leaf 0x1256926490a2049fb)) (.fork (.leaf 0x2796cc5) (.leaf 0x495e20609b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x199eccb) (.leaf 0x890b5d41720ad)) (.leaf 0x620eeaf711)) (.fork
      (.leaf 0x41154d29e7) (.leaf 0x92fc01ddb6eab))) (.fork (.fork (.leaf 0x490415a099)
      (.leaf 0x414a004e97)) (.fork (.leaf 0x447dfe6fcb) (.leaf 0x49862f512a880b5d58928cd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x15e8af2) (.leaf 0x92bc93416e09b))
      (.leaf 0x620654b25f)) (.fork (.leaf 0x52b51ea8e1) (.leaf 0x1715930c5c626b101))) (.fork (.fork
      (.fork (.leaf 0x2e2370f) (.leaf 0x129c)) (.leaf 0x11708813f31ae68c4)) (.fork
      (.leaf 0x30eadb5) (.leaf 0xa794901fd08e0)))) (.fork (.fork (.fork (.fork (.leaf 0x4009ffcffc)
      (.leaf 0x44841820ad)) (.leaf 0x187a8b93c6998480f)) (.fork (.leaf 0x588572ab45)
      (.leaf 0x20a5002))) (.fork (.fork (.leaf 0x5c3c1960c1) (.leaf 0x3fd1d90d9c5a223b0f800b7))
      (.fork (.leaf 0x5d3608afff) (.leaf 0x52f29714b6))))))

/-- A part of `db8_70`. -/
def db8_70_12 : Bank ℕ :=
  .fork db8_70_10 db8_70_11

/-- A part of `db8_70`. -/
def db8_70_13 : Bank ℕ :=
  .fork db8_70_9 db8_70_12

/-- A part of `db8_70`. -/
def db8_70_14 : Bank ℕ :=
  .fork db8_70_6 db8_70_13

/-- A part of `db8_70`. -/
def db8_70_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x57a2bc95e2))
      (.leaf 0x61e608b009)) (.fork (.leaf 0x5d342120c3) (.leaf 0x8043b71b60c845ac28b12000cb)))
      (.fork (.fork (.fork (.leaf 0x806402a011006) (.leaf 0x44081860af))
      (.leaf 0x30f129c8b83c61980815)) (.fork (.leaf 0x61dd726b57) (.leaf 0x2004fd0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15feafd) (.leaf 0x492820e0af)) (.leaf 0x7e2e54f29d)) (.fork
      (.leaf 0x52f520a8e7) (.leaf 0xb88495a254c7a))) (.fork (.fork (.fork (.leaf 0xba85d3ae9974a)
      (.leaf 0x91)) (.leaf 0x14f29203fa1b228e0)) (.fork (.leaf 0x3f0edfb)
      (.leaf 0x15e28b744d62571218803fa415e099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11928c3) (.leaf 0x88fc45415e08f)) (.leaf 0x5d5e2f712b)) (.fork (.leaf 0x31ed1ee89d)
      (.leaf 0xec7))) (.fork (.fork (.fork (.leaf 0x24b7255) (.leaf 0x2d75656b21))
      (.leaf 0x2e1d5e2a5b44c9b5ca31)) (.fork (.leaf 0x53f5992c65) (.leaf 0xa5c497e482905)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1b10d86) (.leaf 0xb8ad78e253121461030c172099))
      (.leaf 0x798710b871)) (.fork (.leaf 0x4a754d29fb) (.leaf 0x1690b20))) (.fork (.fork
      (.leaf 0x493417209b) (.leaf 0x11788943a856348c2)) (.fork (.leaf 0x44d6012fcd)
      (.leaf 0x24a08f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef4778)
      (.leaf 0xbaa58a29f9178)) (.leaf 0x52be257117)) (.fork (.leaf 0x271d136887) (.leaf 0xde6)))
      (.fork (.fork (.fork (.leaf 0x22e316f) (.leaf 0x226b101)) (.leaf 0xc7863231198509c7)) (.fork
      (.leaf 0x3af58cac33) (.leaf 0x7fe3fc9fd0fca)))) (.fork (.fork (.fork (.fork (.leaf 0x1868c32)
      (.leaf 0x5c42bb712a880a3d918a0ad)) (.leaf 0x7e269fb4f3)) (.fork (.leaf 0x7e2d28e93d)
      (.leaf 0x1880c3cdc46537135880baa52000cb))) (.fork (.fork (.fork (.leaf 0x445c15e091)
      (.leaf 0xc7f)) (.leaf 0x30ed25e80336d54548fe)) (.fork (.leaf 0x48ddd66ea9)
      (.leaf 0x24951207ea3f31d28d756afb14d88ec3505c0290132091))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x120a901) (.leaf 0x30416e08f)) (.leaf 0x57664ab24b)) (.fork
      (.leaf 0x45e528a8c3) (.leaf 0x7b5))) (.fork (.fork (.fork (.leaf 0xa7753b29d54e8)
      (.leaf 0xfcb)) (.leaf 0x94b4942478c53)) (.fork (.leaf 0x447db36d73)
      (.leaf 0x92a830c136091)))) (.fork (.fork (.fork (.fork (.leaf 0x1d7eebd)
      (.leaf 0x578e4940b9)) (.leaf 0x4031fa078f)) (.fork (.leaf 0x1e3ab97) (.leaf 0x248c8e6)))
      (.fork (.fork (.leaf 0x53cc20e0ad) (.leaf 0x1880b873b6d6ac8fe)) (.fork (.leaf 0x52de00efe9)
      (.leaf 0x29e72549200424132090))))))

/-- A part of `db8_70`. -/
def db8_70_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc0fc) (.leaf 0x3f1eccf))
      (.leaf 0x497e267101)) (.fork (.leaf 0x3624f5a77b) (.leaf 0xf1b))) (.fork (.fork (.fork
      (.leaf 0x222d114) (.leaf 0x92fc4d6202d73)) (.leaf 0xf7475d)) (.fork (.leaf 0x36458cac29)
      (.leaf 0x5792499120)))) (.fork (.fork (.fork (.fork (.leaf 0x1692b45)
      (.leaf 0x30f171095249562f517889ac4aa2068f7)) (.leaf 0x58869eb4a5)) (.fork
      (.leaf 0x5c3d1fe8f5) (.leaf 0x15e7))) (.fork (.fork (.fork (.leaf 0x30f3877) (.leaf 0x1116))
      (.leaf 0x16209263fd1b3a8ec)) (.fork (.leaf 0x4025dbae97) (.leaf 0x44ce202c47))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x23c11d88ea) (.leaf 0x94ebaa519e8b9))
      (.leaf 0x529649b243)) (.fork (.leaf 0x413528a8b9) (.leaf 0x116e881bf298a689b))) (.fork (.fork
      (.fork (.leaf 0x26f1376) (.leaf 0x44ae22e091)) (.leaf 0x3f81700a4)) (.fork
      (.leaf 0x3acdb0ed5f) (.leaf 0x2536ebd750b5cd992c49467044420e091)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1bcede1) (.leaf 0xaf1c92a254099)) (.leaf 0x146075d)) (.fork
      (.leaf 0x30ad5feaf5) (.leaf 0x1f89ba558aa55725592645ba204107))) (.fork (.fork
      (.leaf 0x4e0c1860a5) (.leaf 0x14fea573af51c47b6)) (.fork (.leaf 0x4986012fd7)
      (.leaf 0x1880b884a924a924a894bfa5992106)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf947c8) (.leaf 0x1fd0ebc6c831911c00af)) (.leaf 0x587e2df11f)) (.fork
      (.leaf 0x2d3d1ee893) (.leaf 0x187b))) (.fork (.fork (.fork (.leaf 0x9234912485240)
      (.leaf 0x2bb20af)) (.leaf 0x4009fa09e7)) (.fork (.leaf 0x44cd906c47)
      (.leaf 0x620254d2a48bc44d519e107)))) (.fork (.fork (.fork (.fork (.leaf 0x198acbf)
      (.leaf 0x2e211296baa30819408e)) (.leaf 0x7e26c5361f)) (.fork (.leaf 0x3aa53f29db)
      (.leaf 0xb874952250c78))) (.fork (.fork (.fork (.leaf 0x45bc20e08f) (.leaf 0x8f7))
      (.leaf 0x33398fcc35)) (.fork (.leaf 0x2e9ef1d)
      (.leaf 0x6202e212a492bc952495240894bfa5992106))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2821408a02) (.leaf 0x448622efcd)) (.leaf 0x5c3e4bf255)) (.fork (.leaf 0x4a6d2768cd)
      (.leaf 0x8bc44a16348c2))) (.fork (.fork (.fork (.leaf 0x2bd35e5) (.leaf 0x108))
      (.leaf 0x1988c29)) (.fork (.leaf 0x52b5b4ad91) (.leaf 0xa52c47e22ed93)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1fc0fde) (.leaf 0x1251)) (.leaf 0x171092b44a98f47c9)) (.fork
      (.leaf 0x29eeb99) (.leaf 0x5886bb5256926c5e226b12888f440519a09b))) (.fork (.fork
      (.leaf 0x58541fa0b7) (.leaf 0x165409b)) (.fork (.leaf 0x5796012ff5) (.leaf 0x2e61728b92))))))

/-- A part of `db8_70`. -/
def db8_70_17 : Bank ℕ :=
  .fork db8_70_15 db8_70_16

/-- A part of `db8_70`. -/
def db8_70_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x5d42e9974a))
      (.leaf 0x492e23f101)) (.fork (.leaf 0x620c2260cd) (.leaf 0x1051))) (.fork (.fork (.fork
      (.leaf 0x2089042) (.leaf 0x125f89ac405ae6c47)) (.leaf 0x188095245e199081b)) (.fork
      (.leaf 0x357d866c29) (.leaf 0x18809534a724ab17889ac40d9928cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1656b25) (.leaf 0x1711af1a4111ee8e0)) (.leaf 0x576695b4a3)) (.fork
      (.leaf 0x57651ea8eb) (.leaf 0x3b6dd52c33))) (.fork (.fork (.fork (.leaf 0x2ead754)
      (.leaf 0xc1)) (.leaf 0x14f49213fa9b268e2)) (.fork (.leaf 0x3f5dd56e97)
      (.leaf 0x5d36e2170faf2578a4c3134895c47dfd40c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23991c48e0) (.leaf 0x124a89082e415e099)) (.leaf 0x620e2f7135)) (.fork
      (.leaf 0x3f5d19e8bb) (.leaf 0x31ed69e8f7))) (.fork (.fork (.fork (.leaf 0x253b29b)
      (.leaf 0x5c52bd15e4)) (.leaf 0x174ab0f53ca2dca69)) (.fork (.leaf 0x30d6c83)
      (.leaf 0x930c4ce202c47)))) (.fork (.fork (.fork (.fork (.leaf 0x1b3ad9b)
      (.leaf 0x492a25408f)) (.leaf 0x330134090)) (.fork (.leaf 0x2bcea31) (.leaf 0x92fc4d6202ea9)))
      (.fork (.fork (.leaf 0x498419a09b) (.leaf 0x12a692b3aa564c8ce)) (.fork (.leaf 0x4935feafd7)
      (.leaf 0x49364951708b74478212099)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf767b5) (.leaf 0x1628aec2d091d47be)) (.leaf 0x576625311f)) (.fork
      (.leaf 0x299d276887) (.leaf 0xdb1))) (.fork (.fork (.fork (.leaf 0x8bf45f22f5178)
      (.leaf 0x89083041720af)) (.leaf 0xffe7fa3fa9f989e5)) (.fork (.leaf 0x440d8a6c49)
      (.leaf 0x61dee974f3a5c24ed20a8f7)))) (.fork (.fork (.fork (.fork (.leaf 0x31f98f4c78)
      (.leaf 0x2e2312947b23141720ad)) (.leaf 0x5d2ec3f5d9)) (.fork (.leaf 0x31453f29c7)
      (.leaf 0x3f5dd569fb))) (.fork (.fork (.fork (.leaf 0x44ac186091) (.leaf 0xffd))
      (.leaf 0x2240c2)) (.fork (.leaf 0x4985dbaeab)
      (.leaf 0xc405c42bcb25792544a6202fe9664a33420c0b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13909c6) (.leaf 0xaecd2b6242e9f)) (.leaf 0x587e53724b)) (.fork (.leaf 0x492d1d68cd)
      (.leaf 0x187c8b8841c19608f))) (.fork (.fork (.fork (.leaf 0x29ff4fd) (.leaf 0x98))
      (.leaf 0x20c098)) (.fork (.leaf 0x2552dfb) (.leaf 0x2e9729d926c40c18608f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e3af19) (.leaf 0x2495133)) (.leaf 0x15e49264481d907bf)) (.fork
      (.leaf 0x45d5732b21) (.leaf 0x53f29588e0))) (.fork (.fork (.leaf 0x57641820b7)
      (.leaf 0x1882b883b756b0900)) (.fork (.leaf 0x53d608afeb) (.leaf 0x92582bc132091))))))

/-- A part of `db8_70`. -/
def db8_70_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x226111) (.leaf 0x61e2539170))
      (.leaf 0x4a9e2f7103)) (.fork (.leaf 0x4ddcf7e7ab) (.leaf 0xcc3))) (.fork (.fork (.fork
      (.leaf 0x2257129) (.leaf 0x44ae2020ad)) (.leaf 0x8f64762389188889)) (.fork
      (.leaf 0x3a7d88ec33) (.leaf 0x664ae7528a89d)))) (.fork (.fork (.fork (.fork (.leaf 0x16bab59)
      (.leaf 0x2e2124a894c4011ea8c5)) (.leaf 0x5d5e9ff4af)) (.fork (.leaf 0x5d5d28e8f7)
      (.leaf 0x14f9))) (.fork (.fork (.fork (.leaf 0x440413208f) (.leaf 0x8e0))
      (.leaf 0xba8496a004da5)) (.fork (.leaf 0x4455d7ae9f) (.leaf 0x1668a08))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11ee8f5) (.leaf 0x92544781720af)) (.leaf 0x53d653b243)) (.fork
      (.leaf 0x445d1c68c5) (.leaf 0xb97))) (.fork (.fork (.fork (.leaf 0x295d4ac) (.leaf 0x1714))
      (.leaf 0x1bccc2b)) (.fork (.leaf 0x20a2dfb) (.leaf 0x881ba858a2c49)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1d40e9e) (.leaf 0x492a254099)) (.leaf 0xb585932c715e8767)) (.fork
      (.leaf 0x32156b2af5) (.leaf 0x5c424ab17088bc409186107))) (.fork (.fork (.leaf 0x52b41820ad)
      (.leaf 0x2c58ec9)) (.fork (.leaf 0x528dfe6fe9) (.leaf 0xa79c5e22ea8e0084830815a091))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1124890) (.leaf 0x45e62528c3))
      (.leaf 0x5c4626b12b)) (.fork (.leaf 0x314519a89b) (.leaf 0xa71))) (.fork (.fork (.fork
      (.leaf 0x249b24b) (.leaf 0x5c516b8904)) (.leaf 0x125492549022009fb)) (.fork
      (.leaf 0x498590ac53) (.leaf 0x310175092fc9562f1135880233820e08f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x199ecc9) (.leaf 0x92544a918a0b7)) (.leaf 0x61f6ea3715)) (.fork
      (.leaf 0x3f7d4069e5) (.leaf 0x310174db874a9a54929b8bd45c226b10263c2cad3f60cb))) (.fork (.fork
      (.fork (.leaf 0x48dc146099) (.leaf 0x0)) (.leaf 0x414a004e95)) (.fork (.leaf 0x445dfd6fcd)
      (.leaf 0x44ce202d75))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14eea71)
      (.leaf 0x4932485120881041c1960b7)) (.leaf 0x5d5654b255)) (.fork (.leaf 0x52951da8e3)
      (.leaf 0x61de4c2107))) (.fork (.fork (.fork (.leaf 0xb8a5c4ae2170e) (.leaf 0x129b))
      (.leaf 0x116e8803f29ae68c2)) (.fork (.leaf 0x61cdbcedb5) (.leaf 0xb88c95626a099)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1feaff3) (.leaf 0x35cd88eb1b)) (.leaf 0xb8a49698fc7cb)) (.fork
      (.leaf 0x587d726b43) (.leaf 0xb8ac4adff8fcd))) (.fork (.fork (.leaf 0x58ac2260b9)
      (.leaf 0x3fa1d78d906322380f680af)) (.fork (.leaf 0x5c5601b003) (.leaf 0x4aaa54d2a4))))))

/-- A part of `db8_70`. -/
def db8_70_20 : Bank ℕ :=
  .fork db8_70_18 db8_70_19

/-- A part of `db8_70`. -/
def db8_70_21 : Bank ℕ :=
  .fork db8_70_17 db8_70_20

/-- A part of `db8_70`. -/
def db8_70_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x58bac55628))
      (.leaf 0x7e2609b043)) (.fork (.leaf 0x61e42120cd) (.leaf 0xdf5))) (.fork (.fork (.fork
      (.leaf 0x201b009) (.leaf 0x44058a6c4758d230815e09b)) (.leaf 0x188295345e9994819)) (.fork
      (.leaf 0x620d73eb59) (.leaf 0x497e00eedb)))) (.fork (.fork (.fork (.fork (.leaf 0x1642b1b)
      (.leaf 0x53fa94b25492145c2202b26470030416e0af)) (.leaf 0x585e77f379)) (.fork
      (.leaf 0x53f528a8e1) (.leaf 0x620a54d2a4880b328136091))) (.fork (.fork (.fork
      (.leaf 0x2ea374b) (.leaf 0x1879)) (.leaf 0xa7c4919b228e6)) (.fork (.leaf 0x3f35d42e97)
      (.leaf 0x5c42bc525492045ba256fe9066830413208f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x119c8cc) (.leaf 0xa51c92a2511217f582bc132090)) (.leaf 0x61de2df133)) (.fork
      (.leaf 0x1b6a903) (.leaf 0xecc))) (.fork (.fork (.fork (.leaf 0x24c125e) (.leaf 0xb27))
      (.leaf 0x174ab0f53ca2dca67)) (.fork (.leaf 0x2c46cc5) (.leaf 0x188095245e226a107)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1b24d90) (.leaf 0x2e2970e92ac5b820e0c3)) (.leaf 0x7e2f107879))
      (.fork (.leaf 0x29daa63) (.leaf 0x7e26e9562a955c95649916e88129a53f2107))) (.fork (.fork
      (.leaf 0x495c18609b) (.leaf 0x8bf3a856408c8)) (.fork (.leaf 0x4905fd2fd5)
      (.leaf 0x310170eaf2492a25510166723c0212099)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf1c78c) (.leaf 0xc3b497a00c8fe)) (.leaf 0x53f62f3115)) (.fork (.leaf 0x27e519a887)
      (.leaf 0xdb4))) (.fork (.fork (.fork (.leaf 0x22e7171) (.leaf 0x1102))
      (.leaf 0xec675e3a79abc9dd)) (.fork (.leaf 0x3b7590ac35) (.leaf 0x628a33d13a889)))) (.fork
      (.fork (.fork (.fork (.leaf 0x18a4c50) (.leaf 0x171092544a91ec8c5)) (.leaf 0x5c3ebc75d9))
      (.fork (.leaf 0x2e554d29bf) (.leaf 0x3aad8a69fb))) (.fork (.fork (.fork (.leaf 0x4484172091)
      (.leaf 0x1002)) (.leaf 0x3f112a482637ed4e0944)) (.fork (.leaf 0x490dd7eeab) (.leaf
      (words [0x8cd083032c170091, 0xb36d756afb14d88e, 0x92a2e11027f53b71, 0x145796bb129b92bc,
      0xb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x128c944) (.leaf 0x92fc4d6206c49))
      (.leaf 0x578e4bf24b)) (.fork (.leaf 0x49051c28cd) (.leaf 0x1245))) (.fork (.fork (.fork
      (.leaf 0x29eb4f3) (.leaf 0x2250099)) (.leaf 0x1872af44e42018c83)) (.fork (.leaf 0x44a5b4ad73)
      (.leaf 0x24ab24c89a44ac18609b)))) (.fork (.fork (.fork (.fork (.leaf 0x1db8eda)
      (.leaf 0x492a264091)) (.leaf 0x297124288b3af98cc7bb)) (.fork (.leaf 0x44cd6aeb1b)
      (.leaf 0x295d256921baad64c8ce))) (.fork (.fork (.leaf 0x53f42220ad)
      (.leaf 0x1886b8a3b6d6b8904)) (.fork (.leaf 0x53a6072fe9) (.leaf 0x188095245e1fd28e0))))))

/-- A part of `db8_70`. -/
def db8_70_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x212107) (.leaf 0x14b89214459d7cc66))
      (.leaf 0x4a762e3103)) (.fork (.leaf 0x22e6815) (.leaf 0xcbf))) (.fork (.fork (.fork
      (.leaf 0x224311f) (.leaf 0x222f101)) (.leaf 0x8f64762389188887)) (.fork (.leaf 0x36958f2c29)
      (.leaf 0x7ff3fd1fd4fcc)))) (.fork (.fork (.fork (.fork (.leaf 0x16b2b57)
      (.leaf 0x49291880af)) (.leaf 0x5d2e9e74ad)) (.fork (.leaf 0x5d3527a8f7) (.leaf 0x814)))
      (.fork (.fork (.fork (.leaf 0x3107881) (.leaf 0x174d)) (.leaf 0x174a92a3ff1b4a8f4)) (.fork
      (.leaf 0x440dd56ea1) (.leaf
      (words [0xa084f2830c170091, 0x88ec35615acad636, 0xa51b4cd9d6afb14d, 0x903fa5fa8fcc750b,
      0x20a76496a49924a8, 0x16])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11e28ed)
      (.leaf 0x2e955e49534956499242750ac9815e08f)) (.leaf 0x52e64c3243)) (.fork
      (.leaf 0x440d19e8c5) (.leaf 0xf17))) (.fork (.fork (.fork (.leaf 0x9e64f2a7913c6)
      (.leaf 0x2e29129)) (.leaf 0x1bccc29)) (.fork (.leaf 0x3afdb26d61)
      (.leaf 0x5d2ac552ab930c956499178899b324226107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bf6df7) (.leaf 0x170e92545e6254099)) (.leaf 0xb585932c715e8765)) (.fork
      (.leaf 0x312563aaf5) (.leaf 0x92b4932485102))) (.fork (.fork (.leaf 0x528c16e0ad)
      (.leaf 0x14fea573afd1c47b6)) (.fork (.leaf 0x4a7608afd7)
      (.leaf 0x62025492468bc3fa51c00af)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1034818) (.leaf 0x2010edc6422d612000cb)) (.leaf 0x58ae2f7121)) (.fork
      (.leaf 0x311d18689b) (.leaf 0x1887))) (.fork (.fork (.fork (.leaf 0x248f241)
      (.leaf 0x579253a0af)) (.leaf 0x1256926490a2049f9)) (.fork (.leaf 0x495d8f6c53)
      (.leaf 0xba84a6e4aa8cd)))) (.fork (.fork (.fork (.fork (.leaf 0x198acc3)
      (.leaf 0x88bba85b22d75)) (.leaf 0x61dee9770f)) (.fork (.leaf 0x3f553f29e5)
      (.leaf 0x1880c3cdc3a54d29b8bd44d6202ea963c2c993f60cb))) (.fork (.fork (.fork
      (.leaf 0x45e422208f) (.leaf 0x8c4)) (.leaf 0x1bf4d5f)) (.fork (.leaf 0x30feedb)
      (.leaf 0xb88d796252099))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1462a2d)
      (.leaf 0x47a23a91c08c2)) (.leaf 0x5d2e537255)) (.fork (.leaf 0x4a9528a8cd)
      (.leaf 0xc414a9a2f4cca))) (.fork (.fork (.fork (.leaf 0xb12588ac4161e) (.leaf 0x1621))
      (.leaf 0x1e38d5f)) (.fork (.leaf 0x5765b4ad9b)
      (.leaf 0xc3bdd32e235e994ec96a4ad2508bc44a623ecce593044416e0ad)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1fd6fe9) (.leaf 0x8eb)) (.leaf 0x170e92a44a18f07cb)) (.fork (.leaf 0x57956b2b45)
      (.leaf 0x3f1187995345ea2f0cc9))) (.fork (.fork (.leaf 0x58842120b9) (.leaf 0x2cd14100a5))
      (.fork (.leaf 0x588608aff5) (.leaf 0x45d22e116e))))))

/-- A part of `db8_70`. -/
def db8_70_24 : Bank ℕ :=
  .fork db8_70_22 db8_70_23

/-- A part of `db8_70`. -/
def db8_70_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1860c1) (.leaf 0x7e3bf15f88))
      (.leaf 0x4956253101)) (.fork (.leaf 0x7e2c226109) (.leaf 0x1f87))) (.fork (.fork (.fork
      (.leaf 0x2205100) (.leaf 0x4455d3ed73)) (.leaf 0x188695545f999c81b)) (.fork
      (.leaf 0x35cd88ec29) (.leaf 0xba5587a9e516e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d21688b42) (.leaf 0x49281840af)) (.leaf 0x578e96f4a3)) (.fork (.leaf 0x57a520a8f1)
      (.leaf 0xa2b))) (.fork (.fork (.fork (.leaf 0x1872c3861bb0d986a) (.leaf 0x15db))
      (.leaf 0x161e9253fc9b368ea)) (.fork (.leaf 0x3fa5d7ae95) (.leaf 0x44a623ed73))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x11ce8e1) (.leaf 0x47b23b11c48c4)) (.leaf 0x4f1e537237))
      (.fork (.leaf 0x410d2768b9) (.leaf 0x8b84409f988c4))) (.fork (.fork (.fork (.leaf 0x254f2a5)
      (.leaf 0x447e22afcb)) (.leaf 0x2ea9628a7e45e1be8a77)) (.fork (.leaf 0x3a7dae6d5f)
      (.leaf 0x1714930a33822009b)))) (.fork (.fork (.fork (.fork (.leaf 0x1b6adaf)
      (.leaf 0xaf1c92a2540c3)) (.leaf 0x2411190753)) (.fork (.leaf 0x2e26a31)
      (.leaf 0x92fc4d6202c51))) (.fork (.fork (.leaf 0x4a94222099) (.leaf 0x12a692b3aad64c8ce))
      (.fork (.leaf 0x495dffefd7) (.leaf 0x4905fd4106)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf807be) (.leaf 0xb8a3b756b8904)) (.leaf 0x578e26711f)) (.fork
      (.leaf 0x2bcd136891) (.leaf 0x100b))) (.fork (.fork (.fork (.leaf 0x22ff17b)
      (.leaf 0x1820af)) (.leaf 0xffc7f93fa1f949e7)) (.fork (.leaf 0x445d8cec49)
      (.leaf 0xb88c4d419a08f)))) (.fork (.fork (.fork (.fork (.leaf 0x18fec7b)
      (.leaf 0x92544a91ec8c5)) (.leaf 0x61dec3f5e3)) (.fork (.leaf 0x3a553ca9db) (.leaf 0x1713)))
      (.fork (.fork (.fork (.leaf 0x44d419a091) (.leaf 0x8f4)) (.leaf 0x14ec9dd)) (.fork
      (.leaf 0x52e5dbaebf) (.leaf 0x31074b9952498648e0cd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13cc9e4) (.leaf 0x7e230f3710b87497e4ad12a880ac9120a8cc)) (.leaf 0x58ae54f24d))
      (.fork (.leaf 0x497d1fe8cd) (.leaf 0x5ab2c91634af2))) (.fork (.fork (.fork
      (.leaf 0xaf4579abc95e2) (.leaf 0x1241)) (.leaf 0x1028779)) (.fork (.leaf 0x528db36d91)
      (.leaf 0x174b92ac4d2256106)))) (.fork (.fork (.fork (.fork (.leaf 0x1fa2fcd) (.leaf 0x124a))
      (.leaf 0x15e49264481d907c1)) (.fork (.leaf 0x26e2b35) (.leaf 0x2dc15a08f))) (.fork (.fork
      (.leaf 0x578c1960b7) (.leaf 0x3f0cf1b)) (.fork (.leaf 0x576dffeff5)
      (.leaf 0xaedd2bc1860ad))))))

/-- A part of `db8_70`. -/
def db8_70_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeb875a) (.leaf 0xb885792971134))
      (.leaf 0x5296243117)) (.fork (.leaf 0x53e502a7bb) (.leaf 0x13cb))) (.fork (.fork (.fork
      (.leaf 0x226b133) (.leaf 0x44ae242d75)) (.leaf 0xb4c5a12c695f89bf)) (.fork
      (.leaf 0x3aa58a2c33) (.leaf 0xa7a4909fd48e2)))) (.fork (.fork (.fork (.fork (.leaf 0x173cb9c)
      (.leaf 0x576c15a08f)) (.leaf 0x62069fb4b7)) (.fork (.leaf 0x61e527a901)
      (.leaf 0x95249516488cc))) (.fork (.fork (.fork (.leaf 0x443414a091) (.leaf 0x1750))
      (.leaf 0x174c92b3ff9b4e8f6)) (.fork (.leaf 0x44cddb6e9f)
      (.leaf 0xc405c42bcb5db92d49324951017f4b675aeacc94668424170099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x12028ff) (.leaf 0x17158b8841c19608f)) (.leaf 0x53fe54f243)) (.fork
      (.leaf 0x44ad1ee8c5) (.leaf 0x174f))) (.fork (.fork (.fork (.leaf 0xa5e52ea9714b6)
      (.leaf 0x1711)) (.leaf 0x11668904431f98c47)) (.fork (.leaf 0x4455b22d73)
      (.leaf 0x188095245e0220107)))) (.fork (.fork (.fork (.fork (.leaf 0x1d68eb2)
      (.leaf 0x249512a)) (.leaf 0x1b6877b)) (.fork (.leaf 0x35cd636afd)
      (.leaf 0x92ac91a2f117089ac45e204107))) (.fork (.fork (.leaf 0x52dc1960ad)
      (.leaf 0x2c555da766ad111d87c0)) (.fork (.leaf 0x52b5ffafe9)
      (.leaf 0x2e9b4ad92a490a48117063c0424132091)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11748b8) (.leaf 0x5c3abc525492045ba252d7546102b4132091)) (.leaf 0x5d362e312b))
      (.fork (.leaf 0x31951c289b) (.leaf 0x1501))) (.fork (.fork (.fork (.leaf 0x24a324d)
      (.leaf 0xac)) (.leaf 0x92d494248c9fb)) (.fork (.leaf 0x52b58f2c65) (.leaf 0x53fa95c8e2))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ac0d5e) (.leaf 0x2e1cd7505c82b413008e))
      (.leaf 0x7e26eab74b)) (.fork (.leaf 0x22faa77) (.leaf 0x1f89c41e1e60a5009))) (.fork (.fork
      (.leaf 0x490c15e09b) (.leaf 0x11788943a7d6348c2)) (.fork (.leaf 0x4485feafcd)
      (.leaf 0xc405c45db6901))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x15eaaf3)
      (.leaf 0x14a5471030816e0af)) (.leaf 0x620e54f261)) (.fork (.leaf 0x52bd1ee8e3)
      (.leaf 0xc404a922f0cc8))) (.fork (.fork (.fork (.leaf 0x2e2b70f) (.leaf 0x1171))
      (.leaf 0x116e8803f29aea8c2)) (.fork (.leaf 0x30f6db5) (.leaf 0xc404a924ab178)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2006ffd) (.leaf 0x578a26b1216b9b0ac15a091))
      (.leaf 0x187a8b93c69984811)) (.fork (.leaf 0x5c3d6aeb4d) (.leaf 0xc405c396ac8fe))) (.fork
      (.fork (.leaf 0x5c4419a0c3) (.leaf 0x40098fc0c1)) (.fork (.leaf 0x5d5609affd)
      (.leaf 0x53da9e94f2))))))

/-- A part of `db8_70`. -/
def db8_70_27 : Bank ℕ :=
  .fork db8_70_25 db8_70_26

/-- A part of `db8_70`. -/
def db8_70_28 : Bank ℕ :=
  .fork db8_70_24 db8_70_27

/-- A part of `db8_70`. -/
def db8_70_29 : Bank ℕ :=
  .fork db8_70_21 db8_70_28

/-- A part of `db8_70`. -/
def db8_70_30 : Bank ℕ :=
  .fork db8_70_14 db8_70_29

/-- The clauses of the refutation of the board 8_70. -/
def db8_70 : Bank ℕ :=
  db8_70_30

end RACatalog.S4N0.RA2997
