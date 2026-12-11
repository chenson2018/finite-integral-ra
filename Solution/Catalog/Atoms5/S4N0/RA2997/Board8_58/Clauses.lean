/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_58 of $2997_{3013}$

The board of the chart 58 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_58.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_58. -/
def board8_58 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0x358d6420c8318c1b, 0x6818c6f7bc8418c6,
        0x6420c6304d6b5ad, 0x8c6f23de31ad6b21, 0x18c131ad6b5ad0f7, 0xf7bc635908b58c84,
        0x635ad6b5a1ef18c8, 0xc845916420c6304c, 0xad6b40c6f7bdef7a, 0x5916318c1318c8b5,
        0x87bdef7bc6322c84, 0x8304c6420d6b5ad6, 0xc831bde45ac6318c, 0x8c8422d6b5ad031b,
        0x18d6458c6318c131, 0x45ad6b5a1ef23c63, 0x6358d6304c8320c6, 0xdef1908f1bde318c,
        0x8c1318d645916f7b, 0x7bdef78def78c6f1, 0x31916b20def7bde3, 0xef1bde378c6f04d6,
        0x8b5bdef7bc6f7bd, 0xbde318c1f18c6359, 0x7bdef78def7bc6f7, 0x304c6f58c6459163,
        0xef1bdef78def78de, 0xc635ac845ac6f7bd, 0xbdef7bdef18c1318, 0x5ac8318def7bde37,
        0xf7bdef04de378c64, 0x631bdef7bc6f78de, 0xc1f18de378d6422c, 0xbdef78def78def7b,
        0x7bdef18de37bde47, 0xf1bfffffff307def, 0xe31bc6f7bc8f7bde, 0xfffffe137bdef7bd,
        0xbdef23def7bde37f, 0x87fff7bdef18de31, 0xf7bdef7bc6ffffff, 0xef78c6f7bc637bc8,
        0xdef78dffffe1ffff, 0xbdef1bc8f78c6f7b, 0x1bfff87ffffcdef7, 0xf23def18c6f7bdef,
        0x1fffffff8def7bde, 0xc6f78def7bde37fe, 0xffff7bdef7bc8f1b, 0x1bdef7bc6307ffff,
        0xf7bdef791e378def, 0x137fffffffe]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0xc0680, 0x0, 0x2036000000, 0x0, 0x818c0000000000, 0x0, 0x6000000000000000, 0xd, 0x0,
        0x2d0080, 0x0, 0x84086000000, 0x0, 0x20400e0000000000, 0x0, 0xa400000000000000, 0x18000])⟩

/-- A part of `db8_58`. -/
def db8_58_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x3131890c46))
      (.leaf 0x4c3a34c893)) (.fork (.fork (.leaf 0x4c8cf9e775) (.leaf 0xa17c351f508e6))
      (.leaf 0x74a3989c38cf3))) (.fork (.fork (.fork (.leaf 0x34c9a5cd2c) (.leaf 0xb3fd57611afb3))
      (.leaf 0xb2a4bba154afd)) (.fork (.leaf 0x59d5886c1b) (.leaf 0x3a59cc8e1e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12f0976) (.leaf 0x1c33b3fd5766450de)) (.leaf 0x435211c9a1)) (.fork
      (.fork (.leaf 0x25deb03) (.leaf 0xf6d)) (.leaf 0x5ed2cace63))) (.fork (.fork (.fork
      (.leaf 0x25c72e1) (.leaf 0x46951cc7c4)) (.leaf 0x4bba348bf7)) (.fork (.leaf 0x5ed665b2f1)
      (.leaf 0x513a8108a0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1084840)
      (.leaf 0x2acee9b)) (.leaf 0x1f10ee8721)) (.fork (.fork (.leaf 0x234a9af) (.leaf 0x142f))
      (.leaf 0x1c32bd03ec9ad68e6))) (.fork (.fork (.fork (.leaf 0x1f8efc1) (.leaf 0x11c4))
      (.leaf 0x1688ab34c8a1bcb2f)) (.fork (.leaf 0x482df8ef59) (.leaf 0xfc6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2c095fcafc) (.leaf 0xbda55c289d20a)) (.leaf 0x1c3ca274cb1b04a19))
      (.fork (.leaf 0x211abe9) (.leaf 0x34f18340c1))) (.fork (.fork (.fork (.leaf 0x2acf563)
      (.leaf 0x55c61d07c4)) (.leaf 0x2f39558a1b47c989a7c0)) (.fork (.leaf 0x1ee8ec0717)
      (.leaf 0x2c095c8ad0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e)
      (.leaf 0x3636b21)) (.leaf 0xb3a4711a788b1)) (.fork (.fork (.leaf 0x23ea8e5) (.leaf 0x1c3d))
      (.leaf 0x5a1aca8d37))) (.fork (.fork (.fork (.leaf 0x1c64e30) (.leaf 0x360efa8626ac813fc7c5))
      (.leaf 0x167caad4349f60b25)) (.fork (.leaf 0x55c5b06d33) (.leaf 0xee8760)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13f69f9) (.leaf 0x2cf5678a04b4e1a6c9d3)) (.leaf 0x1678a014b81a6c9d3))
      (.fork (.fork (.leaf 0x5e5d642b03) (.leaf 0xadf)) (.leaf 0x5f42690ec008f))) (.fork (.fork
      (.fork (.leaf 0x2813407) (.leaf 0x2cac7c4)) (.leaf 0xc41)) (.fork (.leaf 0x70f6ae355d)
      (.leaf 0x1f64f6c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11608ae)
      (.leaf 0xbd3558a8811fc)) (.leaf 0x2ca95c896f)) (.fork (.fork (.leaf 0x211aae5) (.leaf 0xbf9))
      (.leaf 0x1f8ce1f))) (.fork (.fork (.fork (.leaf 0x21d30e5) (.leaf 0x4691eb07c5))
      (.leaf 0x273135c977)) (.fork (.leaf 0x5e7e1a70ad) (.leaf 0x2fa1348760)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2ff17f0bf6) (.leaf 0x1562ab0510287d201)) (.leaf 0x8e24699eb0acb))
      (.fork (.leaf 0x25debfd) (.leaf 0x1565))) (.fork (.fork (.fork (.leaf 0x2f4379d)
      (.leaf 0x1b1bb3a55c685cfa8)) (.leaf 0xf9c73d)) (.fork (.leaf 0x2c815a084d)
      (.leaf 0xb3a554a61cfa8))))))

/-- A part of `db8_58`. -/
def db8_58_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x38667c5))
      (.leaf 0x50c211c89d)) (.fork (.fork (.leaf 0x211a8a1) (.leaf 0xae5))
      (.leaf 0x9914bc1a32896))) (.fork (.fork (.fork (.leaf 0x1ac0d5e) (.leaf 0x211a7c5))
      (.leaf 0x1672aa84c31f4cb1d)) (.fork (.leaf 0x6c458aec43) (.leaf 0xf74760)))) (.fork (.fork
      (.fork (.fork (.leaf 0x135e9a9) (.leaf 0x434a1189af)) (.leaf 0x47d23489ab)) (.fork (.fork
      (.leaf 0x513d67eae5) (.leaf 0x1b1b)) (.leaf 0x1c3cb3f3a2d1cc7c4))) (.fork (.fork (.fork
      (.leaf 0x265b327) (.leaf 0x38667c4)) (.leaf 0xb2a501a384c17)) (.fork (.leaf 0x6c1eabb553)
      (.leaf 0xe51))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1126891) (.leaf 0x387afb3))
      (.leaf 0x4702269120843)) (.fork (.fork (.leaf 0x285e9fd) (.leaf 0x11a5))
      (.leaf 0x3181834bd1))) (.fork (.fork (.fork (.leaf 0x21ab0cf) (.leaf 0x47d23489ae))
      (.leaf 0x2d1956a9934389f80b3f)) (.fork (.leaf 0x6c6df8efa9) (.leaf 0x4c323488e7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x178cbc4) (.leaf 0x1b06d3d)) (.leaf 0x273134896f)) (.fork
      (.leaf 0x43a58c2be9) (.leaf 0x1f64c4c5952398f880f3))) (.fork (.fork (.fork (.leaf 0x2cff679)
      (.leaf 0x1c33)) (.leaf 0x17b4ab8513a414c5b)) (.fork (.leaf 0x4fc26a133c843)
      (.leaf 0x50ba1188e7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf8a7c1)
      (.leaf 0x2d12c1b)) (.leaf 0x1b109004379d348ed)) (.fork (.fork (.leaf 0x2aa28ab)
      (.leaf 0xc60)) (.leaf 0x5a22cacd3d))) (.fork (.fork (.fork (.leaf 0x1d18e8a)
      (.leaf 0x120a8d2434d89a7c4)) (.leaf 0xb29)) (.fork (.leaf 0x3abad83) (.leaf 0x13989ae))))
      (.fork (.fork (.fork (.fork (.leaf 0x1548aa2) (.leaf 0x59fe812d3d)) (.leaf 0xd8350c261c9ff))
      (.fork (.leaf 0x6c4566ab21) (.leaf 0x5fe2258ee80a3))) (.fork (.fork (.fork (.leaf 0x288b441)
      (.leaf 0x265a7c4)) (.leaf 0x179eaad47d18927c2)) (.fork (.leaf 0x70ced1367f)
      (.leaf 0x30697f8be8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11ce8e3)
      (.leaf 0xe1e59f91cc7c4)) (.leaf 0x3ec9ed8997)) (.fork (.fork (.leaf 0x2386ad1) (.leaf 0xb21))
      (.leaf 0xa275021c8e8a0))) (.fork (.fork (.fork (.leaf 0x23ef1f3) (.leaf 0x120b))
      (.leaf 0x3db1eb0bd9)) (.fork (.leaf 0x4cb64171a7) (.leaf 0xfa86212c813fc7ba)))) (.fork (.fork
      (.fork (.fork (.leaf 0x63031798b8c5a) (.leaf 0x8e2469deb0c4d)) (.leaf 0x501a118adf)) (.fork
      (.leaf 0x280ec1b) (.leaf 0x7ce))) (.fork (.fork (.fork (.leaf 0x1f667c3)
      (.leaf 0xbdade8689d2f1)) (.leaf 0x18acbc5)) (.fork (.leaf 0x3ea1eb0875) (.leaf 0x18c0c1a))))))

/-- A part of `db8_58`. -/
def db8_58_2 : Bank ℕ :=
  .fork db8_58_0 db8_58_1

/-- A part of `db8_58`. -/
def db8_58_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x2646775))
      (.leaf 0x50c211c89b)) (.fork (.fork (.leaf 0x6c44f9e7bb) (.leaf 0x59fa1a8ae5))
      (.leaf 0x86f42b1a0a9a4))) (.fork (.fork (.fork (.leaf 0x1a7ad37)
      (.leaf 0x2cff1a4846bd658987c4)) (.leaf 0x1672aa84c31f4cb1b)) (.fork (.leaf 0x5a258aec1b)
      (.leaf 0x2f69656)))) (.fork (.fork (.fork (.fork (.leaf 0x269134099e) (.leaf 0x27e93549a0))
      (.leaf 0x47d23489a9)) (.fork (.fork (.leaf 0x280eae5) (.leaf 0x10d4)) (.leaf 0x5ed2cace65)))
      (.fork (.fork (.fork (.leaf 0x261f30d) (.leaf 0x1f647c4)) (.leaf 0xb2a501a384c15)) (.fork
      (.leaf 0x59ce85f409) (.leaf 0x156f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ac854)
      (.leaf 0x289ef6d)) (.leaf 0x4712271124841)) (.fork (.fork (.leaf 0x261a9fd) (.leaf 0x12f0))
      (.leaf 0x167caaf))) (.fork (.fork (.fork (.leaf 0x211f08d) (.leaf 0x4691eb09af))
      (.leaf 0xb33)) (.fork (.leaf 0x513df8ef6d) (.leaf 0xfc3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5952ca164cb24) (.leaf 0x513a348d3c)) (.leaf 0x1dd0ec072b)) (.fork
      (.leaf 0x435589abe9) (.leaf 0x1f50c4259027f8f740e9))) (.fork (.fork (.fork (.leaf 0x2ae356d)
      (.leaf 0x7c4)) (.leaf 0x2f49560a1f47e98ae7c8)) (.fork (.leaf 0x4fd26a9340841)
      (.leaf 0xb3f55721a8fb2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe7c73c)
      (.leaf 0x21bebe9)) (.leaf 0xd8347da1a88e3)) (.fork (.fork (.leaf 0x261a897) (.leaf 0xc1b))
      (.leaf 0x5a1aca8d39))) (.fork (.fork (.fork (.leaf 0x3951ca0e4e) (.leaf 0x3d6535e7c5))
      (.leaf 0x167caad4349f60b27)) (.fork (.leaf 0x2d0ed3d) (.leaf 0x21aa774)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1430a16) (.leaf 0x6c1ecfd1a486a3d6189a8e6)) (.leaf 0xd8350c261c9f9))
      (.fork (.leaf 0x5ed567eb03) (.leaf 0x7ac2b4135c099))) (.fork (.fork (.fork (.leaf 0x286f435)
      (.leaf 0x156cab54ca264d0e9)) (.leaf 0x179eaad47d188e7c2)) (.fork (.leaf 0x5e86cff657)
      (.leaf 0x435211c9a4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11c68e1)
      (.leaf 0x7572d0ce97)) (.leaf 0x31317f8979)) (.fork (.fork (.leaf 0x21a6b2b) (.leaf 0x8e5))
      (.leaf 0x9054711c669ae))) (.fork (.fork (.fork (.leaf 0x238b1c3) (.leaf 0x2348f58))
      (.leaf 0x5812b915a0a99)) (.fork (.leaf 0x5ed61d30ad) (.leaf 0xa174c3234908c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x621310187cc3c) (.leaf 0xe1e513a658d82)) (.leaf 0x8e24699eb0acd))
      (.fork (.leaf 0x4c8d8aebfd) (.leaf 0xd2f))) (.fork (.fork (.fork (.leaf 0x18ae7cd)
      (.leaf 0x50ba5e11a4)) (.leaf 0x2cd1604aa3)) (.fork (.leaf 0x31097d0857)
      (.leaf 0xe195e81f648e6))))))

/-- A part of `db8_58`. -/
def db8_58_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e80f2) (.leaf 0x289eae5))
      (.leaf 0x2aa08a7)) (.fork (.fork (.leaf 0x21a68e7) (.leaf 0x1406)) (.leaf 0x2ac8d2d))) (.fork
      (.fork (.fork (.leaf 0x1c3ce1c) (.leaf 0x996c82a1d30d3)) (.leaf 0xb1f)) (.fork
      (.leaf 0x70cd8aec4d) (.leaf 0x437a1589a4)))) (.fork (.fork (.fork (.fork (.leaf 0x13a49d0)
      (.leaf 0xb3f513a3490d47d931351cc7c4)) (.leaf 0x1678a014b81a6c9d1)) (.fork (.fork
      (.leaf 0x2adeb3f) (.leaf 0x108f)) (.leaf 0xeae5a19d2a7cc))) (.fork (.fork (.fork
      (.leaf 0x2813403) (.leaf 0x2d11656)) (.leaf 0x1796aa950c187a7ba)) (.fork (.leaf 0x6c6eae3553)
      (.leaf 0x1ed8f58))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x113a89b)
      (.leaf 0xb4755b26510e4)) (.leaf 0x473228112c843)) (.fork (.fork (.leaf 0x554d3fe9cd)
      (.leaf 0x130c)) (.leaf 0x3609a78cf3))) (.fork (.fork (.fork (.leaf 0x21ab0d3)
      (.leaf 0x16578fac351eb07c5)) (.leaf 0x22a9140855)) (.fork (.leaf 0x513e1d308f)
      (.leaf 0x13989a4)))) (.fork (.fork (.fork (.fork (.leaf 0x17b4bd8)
      (.leaf 0x10de74d2cd5642ad1)) (.leaf 0x60d2ff17d0a9b)) (.fork (.leaf 0x2386c1b)
      (.leaf 0xc56))) (.fork (.fork (.fork (.leaf 0x2d1f68d) (.leaf 0xd885e59f509fe))
      (.leaf 0xc5f)) (.fork (.leaf 0x4ff26b9348843) (.leaf 0x1552a184c3d12c775)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xf9e7c9) (.leaf 0x3866c4d)) (.leaf 0x1b1a90543a1b048f7))
      (.fork (.fork (.leaf 0x211a9a5) (.leaf 0xd83)) (.leaf 0x1b10bcb3ea1ac29fe))) (.fork (.fork
      (.fork (.leaf 0x1f66fad) (.leaf 0x1eb29af)) (.leaf 0x2cf555898a4341f5cb2b)) (.fork
      (.leaf 0x47d5f62f59) (.leaf 0x2381134890)))) (.fork (.fork (.fork (.fork (.leaf 0x2b41598aca)
      (.leaf 0x59fe812c4d)) (.leaf 0x1c32a224c89d34a0f)) (.fork (.leaf 0x70cd66ab2b)
      (.leaf 0x7b62b911400ad))) (.fork (.fork (.fork (.leaf 0x2abb559) (.leaf 0x167faa950c261afa8))
      (.leaf 0xc4b)) (.fork (.leaf 0x70f6f6b7a1) (.leaf 0xb44559a6450de))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x11ec8f4) (.leaf 0x6c1a86130d)) (.leaf 0x435211c99f)) (.fork (.fork
      (.leaf 0x480566aad1) (.leaf 0x132d)) (.leaf 0x2adce51))) (.fork (.fork (.fork
      (.leaf 0x24031fb) (.leaf 0x9cc)) (.leaf 0x42aa118be3)) (.fork (.leaf 0x59fe3ef1c5)
      (.leaf 0xbcb554a8607ba)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04)
      (.leaf 0x471234ef58)) (.leaf 0x501a118ae1)) (.fork (.leaf 0x2acac57) (.leaf 0x7cb))) (.fork
      (.fork (.fork (.leaf 0x437cf9e761) (.leaf 0x50b9f50ae5)) (.leaf 0x74a3989c38cf1)) (.fork
      (.leaf 0x4c3a34c891) (.leaf 0x2c81638b1a))))))

/-- A part of `db8_58`. -/
def db8_58_5 : Bank ℕ :=
  .fork db8_58_3 db8_58_4

/-- A part of `db8_58`. -/
def db8_58_6 : Bank ℕ :=
  .fork db8_58_2 db8_58_5

/-- A part of `db8_58`. -/
def db8_58_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x31818b8c5a))
      (.leaf 0x50ba11889b)) (.fork (.fork (.leaf 0x6c1cf8a7bb) (.leaf 0xb3f43511ce8ab))
      (.leaf 0x74b3991c3ccf3))) (.fork (.fork (.fork (.leaf 0x34f1a70d36)
      (.leaf 0x2cff08d7d9bd658987c4)) (.leaf 0xb2a4bba154aff)) (.fork (.leaf 0x59fd89ac1b)
      (.leaf 0x1668b02)))) (.fork (.fork (.fork (.fork (.leaf 0x132c994)
      (.leaf 0x1b06a184c393fc9fc)) (.leaf 0x435211c9a5)) (.fork (.fork (.leaf 0x261ab21)
      (.leaf 0xfb2)) (.leaf 0x5ecaca8e65))) (.fork (.fork (.fork (.leaf 0x25e32ef)
      (.leaf 0x234a7c4)) (.leaf 0x4bba348bf9)) (.fork (.leaf 0x6c6e65b30f) (.leaf 0xb3e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x109884a) (.leaf 0x2416f59)) (.leaf 0x4702269120841))
      (.fork (.fork (.leaf 0x23ea9af) (.leaf 0x8e7)) (.leaf 0x167caad))) (.fork (.fork (.fork
      (.leaf 0x1f8efc3) (.leaf 0x11c3)) (.leaf 0x1688ab34c8a1bcb31)) (.fork (.leaf 0x50c5f52f6d)
      (.leaf 0xfc1)))) (.fork (.fork (.fork (.fork (.leaf 0x5902c79638b1a) (.leaf 0x1b04d3c))
      (.leaf 0x1dd0ec0729)) (.fork (.leaf 0x2156be9) (.leaf 0x34f18340c3))) (.fork (.fork (.fork
      (.leaf 0x2ae356b) (.leaf 0x21d07c4)) (.leaf 0x17a0aae47d989a7c4)) (.fork
      (.leaf 0x4fc26a133c841) (.leaf 0x482a3889ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe54728) (.leaf 0x387ab2b)) (.leaf 0xd8347da1a88e1)) (.fork (.fork (.leaf 0x23ea8e7)
      (.leaf 0x1409)) (.leaf 0x5a22cacd37))) (.fork (.fork (.fork (.leaf 0x1c8ce44)
      (.leaf 0x265b1a4869bd6589a7c5)) (.leaf 0x167eaae4351f64b25)) (.fork (.leaf 0x2caad3d)
      (.leaf 0xf88774)))) (.fork (.fork (.fork (.fork (.leaf 0x141ca0c) (.leaf 0xd83d9fe8131c4))
      (.leaf 0x167aa024b89a709d3)) (.fork (.fork (.leaf 0x5e85656b03) (.leaf 0x0))
      (.leaf 0x5f42690ec0091))) (.fork (.fork (.fork (.leaf 0x286342f) (.leaf 0x31857d07c4))
      (.leaf 0x1796aa950c18867ba)) (.fork (.leaf 0x5e5eceb657) (.leaf 0x50c211c8a0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x47323911c48e0) (.leaf 0x7572d0ce95))
      (.leaf 0x31317f8977)) (.fork (.fork (.leaf 0x2156b03) (.leaf 0x11f7))
      (.leaf 0x9054711c629ae))) (.fork (.fork (.fork (.leaf 0x234f1a5) (.leaf 0x70f2348f58))
      (.leaf 0x273135c979)) (.fork (.leaf 0x5e861ab0ad) (.leaf 0x21be9a4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x306982cc14) (.leaf 0x70ca8611a486f3a69836b21)) (.leaf 0x470a348acd)) (.fork
      (.leaf 0x4c3d886bfd) (.leaf 0xd2d))) (.fork (.fork (.fork (.leaf 0x2f4f7a5)
      (.leaf 0x1797ab8d0b9f50ae5)) (.leaf 0xf9c73f)) (.fork (.leaf 0x31097d0855)
      (.leaf 0x42aa118be8))))))

/-- A part of `db8_58`. -/
def db8_58_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d40e8) (.leaf 0x2416ad1))
      (.leaf 0x2aa08a5)) (.fork (.fork (.leaf 0x21a68e5) (.leaf 0xb2a)) (.leaf 0x9914bc1a36896)))
      (.fork (.fork (.fork (.leaf 0x1ad4d68) (.leaf 0x3d658989af)) (.leaf 0x1674aa94c39f50b1d))
      (.fork (.leaf 0x6c6d8c2c43) (.leaf 0x1640ad0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x135e9ab) (.leaf 0x1b06a184c3a3489fe)) (.leaf 0x47da34c9ab)) (.fork (.fork
      (.leaf 0x2aa2b21) (.leaf 0x10e8)) (.leaf 0x1c3cb3f3a351cc7c4))) (.fork (.fork (.fork
      (.leaf 0x265b329) (.leaf 0x5e82ab87c4)) (.leaf 0xb2b5022388c17)) (.fork (.leaf 0x6c46acf553)
      (.leaf 0xe54))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x228113889a)
      (.leaf 0xb4655aa64d0e2)) (.leaf 0x4712271124843)) (.fork (.fork (.leaf 0x285e9ff)
      (.leaf 0x11f4)) (.leaf 0x3609a78cf1))) (.fork (.fork (.fork (.leaf 0x21ab0d1)
      (.leaf 0x387bc32a27482a1d28e6)) (.leaf 0x2d1d56c9944391f84b3f)) (.fork (.leaf 0x70f5f8efb3)
      (.leaf 0x1654ae4)))) (.fork (.fork (.fork (.fork (.leaf 0x17a0bce) (.leaf 0xd8d482a1d0d82))
      (.leaf 0x60d2ff17d0a99)) (.fork (.leaf 0x234abfd) (.leaf 0x1f64c4c5952398f880f5))) (.fork
      (.fork (.fork (.leaf 0x2cff67b) (.leaf 0x108d)) (.leaf 0x17b4ab8513a414c5d)) (.fork
      (.leaf 0x4fd26a9340843) (.leaf 0x4c8a5e0896)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf8a7c3) (.leaf 0x3622c43)) (.leaf 0x1b1a90543a1b048f5)) (.fork (.fork
      (.leaf 0x55751ce8ab) (.leaf 0xd3c)) (.leaf 0x1b10bcb3ea1abe9fe))) (.fork (.fork (.fork
      (.leaf 0x1f52fa7) (.leaf 0x5e82348c4d595a39d1567c4)) (.leaf 0x2cf15569894339f58b2b)) (.fork
      (.leaf 0x559dd36e55) (.leaf 0x2389138892)))) (.fork (.fork (.fork (.fork (.leaf 0x155caac)
      (.leaf 0x1a78c1a)) (.leaf 0x1c32a224c89d34a0d)) (.fork (.leaf 0x6c6d67eb21)
      (.leaf 0x5fe2258ee80a5))) (.fork (.fork (.fork (.leaf 0x2abb557) (.leaf 0x501a118ae4))
      (.leaf 0x17a0aae47d98927c4)) (.fork (.leaf 0x6c1ef43797) (.leaf 0x3d615a09ae))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x11d88ea) (.leaf 0xd8848021bce9a)) (.leaf 0x434a11899f))
      (.fork (.fork (.leaf 0x47dd656ad1) (.leaf 0xbfc)) (.leaf 0x2adce4f))) (.fork (.fork (.fork
      (.leaf 0x23ef1f5) (.leaf 0x9af)) (.leaf 0x3db1eb0bdb)) (.fork (.leaf 0x59f63eb1c5)
      (.leaf 0x2399140896)))) (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0)
      (.leaf 0x179eaad47d18987c2)) (.leaf 0xa044239ed8adf)) (.fork (.leaf 0x285ec43)
      (.leaf 0x7c9))) (.fork (.fork (.fork (.leaf 0x4354f8a761) (.leaf 0xbcb50b95ca9ff))
      (.leaf 0x18acbc7)) (.fork (.leaf 0x4c32348891) (.leaf 0x471234cf58))))))

/-- A part of `db8_58`. -/
def db8_58_9 : Bank ℕ :=
  .fork db8_58_7 db8_58_8

/-- A part of `db8_58`. -/
def db8_58_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x36227bb))
      (.leaf 0x50ba11889d)) (.fork (.fork (.leaf 0x70ccf9e7c5) (.leaf 0x285f0d5))
      (.leaf 0x86f42b1a0e9a4))) (.fork (.fork (.fork (.leaf 0x1a7ad39) (.leaf 0x7acb13135e7c4))
      (.leaf 0x1674aa94c39f50b1b)) (.fork (.leaf 0x6c1d89ac43) (.leaf 0x1f50f58)))) (.fork (.fork
      (.fork (.fork (.leaf 0x26b93549a8) (.leaf 0x27e135099e)) (.leaf 0x47da34c9a9)) (.fork (.fork
      (.leaf 0x50c5642ae5) (.leaf 0x1430)) (.leaf 0x5ed2cace69))) (.fork (.fork (.fork
      (.leaf 0x262b313) (.leaf 0x70ce89c7c4)) (.leaf 0xb2b5022388c15)) (.fork (.leaf 0x6c6e89f431)
      (.leaf 0xe4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10e8872) (.leaf 0x3636fa9))
      (.leaf 0x473228112c841)) (.fork (.fork (.leaf 0x261a9ff) (.leaf 0x12ef))
      (.leaf 0x3181834bcf))) (.fork (.fork (.fork (.leaf 0x215b0ab) (.leaf 0x387b7a1b2bd13a4150d4))
      (.leaf 0x1688ab34c8a1bcb35)) (.fork (.leaf 0x6c1df66fa9) (.leaf 0xfb26262ca91cc7c4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x59a2cc9660b2e) (.leaf 0x3a51cc4e1c)) (.leaf 0x273134896d))
      (.fork (.leaf 0x437d8aebe9) (.leaf 0x1f50c4259027f8f740eb))) (.fork (.fork (.fork
      (.leaf 0x2caf655) (.leaf 0xfb1)) (.leaf 0x2f4d562a2047f18ae7ca)) (.fork
      (.leaf 0x4ff26b9348841) (.leaf 0x434a1189a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf8a7bf) (.leaf 0x2646bfd)) (.leaf 0x1b109004379d348eb)) (.fork (.fork
      (.leaf 0x285e8a1) (.leaf 0x9a4)) (.leaf 0x5a22cacd39))) (.fork (.fork (.fork
      (.leaf 0x39a1cc8e62) (.leaf 0x1c3d8d2434d89a7c4)) (.leaf 0x167eaae4351f64b27)) (.fork
      (.leaf 0x2f66d83) (.leaf 0x1898bfc)))) (.fork (.fork (.fork (.fork (.leaf 0x1534a98)
      (.leaf 0xd83c711eb0c4d)) (.leaf 0xd8350c261c9fb)) (.fork (.leaf 0x6c1d656b21)
      (.leaf 0x7ac2b4135c09b))) (.fork (.fork (.fork (.leaf 0x288b43f) (.leaf 0x17d07c4))
      (.leaf 0x17a0aae47d988e7c4)) (.fork (.leaf 0x6c1ecff675) (.leaf 0x27f935c9a4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x11ce8e1) (.leaf 0x360f796b3f4351eb07c5))
      (.leaf 0x3ec9ed8995)) (.fork (.fork (.leaf 0x234aad1) (.leaf 0x9ff))
      (.leaf 0xa275021c8a8a0))) (.fork (.fork (.fork (.leaf 0x23ef1f1) (.leaf 0xf58))
      (.leaf 0x5812b915a0a9b)) (.fork (.leaf 0x70f61d30d5) (.leaf 0x50c634cae5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6263129890c46) (.leaf 0x6c6a89d1a76c1318589abe9))
      (.leaf 0x8e24699eb0ad1)) (.fork (.leaf 0x4cb58c2bfd) (.leaf 0xd32))) (.fork (.fork (.fork
      (.leaf 0x1f627c5) (.leaf 0x285d2f0)) (.leaf 0x2cd1604aa5)) (.fork (.leaf 0x3ea1eb0873)
      (.leaf 0x23889ae))))))

/-- A part of `db8_58`. -/
def db8_58_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x2f6ab03))
      (.leaf 0xb3a4711a788af)) (.fork (.fork (.leaf 0x234a897) (.leaf 0x10d3)) (.leaf 0x2ac8d2f)))
      (.fork (.fork (.fork (.leaf 0x1c3ee1d) (.leaf 0x285f30e8d23ea16407c5))
      (.leaf 0x1674aa94c39f50b21)) (.fork (.leaf 0x70f58c2c4d) (.leaf 0x47da34c9ae)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4ff27f13f49f8) (.leaf 0x59d2388d3c))
      (.leaf 0x167aa024b89a709d1)) (.fork (.fork (.leaf 0x2d0eb35) (.leaf 0xae1))
      (.leaf 0xeae5a19d2e7cc))) (.fork (.fork (.fork (.leaf 0x2813405) (.leaf 0x595a5dd0aa))
      (.leaf 0x1796aa950c187e7ba)) (.fork (.leaf 0x70ceacf55d) (.leaf 0x2862f58))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22a914c8a4) (.leaf 0xbd2558287d1fa)) (.leaf 0x2ca95c896d))
      (.fork (.fork (.leaf 0x2ab69cd) (.leaf 0xbf7)) (.leaf 0x1f8ce1d))) (.fork (.fork (.fork
      (.leaf 0x21d30e3) (.leaf 0xa1846921aa7c5)) (.leaf 0x22a9140857)) (.fork (.leaf 0x5e7e1a70ab)
      (.leaf 0x5e7e1a69a4)))) (.fork (.fork (.fork (.fork (.leaf 0x2fa17c8be2)
      (.leaf 0xe195112644e9a)) (.leaf 0x470a348acb)) (.fork (.leaf 0x23eac4d) (.leaf 0x7cd)))
      (.fork (.fork (.fork (.leaf 0x2f4379b) (.leaf 0x50b9f66ae5)) (.leaf 0x17b4ab8513a414c61))
      (.fork (.leaf 0x2c815a084b) (.leaf 0x2ff112c774)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf9e7cb) (.leaf 0x2ae2d83)) (.leaf 0x1f10ee871f)) (.fork (.fork
      (.leaf 0x21a69a5) (.leaf 0x8a0)) (.leaf 0x1c32bd03ec9ad28e6))) (.fork (.fork (.fork
      (.leaf 0x1f66faf) (.leaf 0x2388f58)) (.leaf 0x167eaae4351f64b2b)) (.fork (.leaf 0x47ddf66f59)
      (.leaf 0xa174231124890)))) (.fork (.fork (.fork (.fork (.leaf 0x2b915c0ade)
      (.leaf 0x59fa3e51f0869bec989a7c5)) (.leaf 0x1c3ca274cb1b04a17)) (.fork (.leaf 0x70f567eb2b)
      (.leaf 0x7b62b911400af))) (.fork (.fork (.fork (.leaf 0x2acf561) (.leaf 0x3db15c88a0))
      (.leaf 0x2f35556a1a47c189a7be)) (.fork (.leaf 0x1ee8ec0715) (.leaf 0x1884be8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x12dc96c) (.leaf 0x286108d)) (.leaf 0x434a1189a1)) (.fork
      (.fork (.leaf 0x482d67ead1) (.leaf 0x144e)) (.leaf 0x5ecaca8e63))) (.fork (.fork (.fork
      (.leaf 0x24031fd) (.leaf 0x155b)) (.leaf 0x42aa118be5)) (.fork (.leaf 0x5e5e61f2f1)
      (.leaf 0x11548a0)))) (.fork (.fork (.fork (.fork (.leaf 0x1a34d18) (.leaf 0x8fa434d8987c4))
      (.leaf 0xa044239ed8ae1)) (.fork (.leaf 0x2caac1b) (.leaf 0x1b068fb43511cc8e4))) (.fork (.fork
      (.fork (.leaf 0x4c3cf76775) (.leaf 0x285cae5)) (.leaf 0x74b3991c3ccf1)) (.fork
      (.leaf 0x4c32348893) (.leaf 0x2ca964cb24))))))

/-- A part of `db8_58`. -/
def db8_58_12 : Bank ℕ :=
  .fork db8_58_10 db8_58_11

/-- A part of `db8_58`. -/
def db8_58_13 : Bank ℕ :=
  .fork db8_58_9 db8_58_12

/-- A part of `db8_58`. -/
def db8_58_14 : Bank ℕ :=
  .fork db8_58_6 db8_58_13

/-- The clauses of the refutation of the board 8_58. -/
def db8_58 : Bank ℕ :=
  db8_58_14

end RACatalog.S4N0.RA2997
