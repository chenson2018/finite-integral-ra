/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_92 of $2997_{3013}$

The board of the chart 92 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_92.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_92. -/
def board8_92 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0x31ac841908318c1b, 0x681bde318def7906,
        0xc831906304d6b5ad, 0xbde31bde478d6422, 0x18c131ad6b5ad037, 0xf211ef18c6b59084,
        0x635ad6b5a06318de, 0xde422c841906304c, 0xad6b43c637bdef7b, 0x18c6320c131908b5,
        0x878c6f211ef18d6b, 0x6304c641916b5ad6, 0xc8f78c6f1ac8458c, 0x10831ad6b5ad0f7b,
        0x18def18d6318c132, 0x45ad6b5a1e423c63, 0x6458c6304c631908, 0xdef191ef7bde318c,
        0x8c1318c645ac8f7b, 0x7bdef7bdef78c637, 0x358c8b22def7bde3, 0xef7bde378c6304c6,
        0xc641bdef7bc6f7bd, 0xbc6f78c1378d641a, 0x7bdef78def78def7, 0x304c6358c8b20d63,
        0xef1bdef1bdef7bde, 0xc641ad6418c6f7bd, 0xbdef7bdef7bc1378, 0x18def791ef7bde31,
        0xffffff87def78c6f, 0xe47bdef7bc6fffff, 0xe1ffbc6378def1bd, 0xbdef78dfffffffff,
        0x7bdef18c6f791ef7, 0xf1bfffffff307fff, 0xe318def23def7bde, 0xfffffe137ffef7bd,
        0x91ef18def7bde37f, 0x7fffffdef7bde37, 0x31bdef7bc6fffff3, 0xfffbdef7bc6f23de,
        0xdef78dffffe137ff, 0x8def7bc8f78de37b, 0x1bfff87ffffffff1, 0xf23c631bdef7bdef,
        0x1fffffffffef7bde, 0xc637bdef7bde37cc, 0xffffffdef7bde478, 0x1bdef7bc6f84dfff,
        0xf9bdef791ef7bc63, 0x1ffffffffff]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x10d80, 0x0, 0x469000000, 0x0, 0x301c0000000000, 0x0, 0xd000000000000000, 0x6, 0x0,
        0x3002180, 0x0, 0x80c05000000, 0x0, 0x6000380000000000, 0x0, 0x1c00000000000000, 0x10040])⟩

/-- A part of `db8_92`. -/
def db8_92_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x3901a64cfb))
      (.leaf 0x3ae6d95)) (.fork (.fork (.leaf 0x2813403) (.leaf 0x1688a93549238a9af))
      (.leaf 0xc506002fd978e976))) (.fork (.fork (.fork (.leaf 0x63a31c98e0c6e)
      (.leaf 0x62930097f0978)) (.leaf 0x16a687e36598e87e7)) (.fork (.leaf 0x42b53c29a5)
      (.leaf 0x269110408f)))) (.fork (.fork (.fork (.fork (.leaf 0x11e28ef) (.leaf 0x1c80883))
      (.leaf 0x5a26acf52b)) (.fork (.fork (.leaf 0x18ae8ef) (.leaf 0x1201))
      (.leaf 0x63730297b2976))) (.fork (.fork (.fork (.leaf 0x1f7afb7) (.leaf 0x1a64c10))
      (.leaf 0x228110484d)) (.fork (.leaf 0x364d8e2bc7) (.leaf 0xeb5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xf3a797) (.leaf 0xb4450225cc9d6)) (.leaf 0x75c61fb0dd)) (.fork (.fork
      (.leaf 0x3ae7d71) (.leaf 0x164f)) (.leaf 0x17aaa09350d3c079c))) (.fork (.fork (.fork
      (.leaf 0x3901c78e3a) (.leaf 0x4ee26d1354978)) (.leaf 0x39a1c8086b)) (.fork
      (.leaf 0x593d3c29d3) (.leaf 0x121d)))) (.fork (.fork (.fork (.fork (.leaf 0x1548aa2)
      (.leaf 0xada)) (.leaf 0x1cbc747)) (.fork (.leaf 0x2caa8b5) (.leaf 0x4d025b8f5d))) (.fork
      (.fork (.fork (.leaf 0x238b1bf) (.leaf 0x87e36598e87e7)) (.leaf 0x1534a0942b1cd0aff)) (.fork
      (.leaf 0x487db2ed15) (.leaf 0x79d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe90746) (.leaf 0x1c80d3368aa415142883)) (.leaf 0x5f25d72e69)) (.fork (.fork
      (.leaf 0x2a57525) (.leaf 0xd45)) (.leaf 0x23fcd0f))) (.fork (.fork (.fork (.leaf 0x1a66d2d)
      (.leaf 0x62830017ec976)) (.leaf 0x278135c841)) (.fork (.leaf 0x4b853a29b3)
      (.leaf 0x1f78e9a62b2cd11e00fd)))) (.fork (.fork (.fork (.fork (.leaf 0x136a9b3)
      (.leaf 0x107f)) (.leaf 0x4e826792ec71f)) (.fork (.leaf 0x266a905) (.leaf 0x3659a64cfb)))
      (.fork (.fork (.fork (.leaf 0x21bf0d9) (.leaf 0x2f92b03)) (.leaf 0x4b6a104ad7)) (.fork
      (.leaf 0x501582ec03) (.leaf 0x28c6c10))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10d4868) (.leaf 0x5951a888af)) (.leaf 0x75c643f1ff)) (.fork (.fork (.leaf 0x238676b)
      (.leaf 0x11c1)) (.leaf 0x24111f4869))) (.fork (.fork (.fork (.leaf 0x1ebcf5c)
      (.leaf 0x75ca8c533f)) (.leaf 0xb2b4b9a3888b1)) (.fork (.leaf 0x2822b03) (.leaf 0x2388d14))))
      (.fork (.fork (.fork (.fork (.leaf 0x17b4bd8) (.leaf 0x48021bc882)) (.leaf 0xb2b42b1a8c797))
      (.fork (.leaf 0x2fe536a979) (.leaf 0x16a6a953df53ac8b4))) (.fork (.fork (.fork
      (.leaf 0x259d2cc) (.leaf 0x28c48a0)) (.leaf 0x1570a27482a1d0b3b)) (.fork (.leaf 0x55c5b06d33)
      (.leaf 0xab8513a4150e8))))))

/-- A part of `db8_92`. -/
def db8_92_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc0fc) (.leaf 0x42aa104882))
      (.leaf 0x595dcd2e5f)) (.fork (.fork (.leaf 0x2827411) (.leaf 0x35196049e0))
      (.leaf 0x7db3d99eb8cfb))) (.fork (.fork (.fork (.leaf 0x19f8cfa) (.leaf 0x26d52f2882))
      (.leaf 0x3cb1db8ec8717)) (.fork (.leaf 0x48654569a9) (.leaf 0x34c98200b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12f2977) (.leaf 0x12e7)) (.leaf 0x22d1104715)) (.fork
      (.leaf 0x43cd20a883) (.leaf 0x63830317b6978))) (.fork (.fork (.fork (.leaf 0x210b083)
      (.leaf 0x15669004379d34b34)) (.leaf 0x304180ca9b)) (.fork (.leaf 0x470582ebef)
      (.leaf 0x1820c06))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1084840)
      (.leaf 0x47153ae976)) (.leaf 0x4cf64371a3)) (.fork (.fork (.leaf 0x26fcef6721) (.leaf 0x8b5))
      (.leaf 0xeb8518267cd93))) (.fork (.fork (.fork (.leaf 0x1cbee5b) (.leaf 0x87f))
      (.leaf 0x282089d)) (.fork (.leaf 0x243ab53) (.leaf 0xf6c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59a2cc9660b2e) (.leaf 0x2749340978)) (.leaf 0x4711a2876b)) (.fork (.leaf 0x2f528f1)
      (.leaf 0x28c0f67))) (.fork (.fork (.fork (.leaf 0x24031ff) (.leaf 0x5f2243cc74))
      (.leaf 0x15648ff4371d30b31)) (.fork (.leaf 0x267ed97) (.leaf 0x1348882)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xee076e) (.leaf 0xeb85591f748ee)) (.leaf 0x3ad6fb7))
      (.fork (.fork (.leaf 0x2b0357f) (.leaf 0x978)) (.leaf 0x1688a044b99a6e9d6))) (.fork (.fork
      (.fork (.leaf 0x1a8ed43) (.leaf 0x110476f)) (.leaf 0xd4268833f178c85f)) (.fork
      (.leaf 0x500d3a29bd) (.leaf 0xe5e)))) (.fork (.fork (.fork (.fork (.leaf 0x13c29db)
      (.leaf 0x12d9)) (.leaf 0x4e926812f0721)) (.fork (.leaf 0x516520a8a1) (.leaf 0x1d70e1d)))
      (.fork (.fork (.fork (.leaf 0x23451a0) (.leaf 0x2f92e69)) (.leaf 0x2a4d4048e04279cb4af9))
      (.fork (.leaf 0x559d8aec11) (.leaf 0x765))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x228113889a) (.leaf 0x1c80cfb)) (.leaf 0x517e67b2cf)) (.fork (.fork
      (.leaf 0x4cf4fd2771) (.leaf 0x1688)) (.leaf 0x4cd2654e3b))) (.fork (.fork (.fork
      (.leaf 0x1f0cf84) (.leaf 0x5189b2cd94)) (.leaf 0x17c89a048798e890b)) (.fork
      (.leaf 0x5f256a6b03) (.leaf 0x1f7acfd)))) (.fork (.fork (.fork (.fork (.leaf 0x1822c0d)
      (.leaf 0x54d2824882)) (.leaf 0x168286c3ed98a07c9)) (.fork (.leaf 0x31c545a979)
      (.leaf 0xeb95599f6e8f0))) (.fork (.fork (.fork (.leaf 0x25bb2db) (.leaf 0x2d130df))
      (.leaf 0x2b0145e90d43e1d68b53)) (.fork (.leaf 0x3ad6d91) (.leaf 0x1c80ada))))))

/-- A part of `db8_92`. -/
def db8_92_2 : Bank ℕ :=
  .fork db8_92_0 db8_92_1

/-- A part of `db8_92`. -/
def db8_92_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x5189c80cfb))
      (.leaf 0x4d05d72e41)) (.fork (.fork (.leaf 0x282740d) (.leaf 0x2cae9e0))
      (.leaf 0x3a69c80cf1))) (.fork (.fork (.fork (.leaf 0x18eac71) (.leaf 0x5fc26d52f0882))
      (.leaf 0x3cb1db8ec8715)) (.fork (.leaf 0x47053a69ab) (.leaf 0x39015b40a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12dc96c) (.leaf 0xe3b)) (.leaf 0x45721f10bc715)) (.fork (.fork
      (.leaf 0x437d1e2883) (.leaf 0x0)) (.leaf 0x31d1820bd9))) (.fork (.fork (.fork
      (.leaf 0x210b07f) (.leaf 0x54a93ac8b4)) (.leaf 0x26b934896f)) (.fork (.leaf 0x46857eebed)
      (.leaf 0x16a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf947c8) (.leaf 0x1140882))
      (.leaf 0x4b8e3831a3)) (.fork (.fork (.leaf 0x26d4ee2721) (.leaf 0x1654))
      (.leaf 0xeb8518267cd91))) (.fork (.fork (.fork (.leaf 0x1c82e3d) (.leaf 0x882))
      (.leaf 0x42aa10487f)) (.fork (.leaf 0x2106adb) (.leaf 0xf67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b695acad4) (.leaf 0x15647dcb15d1e08ee)) (.leaf 0x4711a28765)) (.fork
      (.leaf 0x2f468eb) (.leaf 0x133c96c3d7d368770))) (.fork (.fork (.fork (.leaf 0x24031fb)
      (.leaf 0x595a3888af)) (.leaf 0x15648ff4371d30b2f)) (.fork (.leaf 0x266ad8d)
      (.leaf 0xb2b42b1a8c79a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6765)
      (.leaf 0xe4068ab3ed78c85f)) (.leaf 0x75cdd72e9b)) (.fork (.fork (.leaf 0x2a6b533)
      (.leaf 0x9d7)) (.leaf 0x23f51aa8d03455350764))) (.fork (.fork (.fork (.leaf 0x1a70d36)
      (.leaf 0x274537a882)) (.leaf 0x9dc4da26a92f0843)) (.fork (.leaf 0x4ced4569b3)
      (.leaf 0x1b18d82)))) (.fork (.fork (.fork (.fork (.leaf 0x13ae9d1) (.leaf 0x1083))
      (.leaf 0x275934871f)) (.fork (.leaf 0x28228a1) (.leaf 0x6c934b99fa860))) (.fork (.fork (.fork
      (.leaf 0x21fb0f7) (.leaf 0x2caee69)) (.leaf 0x25b12ce8d14201c78adb)) (.fork
      (.leaf 0x517d8e2c03) (.leaf 0xe686a32c093c079c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x110687d) (.leaf 0x5025c80cfb)) (.leaf 0x50165c72cf)) (.fork (.fork
      (.leaf 0x4b3cef6771) (.leaf 0x1527)) (.leaf 0x3631b04cf1))) (.fork (.fork (.fork
      (.leaf 0x3db1ed0f66) (.leaf 0x75ce67cd96)) (.leaf 0x2f448ef)) (.fork (.leaf 0x595d606af9)
      (.leaf 0x1d34e40)))) (.fork (.fork (.fork (.fork (.leaf 0x17f0bf6) (.leaf 0x4b3d36a771))
      (.leaf 0xb2b42b1a8c799)) (.fork (.leaf 0x300d37e979) (.leaf 0x17c8a9a3e1d3c079c))) (.fork
      (.fork (.fork (.leaf 0x25bb2d7) (.leaf 0x5951a8879a)) (.leaf 0x157aa2c48521e4b45)) (.fork
      (.leaf 0x2f46d47) (.leaf 0xaf8))))))

/-- A part of `db8_92`. -/
def db8_92_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0x22c10fc860))
      (.leaf 0x5a9dd72e5f)) (.fork (.fork (.leaf 0x28c745d) (.leaf 0x2d109e0))
      (.leaf 0x7db3d99eb8cfd))) (.fork (.fork (.fork (.leaf 0x3451a20d0e) (.leaf 0x136a882))
      (.leaf 0x9da4d926a12ec841)) (.fork (.leaf 0x4b3537a9b3) (.leaf 0x1cd0d465812780f380cb))))
      (.fork (.fork (.fork (.fork (.leaf 0x134a9a1) (.leaf 0x1084)) (.leaf 0x45821f90c0717)) (.fork
      (.leaf 0x25ca8b5) (.leaf 0x6c834b19f685e))) (.fork (.fork (.fork (.leaf 0x215b0ab)
      (.leaf 0x2caeb03)) (.leaf 0x34c9a28aa5)) (.fork (.leaf 0x4ced8debf7) (.leaf 0x31c1818978)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c085e) (.leaf 0x22b90f885e))
      (.leaf 0x5a264031c5)) (.fork (.fork (.leaf 0x1a8e79b) (.leaf 0x152a)) (.leaf 0x3ad4d95)))
      (.fork (.fork (.fork (.leaf 0x1d72eb3) (.leaf 0xa995041cccb02))
      (.leaf 0x281d2ce8d63da18048a1)) (.fork (.leaf 0x4d056a6adb) (.leaf 0x135c9a4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1688b42) (.leaf 0x13ae9a5)) (.leaf 0x4b9a108771)) (.fork
      (.leaf 0x2fbd356979) (.leaf 0x5189eda8a0))) (.fork (.fork (.fork (.leaf 0x243f219)
      (.leaf 0xac0517a4350f8)) (.leaf 0xb33)) (.fork (.leaf 0x2822d47) (.leaf 0xb2b59565cd1c4))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef4778) (.leaf 0x1168882))
      (.leaf 0x3ae6fbb)) (.fork (.fork (.leaf 0x2d13683) (.leaf 0x977))
      (.leaf 0x17a8a0835053bc79a))) (.fork (.fork (.fork (.leaf 0x6cb3651b24d90)
      (.leaf 0x517e67a882)) (.leaf 0x3519a28861)) (.fork (.leaf 0x517d45a9bf) (.leaf 0xe5b))))
      (.fork (.fork (.fork (.fork (.leaf 0x1458a2a) (.leaf 0xad5)) (.leaf 0x15f0729)) (.fork
      (.leaf 0x2c9e8b1) (.leaf 0x133a96b3d7536476e))) (.fork (.fork (.fork (.leaf 0x235b1ab)
      (.leaf 0x115c85e)) (.leaf 0x1534a0942b1cd0afd)) (.fork (.leaf 0x482db06d15)
      (.leaf 0x11c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x116a8af) (.leaf 0x1c80d32))
      (.leaf 0x5f268c7413)) (.fork (.fork (.leaf 0x517cfd277b) (.leaf 0xe9b)) (.leaf 0x16a4ab7)))
      (.fork (.fork (.fork (.leaf 0x1f72fb7) (.leaf 0x559243ed14)) (.leaf 0xed472b)) (.fork
      (.leaf 0x75ad6a6b31) (.leaf 0xeb8)))) (.fork (.fork (.fork (.fork (.leaf 0x18aec51)
      (.leaf 0x2f50882)) (.leaf 0x168286c3ed98a07cb)) (.fork (.leaf 0x1cd29df)
      (.leaf 0xeb95599f728f0))) (.fork (.fork (.fork (.leaf 0x9a04cfa67933a) (.leaf 0x43f1b2cc74))
      (.leaf 0xc506002fd978a976)) (.fork (.leaf 0x3ad6d97) (.leaf 0xbe44d0243cc74))))))

/-- A part of `db8_92`. -/
def db8_92_5 : Bank ℕ :=
  .fork db8_92_3 db8_92_4

/-- A part of `db8_92`. -/
def db8_92_6 : Bank ℕ :=
  .fork db8_92_2 db8_92_5

/-- A part of `db8_92`. -/
def db8_92_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x18eac11))
      (.leaf 0x4b9dcbee41)) (.fork (.fork (.leaf 0x2813405) (.leaf 0x2cad1c4))
      (.leaf 0xc526012fe178e978))) (.fork (.fork (.fork (.leaf 0x18eac6f) (.leaf 0x26d5104771))
      (.leaf 0x16a687e36598e87e9)) (.fork (.leaf 0x46fd3a29a9) (.leaf 0x2691104091)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1214908) (.leaf 0xe40)) (.leaf 0x5ea6acb535)) (.fork (.fork
      (.leaf 0x2156883) (.leaf 0x1567)) (.leaf 0x63830317b2978))) (.fork (.fork (.fork
      (.leaf 0x1f7afb9) (.leaf 0x13c09ae)) (.leaf 0x26b934896d)) (.fork (.leaf 0x1d72c73)
      (.leaf 0xc73))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799)
      (.leaf 0xe40699b4552ec8a1)) (.leaf 0x4b8637f1a1)) (.fork (.fork (.leaf 0x26ccede71f)
      (.leaf 0x79b)) (.leaf 0x2f44d45))) (.fork (.fork (.fork (.leaf 0x1c82e3b) (.leaf 0x28ba882))
      (.leaf 0x42aa10487d)) (.fork (.leaf 0x595d3c29d7) (.leaf 0x1461)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1570ab6) (.leaf 0xb414361f6cc50)) (.leaf 0x1cbc749)) (.fork
      (.leaf 0x5a251e28b5) (.leaf 0x133a96b3d7d36476e))) (.fork (.fork (.fork (.leaf 0x238b1c1)
      (.leaf 0x87e36598e87e9)) (.leaf 0xb01)) (.fork (.leaf 0x2656d83) (.leaf 0x26812dc))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1da8ecc764) (.leaf 0xe40699b455142883))
      (.leaf 0x75c5d72e99)) (.fork (.fork (.leaf 0x2a57527) (.leaf 0x13ac978)) (.leaf 0x23fcd11)))
      (.fork (.fork (.fork (.leaf 0x1a66d2f) (.leaf 0x2208ef276f)) (.leaf 0x9da4d926a12ec843))
      (.fork (.leaf 0x4b8d3a69b5) (.leaf 0x1f78e9a62b2cd11e00ff)))) (.fork (.fork (.fork (.fork
      (.leaf 0x137c9bc) (.leaf 0x1081)) (.leaf 0x4e926812f071f)) (.fork (.leaf 0x502516a8a1)
      (.leaf 0x6c834b19fa85e))) (.fork (.fork (.fork (.leaf 0x21bf0db) (.leaf 0x2caae67))
      (.leaf 0x25ad2cc8d041f9c74adb)) (.fork (.leaf 0x51758dec01) (.leaf 0x1a64d14))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x22090fc87c) (.leaf 0x502514085e)) (.leaf 0x500e5c32cd))
      (.fork (.fork (.leaf 0x4b34ef276f) (.leaf 0x1525)) (.leaf 0x24111f486b))) (.fork (.fork
      (.fork (.leaf 0x1ebef5d) (.leaf 0x28c533f)) (.leaf 0xb2b4b9a3888b5)) (.fork (.leaf 0x28c2b53)
      (.leaf 0xb424369f70c52)))) (.fork (.fork (.fork (.fork (.leaf 0x17dcbec) (.leaf 0x1b2cd32))
      (.leaf 0xb2a42a9a88799)) (.fork (.leaf 0x300537a977) (.leaf 0x17c8a9a3e153c079c))) (.fork
      (.fork (.fork (.leaf 0x259f2cd) (.leaf 0x73435196049e0)) (.leaf 0x157aa2c48521e4b43)) (.fork
      (.leaf 0x55edb1ad33) (.leaf 0x5591b2e8ee))))))

/-- A part of `db8_92`. -/
def db8_92_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x595a156d46))
      (.leaf 0x5a25d36e5f)) (.fork (.fork (.leaf 0xa3151828bd45c) (.leaf 0x16049e0))
      (.leaf 0x7dc3da1ebccfb))) (.fork (.fork (.fork (.leaf 0x19facfb) (.leaf 0x468936a882))
      (.leaf 0x3cc1dc0ecc717)) (.fork (.leaf 0x486d45a9ab) (.leaf 0x34c98200b9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x134a99f) (.leaf 0x1341)) (.leaf 0x45721f10bc717)) (.fork
      (.leaf 0x24028ef) (.leaf 0x31d1820bdb))) (.fork (.fork (.fork (.leaf 0x213f09d)
      (.leaf 0x21be8f1)) (.leaf 0x34c9a28aa3)) (.fork (.leaf 0x4b8582abf7) (.leaf 0x31b9814976)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x109884a) (.leaf 0x39019f685f))
      (.leaf 0x517e4371ad)) (.fork (.fork (.leaf 0x28b4fd2721) (.leaf 0x11c4))
      (.leaf 0xeb9518a680d93))) (.fork (.fork (.fork (.leaf 0x1cd2e67) (.leaf 0x10ab))
      (.leaf 0x28192cc8d53d998008a1)) (.fork (.leaf 0x4b9d5f2adb) (.leaf 0x15648ff4371d30b34))))
      (.fork (.fork (.fork (.fork (.leaf 0x1674b38) (.leaf 0x5a26ac88b5)) (.leaf 0x4b9a10876f))
      (.fork (.leaf 0x2fb5352977) (.leaf 0x28c0f69))) (.fork (.fork (.fork (.leaf 0x90f4872435218)
      (.leaf 0xabf51724310f6)) (.leaf 0x15669004379d34b31)) (.fork (.leaf 0x2822d45)
      (.leaf 0xb2a42a9a8879a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xee276f)
      (.leaf 0x156490fbee9a2885f)) (.leaf 0x3ad6fb9)) (.fork (.fork (.leaf 0x2caf655)
      (.leaf 0x99f)) (.leaf 0x1688a044b99a729d6))) (.fork (.fork (.fork (.leaf 0x1a8ed45)
      (.leaf 0x4cf52ee882)) (.leaf 0x3519a2885f)) (.fork (.leaf 0x51754569bd) (.leaf 0xe59))))
      (.fork (.fork (.fork (.fork (.leaf 0x13c29dd) (.leaf 0x12db)) (.leaf 0x2759348721)) (.fork
      (.leaf 0x2c9e8af) (.leaf 0x1d70e1f))) (.fork (.fork (.fork (.leaf 0x23471a1)
      (.leaf 0x3ae2e99)) (.leaf 0x1532a0842a9cccafd)) (.fork (.leaf 0x75cd8eac57) (.leaf 0x767)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x45a22c91608ae) (.leaf 0xe40699a28510685e))
      (.leaf 0x5956823409)) (.fork (.fork (.leaf 0x5174fce779) (.leaf 0xb35))
      (.leaf 0x4cd2654e3d))) (.fork (.fork (.fork (.leaf 0x7de3ee9f70fb6) (.leaf 0xab2487df74d14))
      (.leaf 0xed4729)) (.fork (.leaf 0x75ad6a6b2f) (.leaf 0xfbd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x182cc14) (.leaf 0xa314cee3f91a169926ccef2721)) (.leaf 0x168486d3ee18a47c9)) (.fork
      (.leaf 0x1a8a9e1) (.leaf 0xeb85591f728ee))) (.fork (.fork (.fork (.leaf 0x9734b925c52e0)
      (.leaf 0x34c9a2a9e0)) (.leaf 0x23c114085f)) (.fork (.leaf 0x3ad6d93)
      (.leaf 0xeb95599f748f0))))))

/-- A part of `db8_92`. -/
def db8_92_9 : Bank ℕ :=
  .fork db8_92_7 db8_92_8

/-- A part of `db8_92`. -/
def db8_92_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0xabd51624290f2))
      (.leaf 0x5955ccee5f)) (.fork (.fork (.leaf 0x282740f) (.leaf 0x351d6049d6))
      (.leaf 0x3a69c80cf3))) (.fork (.fork (.fork (.leaf 0x19e4cf0) (.leaf 0x4ed26c9350976))
      (.leaf 0x3cc1dc0ecc715)) (.fork (.leaf 0x47153ae9af) (.leaf 0x39015b40a5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12f0976) (.leaf 0xe3d)) (.leaf 0x45821f90c0715)) (.fork
      (.leaf 0x43a51f6883) (.leaf 0x63730297b6976))) (.fork (.fork (.fork (.leaf 0x210b081)
      (.leaf 0x1526a9250263811be)) (.leaf 0x304180ca99)) (.fork (.leaf 0x468d7f2bef)
      (.leaf 0x74d31596688f0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xfd07e6)
      (.leaf 0x28208a0)) (.leaf 0x4cee4331a1)) (.fork (.fork (.leaf 0x26f4ef271f) (.leaf 0x1657))
      (.leaf 0xeb9518a680d91))) (.fork (.fork (.fork (.leaf 0x1cbee59) (.leaf 0x87d))
      (.leaf 0x282089b)) (.fork (.leaf 0x2156b03) (.leaf 0xf69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5812c015fcafc) (.leaf 0xb44d5911dc8b5)) (.leaf 0x4711a28767)) (.fork
      (.leaf 0x2f468ed) (.leaf 0x4d025b8f5f))) (.fork (.fork (.fork (.leaf 0x24031fd)
      (.leaf 0x595a3888b1)) (.leaf 0x15669004379d34b2f)) (.fork (.leaf 0x267ed95)
      (.leaf 0x13ac9a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6767)
      (.leaf 0x72033ed78c85f)) (.leaf 0x2acafbb)) (.fork (.fork (.leaf 0x2acf565) (.leaf 0x9a4))
      (.leaf 0x23f91ac8d13455354766))) (.fork (.fork (.fork (.leaf 0x6a33511a84d40)
      (.leaf 0x4cf1368770)) (.leaf 0x278135c843)) (.fork (.leaf 0x4cf545a9b5) (.leaf 0x12088fa))))
      (.fork (.fork (.fork (.fork (.leaf 0x13ae9d3) (.leaf 0x12d7)) (.leaf 0x4e826792ec721)) (.fork
      (.leaf 0x513d1f68a1) (.leaf 0x3659a64cfd))) (.fork (.fork (.fork (.leaf 0x21fb0f9)
      (.leaf 0x2d12e9b)) (.leaf 0x2a494028df4271cb0af9)) (.fork (.leaf 0x518d8eac07)
      (.leaf 0x76a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687f) (.leaf 0x39019f6882))
      (.leaf 0x51766772cd)) (.fork (.fork (.leaf 0x4cecfce76f) (.leaf 0x1409))
      (.leaf 0x3631b04cf3))) (.fork (.fork (.fork (.leaf 0x1ef8f7a) (.leaf 0x3ad6b34))
      (.leaf 0x17c89a048798e8909)) (.fork (.leaf 0x5a2566aaf9) (.leaf 0x25cd084)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1822c0b) (.leaf 0x99db02936a979)) (.leaf 0x2c9c79b)) (.fork
      (.leaf 0x31bd456977) (.leaf 0xeb85591f6e8ee))) (.fork (.fork (.fork (.leaf 0x25bb2d9)
      (.leaf 0x595acab1c4)) (.leaf 0x2afd45c90c43d9d64b53)) (.fork (.leaf 0x5f25b2ed47)
      (.leaf 0x1407))))))

/-- A part of `db8_92`. -/
def db8_92_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe54728) (.leaf 0x289d20a72034cd1f6883))
      (.leaf 0x5eadd36e69)) (.fork (.fork (.leaf 0x28c745f) (.leaf 0x9e0))
      (.leaf 0x7dc3da1ebccfd))) (.fork (.fork (.fork (.leaf 0x1a2ad11) (.leaf 0xa2ecb317ee882))
      (.leaf 0x9dc4da26a92f0841)) (.fork (.leaf 0x4b3d37e9b5) (.leaf 0x1cd0d465812780f380cd))))
      (.fork (.fork (.fork (.fork (.leaf 0x13689b2) (.leaf 0x12dc)) (.leaf 0x22d1104717)) (.fork
      (.leaf 0x26568fb) (.leaf 0x6c934b99f6860))) (.fork (.fork (.fork (.leaf 0x21b70d9)
      (.leaf 0x2d12b35)) (.leaf 0x4b6a104ad5)) (.fork (.leaf 0x4cf58e2bf9) (.leaf 0x18e8c10)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c285f) (.leaf 0x156490fbee9a28861))
      (.leaf 0x75ae43f1ff)) (.fork (.fork (.leaf 0x215679b) (.leaf 0x11bf))
      (.leaf 0xeb9518a680d97))) (.fork (.fork (.fork (.leaf 0x1d72eb5) (.leaf 0x5f22a689e0))
      (.leaf 0xb2b4b9a3888af)) (.fork (.leaf 0x280eaf9) (.leaf 0x8e2a7492f071f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x178cbc4) (.leaf 0x2f46882)) (.leaf 0xb2a42a9a88797)) (.fork
      (.leaf 0x2fdd366977) (.leaf 0x16a6a953ded3ac8b4))) (.fork (.fork (.fork (.leaf 0x243f21b)
      (.leaf 0x5a228109d6)) (.leaf 0x1570a27482a1d0b39)) (.fork (.leaf 0x2acad33)
      (.leaf 0x4cd2654e40)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ce1e68f30796)
      (.leaf 0x274133c976)) (.leaf 0x5ea61bf0ab)) (.fork (.fork (.leaf 0x2d13685) (.leaf 0x9d0))
      (.leaf 0x17a8a08350d3bc79a))) (.fork (.fork (.fork (.leaf 0x1c3ce1c) (.leaf 0x267a882))
      (.leaf 0x39a1c80869)) (.fork (.leaf 0x593d3c29d1) (.leaf 0xb52)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1534a98) (.leaf 0xad7)) (.leaf 0x15f072b)) (.fork (.leaf 0x2caa8b3)
      (.leaf 0x133c96c3d75368770))) (.fork (.fork (.fork (.leaf 0x8e2470a3811be) (.leaf 0x1160860))
      (.leaf 0x1532a0842a9cccaff)) (.fork (.leaf 0x4855b1ad15) (.leaf 0xf3a717))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47823b91d88ea) (.leaf 0x390110685e)) (.leaf 0x5956a6752b))
      (.fork (.fork (.leaf 0x2cae79b) (.leaf 0x10df)) (.leaf 0x16a4ab9))) (.fork (.fork (.fork
      (.leaf 0x1f76fb7) (.leaf 0x243ed14)) (.leaf 0x228110484b)) (.fork (.leaf 0x75cd6a6b35)
      (.leaf 0xeb3)))) (.fork (.fork (.fork (.fork (.leaf 0x18aec53) (.leaf 0x4ce936476e))
      (.leaf 0x168486d3ee18a47cb)) (.fork (.leaf 0x42ad3be9a5) (.leaf 0x3ad4fbb))) (.fork (.fork
      (.fork (.leaf 0xa04501a809402) (.leaf 0x5a26a569e0)) (.leaf 0xc526012fe178a978)) (.fork
      (.leaf 0x3ae2d97) (.leaf 0x1cd0e40))))))

/-- A part of `db8_92`. -/
def db8_92_12 : Bank ℕ :=
  .fork db8_92_10 db8_92_11

/-- A part of `db8_92`. -/
def db8_92_13 : Bank ℕ :=
  .fork db8_92_9 db8_92_12

/-- A part of `db8_92`. -/
def db8_92_14 : Bank ℕ :=
  .fork db8_92_6 db8_92_13

/-- The clauses of the refutation of the board 8_92. -/
def db8_92 : Bank ℕ :=
  db8_92_14

end RACatalog.S4N0.RA2997
