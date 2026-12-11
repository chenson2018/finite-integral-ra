/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_86 of $2997_{3013}$

The board of the chart 86 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_86.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_86. -/
def board8_86 : Board :=
  ⟨36,
    (words [0x842108410842101, 0x86110c61104430a1, 0x8282088611044308, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0xc6420c6306d6b5a, 0x1bdef7bdef7bc842, 0xb5ad0f7bdef18c63,
        0xef7908320c609ad6, 0xc631bdef7bdef211, 0xad6b5ad0318c637b, 0x7bdef78c6418c131,
        0xf18def7bdef21084, 0x631ad6b5ad0f7bde, 0xdef7bdef79083182, 0x8c637bdef790847b,
        0x4c6422d6b5ad031, 0xf7bdef18c6318c63, 0xf7bdef7bc8423de, 0x6098c8322d6b5ad,
        0xbdef18c637bc6319, 0x5ad031bdef211ef7, 0xf78c13190641ad6b, 0xef78c637bdef18de,
        0xd6b5ad0f790847bd, 0x8def78264190641a, 0x18def78c637bdef1, 0xf23def7bc2423def,
        0xffffe6307de31bde, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffe609bde31,
        0xffffffffffffffff, 0xe31bdef23def7bc4, 0xffffffffffe131bd, 0xbc2fffffffffffff,
        0xfcc6f1bde47bdef7, 0xfffffffffff983ff, 0xef7bc4ffffffffff, 0xdfffcc6f1bde47bd,
        0xffffffffffffff84, 0x7bdef7bc2fffffff, 0xfffffffde37bc8f, 0xffffffffffff98c6,
        0xc8f7bdef7bc6ffff, 0x8c137ffffffde37b, 0xfffffffffffffff9, 0x37bc8f7bdef7bc6f,
        0xff982637ffffffde, 0xc4ffffffffffffff, 0xfde37bc8f7bdef7b, 0xfffff84c637fffff,
        0xf7bc2fffffffffff, 0xfffcc6f791ef7bde, 0xffffcc60ffffffff, 0xbdef7bc6ffffffff,
        0xffffffcc6f791ef7, 0xfffffffcc137ffff, 0xef7bdef7bc4fffff, 0xfffffffffcc6f791,
        0xffffffffffc2637f, 0x23de31bdef7bc2ff, 0xfffffffffffffdef, 0x6ffffffffe6307ff,
        0xdef23de31bdef7bc, 0xbfffffffffffffff, 0x7bc4ffffffffe609, 0xfffdef23de31bdef,
        0x131bffffffffffff, 0xdef7bc2ffffffffe, 0xfffffcde47bc6f1b, 0x983fffffffffffff,
        0xf1bdef7bc4ffffff, 0xffffffffcde47bc6, 0xfff84dffffffffff, 0x8de37bdef7bc2fff,
        0xffffffffffffc8f7, 0xffcc60ffffffffff, 0x8f78de37bdef7bc6, 0xfffffffffffffffc,
        0xbc4ffcc137ffffff, 0xffc8f78de37bdef7, 0xffffffffffffffff, 0xef7bc2ffc2637fff,
        0xffffd1e378de37bd, 0xffffffffffffffff, 0x7bdef7bc4307ffff, 0xfffffffd1e378de3,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x1cc00000000000, 0x0, 0x0, 0x63400000000, 0x0, 0x0, 0x780800000, 0x0, 0x0,
        0x3803000, 0x0, 0xc00000000000000, 0x1c000, 0x0, 0x21400000000000, 0x60, 0x0,
        0x3800002800000000, 0x0, 0x0, 0xc00000a800000])⟩

/-- A part of `db8_86`. -/
def db8_86_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x3d78f543d28d10))
      (.leaf 0x20433d8cef5)) (.fork (.fork (.leaf 0x1ec926dc947) (.leaf 0x1381))
      (.leaf 0x2a117b45eb3))) (.fork (.fork (.fork (.leaf 0x6ab5aa9)
      (.leaf 0x190f4e550b131f4b0c26c88b8)) (.leaf 0x1d4b643d8b1)) (.fork (.leaf 0x630cbf1)
      (.leaf 0x2b88a8810cf32609c8)))) (.fork (.fork (.fork (.fork (.leaf 0x3bccef1)
      (.leaf 0xe0b2924a35)) (.leaf 0x1cf746dd1ad)) (.fork (.leaf 0x69e4b03)
      (.leaf 0x68c18c84ca11c03bc0ab9))) (.fork (.fork (.fork (.leaf 0x7b040d5)
      (.leaf 0xa81dd5b7529d446fd1b85643d8b362c0bf1)) (.leaf 0x2b796a65a85)) (.fork
      (.leaf 0x10b13784d19) (.leaf 0x62e98b06298bf1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fccbf1) (.leaf 0xadbab6cadaab68)) (.leaf 0x1c054315039)) (.fork (.leaf 0x3b54a9f)
      (.leaf 0x2ce5a85e9ff))) (.fork (.fork (.fork (.leaf 0x2cfeb3f2cfab3e2cf6)
      (.leaf 0x6e150b140e4c7d)) (.leaf 0x1cf56895a1b)) (.fork (.leaf 0x759cc89)
      (.leaf 0xadfab74ada92153760b08)))) (.fork (.fork (.fork (.fork (.leaf 0x490d241)
      (.leaf 0x1b8f6e1503b)) (.leaf 0x29ff4e0d36d)) (.fork (.leaf 0x2a152c94afd)
      (.leaf 0x80f9ed675b9c064318c93))) (.fork (.fork (.fork (.leaf 0xdcf265c8cf)
      (.leaf 0x2cdda836a0780c1ec87589bfa6a51a90649938643250393594c8726dc0cb))
      (.leaf 0x1ebf7565cf7)) (.fork (.leaf 0x2a0d37b4dcf) (.leaf 0x3298c9c)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x270c9bd) (.leaf 0x10b13784b11)) (.leaf 0x4e6d0c9))
      (.fork (.fork (.leaf 0x2e67275c9b9) (.leaf 0xdcd)) (.leaf 0x2a1580ee01b))) (.fork (.fork
      (.fork (.leaf 0x2024808a020807a01c) (.leaf
      (words [0x8931f4b1b2c0caae, 0xda956a25a7742e8c, 0x561d567405bfa6e3, 0x1a80debe7589d607,
      0xb376a1]))) (.leaf 0x203b64dd8c7)) (.fork (.leaf 0x1a8d31f4bfb) (.leaf 0x4e693904e19167))))
      (.fork (.fork (.fork (.fork (.leaf 0x42dd0b5) (.leaf 0x1214484920e)) (.leaf 0xa86d209))
      (.fork (.leaf 0x1d612c6caa9) (.leaf 0x1aa865012383da0b31))) (.fork (.fork (.fork
      (.leaf 0xb954145) (.leaf 0x1ec87591cff6fe1b8c42ed04540e4c87)) (.leaf 0x1ed37015b8f)) (.fork
      (.leaf 0x1a2335fcd65) (.leaf 0x2a14a82920b3730afc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x356cd57) (.leaf 0xb936b89adf6b78addab70a7fd93064a9928647191a3558d542fc09b9))
      (.leaf 0x202b42cd059)) (.fork (.leaf 0x4824b03) (.leaf 0x2e61ae46b73))) (.fork (.fork (.fork
      (.leaf 0x1a87) (.leaf 0x2cddadcda946a41a8a64a99284e08f583d58deb321cb112c34a35))
      (.leaf 0x1ecb6a4da25)) (.fork (.leaf 0x2a153234c65) (.leaf 0x2a2aa88136d3738afe)))) (.fork
      (.fork (.fork (.fork (.leaf 0x191c64699186459914) (.leaf 0x2b69a80d38042c4b1128ac145))
      (.leaf 0x1a9564b58a1)) (.fork (.leaf 0xf67325cba7) (.leaf 0x201e8051326416494e))) (.fork
      (.fork (.fork (.leaf 0x116523d48eb) (.leaf 0xade5ed1752cf593bd0ed6)) (.leaf 0x2b7975a5d55))
      (.fork (.leaf 0x12f53af4e95) (.leaf 0x1a946a28d60))))))

/-- A part of `db8_86`. -/
def db8_86_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2658994)
      (.leaf 0x2cdbada6a034e010b12c44a2b)) (.leaf 0x2b833d8cf45)) (.fork (.fork
      (.leaf 0x29f92684997) (.leaf 0x10bf)) (.leaf 0x2ce57b4debf))) (.fork (.fork (.fork
      (.leaf 0x1d5e7571d5a7561d56) (.leaf 0x1a1848250b1410d03931f4bfb)) (.leaf 0x1eb9645d8bb))
      (.fork (.leaf 0x193b3244bf1) (.leaf 0x3248c8831f8bbd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3db4f69) (.leaf 0x2a2ea891209)) (.leaf 0x80ed1bf)) (.fork (.leaf 0x1bf32c4ca9b)
      (.leaf 0x1a9264a938a3d48b1b))) (.fork (.fork (.fork (.leaf 0x2045) (.leaf 0x35c0cd))
      (.leaf 0x1d576fbdb85)) (.fork (.leaf 0x18a735acd5b) (.leaf 0x2b684e010b731e09a8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3248c903238c8c) (.leaf 0xb936ce72c4ca37))
      (.leaf 0x1d614305045)) (.fork (.leaf 0x104d2ab4a49) (.leaf 0x2cdbadc6b6b))) (.fork (.fork
      (.fork (.leaf 0x62f40d5) (.leaf 0x6e1503b)) (.leaf 0x1d616a55a1b)) (.fork (.leaf 0x80b4c7d)
      (.leaf 0x4901236459cff2)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d383)
      (.leaf 0x2e5cb95aa21a85aa024e6920b3738c7d2bf89ad)) (.leaf 0x2cdd4e35383)) (.fork
      (.leaf 0x2e4d2c94b1b) (.leaf 0x191c64490252fc8922))) (.fork (.fork (.fork (.leaf 0x3d3c9ad)
      (.leaf 0x2ce7adeea0780e20307b01eb275a1bf76a2da2262c138646b8eea31fcbfb))
      (.leaf 0x20357595d01)) (.fork (.leaf 0x2e593804ded) (.leaf 0x2a154e5cc923240bc723d48c5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c08b002bf8afc) (.leaf 0x6859a146849a10))
      (.leaf 0x1a8942c502f)) (.fork (.fork (.leaf 0xca32ceca2d) (.leaf 0x9bc))
      (.leaf 0x2ce780ee02f))) (.fork (.fork (.fork (.leaf 0xa8aea29) (.leaf 0x10b1410cc7d))
      (.leaf 0x2b7d64d5917)) (.fork (.leaf 0x6fbcc7f) (.leaf 0x75a9d6075591af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x46e91b846d91b4) (.leaf 0x1301459ce97)) (.leaf 0xbf1d247)) (.fork
      (.leaf 0x20172bfcab9) (.leaf 0x20147ab1d446f70c65))) (.fork (.fork (.fork
      (.leaf 0xb3b274c8bb) (.leaf 0xb936b83adce0307b59ec87ae1d627581cf76a55a7f6860c93321cbfb))
      (.leaf 0x2b696fbdbeb)) (.fork (.leaf 0x1d6137b4d77) (.leaf 0xae213773760b08))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37b0dea) (.leaf 0x4e690c832449c1)) (.leaf 0xadc50bb))
      (.fork (.leaf 0x646cb0d) (.leaf 0xd643568a37))) (.fork (.fork (.fork (.leaf 0x74040cd)
      (.leaf 0x121340d4d65)) (.leaf 0x2a036a2da77)) (.fork (.leaf 0x2fc53274c93)
      (.leaf 0xbf2afc04e6d0c637d8b26)))) (.fork (.fork (.fork (.fork (.leaf 0x1a3468c9a3068b9a2c)
      (.leaf 0x2ce764d939642c4de1)) (.leaf 0x1be9645d8a7)) (.fork (.leaf 0x136d3194bc5)
      (.leaf 0xadd2a0c4e310bd32109b4))) (.fork (.fork (.fork (.leaf 0x1a9b270492d)
      (.leaf 0x2af0ab22aa0a9e)) (.leaf 0x2e4d75b5d63)) (.fork (.leaf 0x1d5f3d3cee1)
      (.leaf 0x2a0b4e450b7))))))

/-- A part of `db8_86`. -/
def db8_86_2 : Bank ℕ :=
  .fork db8_86_0 db8_86_1

/-- A part of `db8_86`. -/
def db8_86_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b08ea) (.leaf 0x6a5192c4e30f54))
      (.leaf 0x2a093d54f3b)) (.fork (.fork (.leaf 0x203126dc951) (.leaf 0x139b))
      (.leaf 0x2b7d7b4debd))) (.fork (.fork (.fork (.leaf 0x1c0a7021c067011c02)
      (.leaf 0xb395d6e6fbda2863010c63d24ef43b80de33628d76324cba72e7c143)) (.leaf 0x1d6f64d58b1))
      (.fork (.leaf 0x192531f4bf3) (.leaf 0x27089b826b88eb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d54f53) (.leaf 0x2e7cafd28d4a2b)) (.leaf 0x1eb3482d1bb)) (.fork
      (.leaf 0x1b852a94a9b) (.leaf 0x69f99164dd920e3cf8b09))) (.fork (.fork (.fork
      (.leaf 0x7b740d7) (.leaf 0xb93da906a2d38142f504340e4c872c34afd)) (.leaf 0x2fbf6a9da9d))
      (.fork (.leaf 0x46e4d81) (.leaf 0x7af9d566fb8c7d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31fcc7b) (.leaf 0x2ce5adeeb68)) (.leaf 0x1d5742d5043)) (.fork (.leaf 0x3bccabb)
      (.leaf 0x2e4da856a0b))) (.fork (.fork (.fork (.leaf 0x2fcebf32fcabf22fc6)
      (.leaf 0x6fbd0b140e4c7d)) (.leaf 0x1d4569d5a1b)) (.fork (.leaf 0x7b14c7f)
      (.leaf 0x9d627308f7)))) (.fork (.fork (.fork (.fork (.leaf 0x4ca5327)
      (.leaf 0x69e9a786525940627d36f4bd516740c502e3cd4d5e)) (.leaf 0x2b714e35377)) (.fork
      (.leaf 0x2b752c74b09) (.leaf 0xddc3748d1b))) (.fork (.fork (.fork (.leaf 0x3b5c935)
      (.leaf 0xb936b73adbab6c80c5d586a2d8ba43010be4164c7f2c30b0a2a98a9c)) (.leaf 0x2017751dd01))
      (.fork (.leaf 0x2b7537b4dd9) (.leaf 0x2e4d37acb1b)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x28b0a2a) (.leaf 0xada53864e090b1)) (.leaf 0x1a1b410d02f)) (.fork (.fork
      (.leaf 0xc672bfca2d) (.leaf 0xb07)) (.leaf 0x2b7b8106025))) (.fork (.fork (.fork
      (.leaf 0xa81ea03) (.leaf 0x1ebe799dd5831f40cd)) (.leaf 0x2a1164a590f)) (.fork
      (.leaf 0x1a993224bfd) (.leaf 0x1a9c6a49a884664d5e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x432d0c9) (.leaf 0x1a8269f1a784824d652fe892a)) (.leaf 0xae05213)) (.fork
      (.leaf 0x1ebf2c44ab1) (.leaf 0xd8a3600d7635b0b9f))) (.fork (.fork (.fork (.leaf 0xafd26548b9)
      (.leaf 0x8091ebc7551bec)) (.leaf 0x203b701db97)) (.fork (.leaf 0x1a893784d5f)
      (.leaf 0x65212f54090d54))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3630d8a3620d86)
      (.leaf 0xa8a93974320c91275c9c1)) (.leaf 0xa7fd0b3)) (.fork (.leaf 0x62c4aa3)
      (.leaf 0xbfc2fc8a2b))) (.fork (.fork (.fork (.leaf 0x1be5)
      (.leaf 0x758dbfd64c192e64a992862b98ac4318ef23ba0d54324cb272a880cb)) (.leaf 0x20296a2da2d))
      (.fork (.leaf 0x2b7b323cc6f) (.leaf 0x2b92ae213793760b08)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64dd935) (.leaf 0x2b69a80d38042c4b1122e0145)) (.leaf 0x1b8d62fd8a7)) (.fork
      (.leaf 0x42dcc7d) (.leaf 0xadaaa024e090b331e89aa))) (.fork (.fork (.fork
      (.leaf 0x139526f48f5) (.leaf
      (words [0x543244b0d2a709c1, 0xd8ac4e411a43b80d, 0x5a9d546a61a1462f, 0x980da03480c20297,
      0xce7b36eb89adf6b7, 0x2]))) (.leaf 0x2cdd7585d5f)) (.fork (.leaf 0x1bef3d24ed7)
      (.leaf 0xb396b7dadacb252c30b0a))))))

/-- A part of `db8_86`. -/
def db8_86_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2)
      (.leaf 0x2b69a822a034e010c842c4c6f2c248b9)) (.leaf 0x11a140e4ff3)) (.fork (.fork
      (.leaf 0x2b7126e49a1) (.leaf 0xb0b)) (.leaf 0x29f98076015))) (.fork (.fork (.fork
      (.leaf 0x7af5eb9) (.leaf 0x7afdb8542c5043)) (.leaf 0x1ed364dd8bd)) (.fork (.leaf 0x687cbfd)
      (.leaf 0x43290c042d8ff3)))) (.fork (.fork (.fork (.fork (.leaf 0x40d5031)
      (.leaf 0x484c99f23348c3)) (.leaf 0xa81520b)) (.fork (.leaf 0x1d012ae4aa5)
      (.leaf 0x1aa264e939a3d88b25))) (.fork (.fork (.fork (.leaf 0xadd4145)
      (.leaf 0x2fcc6a2d38148e90c042d50392c9c9ab)) (.leaf 0x1e676e5db8d)) (.fork
      (.leaf 0x1913374cd5b) (.leaf 0xa8a90db32889d2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3274c99) (.leaf 0xb392cbca35)) (.leaf 0x1ebf42cd04d)) (.fork (.leaf 0x10d12cc4a4b)
      (.leaf 0x2cf9ae46b69))) (.fork (.fork (.fork (.leaf 0x1a0f) (.leaf 0xb93d0bb))
      (.leaf 0x1eb369dda23)) (.fork (.leaf 0x8104c91) (.leaf 0x1ab06a9930140b8d5e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e6d397)
      (.leaf 0x2ce5adeea15a846a036a39a8c6a21a7864c13944e00df5374cd652c9cb1b)) (.leaf 0xb96d391))
      (.fork (.leaf 0xdd931c4b9f) (.leaf 0x1d507519314410c93c))) (.fork (.fork (.fork
      (.leaf 0x42d49af) (.leaf 0x1d596a51a2262c12132fecaba)) (.leaf 0x2a0d7585d45)) (.fork
      (.leaf 0x10b13d24e81) (.leaf 0x2e4db36cdeb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c98b24) (.leaf 0x7029c087019c04)) (.leaf 0x1b97415d039)) (.fork
      (.leaf 0xdeb2c6ca35) (.leaf 0x2b7ba8569f9))) (.fork (.fork (.fork (.leaf 0xade6b73)
      (.leaf 0x48250b140e4c7d)) (.leaf 0x1b856875a13)) (.fork (.leaf 0x7024c93)
      (.leaf 0x810a03880b91c13630abc)))) (.fork (.fork (.fork (.fork (.leaf 0x484d211)
      (.leaf 0x8cd230c8b9)) (.leaf 0x1d614e45315)) (.fork (.leaf 0x20312c6cabd)
      (.leaf 0x80a1ec07561bf042c0c79))) (.fork (.fork (.fork (.leaf 0xc6f267c8c3)
      (.leaf 0xae0ded57af1d7075b9d6a73d5bec69fda276888bfb)) (.leaf 0x2ce5701dbef)) (.fork
      (.leaf 0x20233774d8b) (.leaf 0x124048d8ff2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b20ec6) (.leaf 0xdcd2bf4995)) (.leaf 0x2cdb42ed0b1)) (.fork (.leaf 0x6864aa5)
      (.leaf 0x68718b44c511ac3b70aa5))) (.fork (.fork (.fork (.leaf 0x1d6505140cd)
      (.leaf 0x2fccbf0ab7dadb2a17a8129fe6a5121342d104340e4c9126b09a8)) (.leaf 0x2a096a4da7b))
      (.fork (.leaf 0xf5337acd0f) (.leaf 0x6a213803d20b11)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a3da8b) (.leaf 0x643d0b131f4145)) (.leaf 0x1cf762f58b1)) (.fork
      (.leaf 0x1397323cbc7) (.leaf 0xae0aa1a4e690c532489c2))) (.fork (.fork (.fork
      (.leaf 0x1d6126dc93b) (.leaf 0x2a174e290c042d4c8726c8143)) (.leaf 0x203d7b55e67)) (.fork
      (.leaf 0x1ec73d3ceeb) (.leaf 0xa8a1213))))))

/-- A part of `db8_86`. -/
def db8_86_5 : Bank ℕ :=
  .fork db8_86_3 db8_86_4

/-- A part of `db8_86`. -/
def db8_86_6 : Bank ℕ :=
  .fork db8_86_2 db8_86_5

/-- A part of `db8_86`. -/
def db8_86_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x10c142d0c7c))
      (.leaf 0x2a073d3cf3b)) (.fork (.fork (.leaf 0x1ed32704947) (.leaf 0x9c1))
      (.leaf 0x2b6b7afdebd))) (.fork (.fork (.fork (.leaf 0x1bec6fa9be86f99be4)
      (.leaf 0xa80d90f42c505931f40cb)) (.leaf 0x1d6364b58b1)) (.fork (.leaf 0x6334bf1)
      (.leaf 0x2b92a8a90db32889d2)))) (.fork (.fork (.fork (.fork (.leaf 0x3d14f3f)
      (.leaf 0x3758dcc2e708cc)) (.leaf 0x75851ad)) (.fork (.leaf 0x6a44b1d)
      (.leaf 0x69d990e4db92063cd8afd))) (.fork (.fork (.fork (.leaf 0x1ec9050c0d7)
      (.leaf 0x4e050c040e4c86)) (.leaf 0x2cdd6a55a8b)) (.fork (.leaf 0x10cf37fcd19)
      (.leaf 0x7ae1d506fa0c6f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f8c7c31e8c78)
      (.leaf 0xbf12fc2bf02fbe)) (.leaf 0x1d014165045)) (.fork (.leaf 0x3b84aa7)
      (.leaf 0x2cf1a886a03))) (.fork (.fork (.fork (.leaf 0x2e66b992e62b982e5e)
      (.leaf 0x1ebe42c503931f4b11)) (.leaf 0x1cff68bda1b)) (.fork (.leaf 0x75c4c93)
      (.leaf 0xbef2e54b3b123b)))) (.fork (.fork (.fork (.fork (.leaf 0x4c3930c4c29308)
      (.leaf 0x42c4b00292c8c522ec143)) (.leaf 0x2a094e2d36f)) (.fork (.leaf 0x2b6b2c4cb09)
      (.leaf 0xb0c2c08a4b))) (.fork (.fork (.fork (.leaf 0xded26d48cf)
      (.leaf 0x2a0d4e190c942dd0393594c87050c0cb)) (.leaf 0x1ecd7595cf7)) (.fork
      (.leaf 0x2b693784dd7) (.leaf 0xb93cb1d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27349c7) (.leaf 0xdeb3220c862e74a35)) (.leaf 0x1931430502b)) (.fork (.fork
      (.leaf 0x2fcf275c9c3) (.leaf 0x136d)) (.leaf 0x2b7380ce01f))) (.fork (.fork (.fork
      (.leaf 0x2042810203e80f203a) (.leaf 0x1057410d039)) (.leaf 0x29ff648d911)) (.fork
      (.leaf 0x1a97321cbfb) (.leaf 0x193664b1922463cd56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43050bf) (.leaf 0x139743210b742d0c86)) (.leaf 0xade5213)) (.fork
      (.leaf 0x1e672adcaad) (.leaf 0xaba2ac0aa62a70a2b))) (.fork (.fork (.fork (.leaf 0xa2d23148bb)
      (.leaf 0x6a2d38c4e050c042d50392c9c0cb)) (.leaf 0x20316ff5b97)) (.fork (.leaf 0x1a2d362cd65)
      (.leaf 0x2fbeb95923737f8b2e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35b8d6c35a8d68)
      (.leaf 0xb99eb8632249b9)) (.leaf 0x203b4315059)) (.fork (.leaf 0x4c3ca9d)
      (.leaf 0x2e4db396cdb))) (.fork (.fork (.fork (.leaf 0x1ab3)
      (.leaf 0x2e4d80c1ed67b21bfa6fe193564b50c6324cbf1)) (.leaf 0x201b69dda2d)) (.fork
      (.leaf 0x2b71320cc71) (.leaf 0x2a2ea89136f3748b02)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64b592b) (.leaf 0xadad0b13764b09)) (.leaf 0x1b8362d58a7)) (.fork (.leaf 0x40ccbfd)
      (.leaf 0xada2a004e010b131e09a8))) (.fork (.fork (.fork (.leaf 0x137926848f7) (.leaf
      (words [0xe03558c912a709c1, 0x58ac4e411a4413ce, 0x551a98685191c62f, 0x80a601a799dd6a7,
      0xb6ba7fe03680d203, 0x2ce7b36eb7dade6]))) (.leaf 0x2b8975d5d55)) (.fork (.leaf 0x18a13b24ebf)
      (.leaf 0xa85939643210b732189b6))))))

/-- A part of `db8_86`. -/
def db8_86_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9a9)
      (.leaf 0xa82538a4e010c837aca37)) (.leaf 0x2ce73d7cf4b)) (.fork (.fork (.leaf 0x2a1526f4995)
      (.leaf 0x1212)) (.leaf 0x2ce77b4dec1))) (.fork (.fork (.fork (.leaf 0x1d7275c1d6e75b1d6a)
      (.leaf 0xb935ebe48250b1410d03931f40cb)) (.leaf 0x1ecb64b58bb)) (.fork (.leaf 0x6854bfd)
      (.leaf 0xf5c3d48f483a34d0e)))) (.fork (.fork (.fork (.fork (.leaf 0x40ad025)
      (.leaf 0x121340acd5b)) (.leaf 0xa7fd207)) (.fork (.leaf 0x1bfb2c6ca99)
      (.leaf 0x1a9464b138c3d50b1d))) (.fork (.fork (.fork (.leaf 0x2a13) (.leaf
      (words [0x35270c9b7267c0cd, 0xcc873194bf12c9ca, 0x3190c040e4d5b324, 0x54e693914e0923a4,
      0xa0da7fdcf56a2d93, 0x2b83adcea28a872]))) (.leaf 0x1d616fe5b85)) (.fork (.leaf 0x18b135dcd5b)
      (.leaf 0x2a164e590cb32389be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc8f)
      (.leaf 0x2b73ada6a0d4e090b731e89aa)) (.leaf 0x1d6b4325045)) (.fork (.leaf 0x10bb2c6ca49)
      (.leaf 0x2ce5adeeb6b))) (.fork (.fork (.fork (.leaf 0x1921) (.leaf 0x1bef))
      (.leaf 0x1e6968b5a23)) (.fork (.leaf 0x80dcc87) (.leaf 0x194864f92f74090d54)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e4538d) (.leaf 0xa7e4c672c08b00230c8b9)) (.leaf 0xb3cd387)) (.fork
      (.leaf 0xd112ea4b9f) (.leaf 0x1a8469e902f2ff092c))) (.fork (.fork (.fork (.leaf 0x3d849c3)
      (.leaf
      (words [0xae321cc7f2fec9b7, 0x9b8f68898b04e191, 0xb29ec07581cff6fe, 0xba856a0da81e0307,
      0x2ce7b376b7]))) (.leaf 0x29ff757dd47)) (.fork (.leaf 0x10313b24e83)
      (.leaf 0x328cbc72e70a2a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c34b07)
      (.leaf 0x6a39a8c6a29a88)) (.leaf 0x1b83410d039)) (.fork (.fork (.leaf 0xdd72c1ca35)
      (.leaf 0x996)) (.leaf 0x2b6ba7fe9f7))) (.fork (.fork (.fork (.leaf 0xadbeb69)
      (.leaf 0x6a2520942c4c7d)) (.leaf 0x2cf56515927)) (.fork (.leaf 0x6ffcc87)
      (.leaf 0x7b69ed07b191b73608ab2)))) (.fork (.fork (.fork (.fork (.leaf 0x4825207)
      (.leaf 0x136d3194995)) (.leaf 0x1a774dbd301)) (.fork (.leaf 0x202b2c4cab9)
      (.leaf 0x20207ae1d506fa0c6f))) (.fork (.fork (.fork (.leaf 0xbc523d48c3)
      (.leaf 0x2cddae0e9ff6a89a946a2939a4e313823d50b13)) (.leaf 0x2b797005bed)) (.fork
      (.leaf 0x1ec937b4d7d) (.leaf 0x10c842f90b4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a08e80) (.leaf 0x6a71a9a3244bfb)) (.leaf 0xaded0c5)) (.fork (.leaf 0x64a4b1d)
      (.leaf 0x68518ac4c311a43b50a99))) (.fork (.fork (.fork (.leaf 0x755c0cd)
      (.leaf 0x2ce7a85ea0775bdd5c7559cff643cc912fc40cb)) (.leaf 0x2a096a65a75)) (.fork
      (.leaf 0xe83346cd11) (.leaf 0x18c84ca11c03bc0abd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a15a7f) (.leaf 0x484cb0728d48b9)) (.leaf 0x1bfd64ad8a7)) (.fork
      (.leaf 0x138331ecbc7) (.leaf 0xadcaa0a4e290c132089b2))) (.fork (.fork (.fork
      (.leaf 0x1bf926dc933) (.leaf 0x4e410c8321c9c0)) (.leaf 0x202b7b0de69)) (.fork
      (.leaf 0x1ebf3d24ee7) (.leaf 0x6aa194048e0f68))))))

/-- A part of `db8_86`. -/
def db8_86_9 : Bank ℕ :=
  .fork db8_86_7 db8_86_8

/-- A part of `db8_86`. -/
def db8_86_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493b)
      (.leaf 0xada5a8942c4bf12c449ad)) (.leaf 0x2b793d64f45)) (.fork (.fork (.leaf 0x203b2704951)
      (.leaf 0x1390)) (.leaf 0x2cdd7b45ebf))) (.fork (.fork (.fork (.leaf 0x752dd45)
      (.leaf 0x1d5b42cd04340e4c7d)) (.leaf 0x1e6963258bf)) (.fork (.leaf 0x192f3224bf1)
      (.leaf 0x27089b826b88ed)))) (.fork (.fork (.fork (.fork (.leaf 0x3d88f603d78f5c)
      (.leaf 0x12133760dd6)) (.leaf 0x201b482d1c5)) (.fork (.leaf 0x1b992ae4a9b)
      (.leaf 0x1a8e64993863d38b11))) (.fork (.fork (.fork (.leaf 0x2027) (.leaf
      (words [0x8731c4bf12c9cb1b, 0x98b243190b5356cc, 0x3fdcf76fe193562e, 0x3adce0347b59d607,
      0xb936b8]))) (.leaf 0x1d016e65b85)) (.fork (.leaf 0x484cddb) (.leaf 0x80593284164950)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c83) (.leaf 0x10cb42d0c7c))
      (.leaf 0x1d6142f5043)) (.fork (.leaf 0x3d0cb0d) (.leaf 0x2fc1a886a17))) (.fork (.fork (.fork
      (.leaf 0x18a9) (.leaf 0x80adbf342cd039)) (.leaf 0x1d596a25a1b)) (.fork (.leaf 0x7b3cc89)
      (.leaf 0xf763db0e95)))) (.fork (.fork (.fork (.fork (.leaf 0x4de1376)
      (.leaf 0xa82aa034e5936f484d0c142c4dd83208c7d2c209b2)) (.leaf 0x2b7b4e6d377)) (.fork
      (.leaf 0x2cdb2c6cb11) (.leaf 0x12144828ff3))) (.fork (.fork (.fork (.leaf 0x3bac949)
      (.leaf 0xa83603480c1e677581d446fe1b85686190f62e98b2321cbf12c74b032a88a98))
      (.leaf 0x20317585cff)) (.fork (.leaf 0x2ce537d4de1) (.leaf 0x13964e31382)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2aa0aa62a90aa2) (.leaf 0x647191a6461916))
      (.leaf 0x1a2d416502f)) (.fork (.fork (.leaf 0xc832c6ca2b) (.leaf 0x323c9bf))
      (.leaf 0x2cdd80c6029))) (.fork (.fork (.fork (.leaf 0xa85ea15) (.leaf 0x2e4d484d0b131f4143))
      (.leaf 0x2a256515913)) (.fork (.leaf 0x1aa33244bfb) (.leaf 0x7029c006fd91a335b8a9e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x463918c) (.leaf 0xa7e536f267c997)) (.leaf 0xb97d247)) (.fork
      (.leaf 0x1ec92c6caaf) (.leaf 0xef43ba8ee03b58ba9))) (.fork (.fork (.fork (.leaf 0xb1b26cc8b9)
      (.leaf 0x1a8b4e050c84301039)) (.leaf 0x2a076fddbe3)) (.fork (.leaf 0x1cf735fcd75)
      (.leaf 0x703130d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3770dda3760dd6)
      (.leaf 0xa8593974320c91275c9c1)) (.leaf 0xa8250bd)) (.fork (.leaf 0x62ecaaf)
      (.leaf 0x3580d563440a35))) (.fork (.fork (.fork (.leaf 0x1c03)
      (.leaf 0x2ce77b4da9d6a2cc7f2fec0cb)) (.leaf 0x20336a4da2f)) (.fork (.leaf 0x2e5d326cc87)
      (.leaf 0xbf22fbe4e5d0c437d0b24)))) (.fork (.fork (.fork (.fork (.leaf 0x652d949)
      (.leaf 0xb376a024e050b131f48c322e0145)) (.leaf 0x1b99631d8a7)) (.fork (.leaf 0x4324c91)
      (.leaf 0xadcaa0a4e290bb32089b2))) (.fork (.fork (.fork (.leaf 0x193b270c923) (.leaf
      (words [0x5b3244bf12c349c1, 0x18b04e411a43774d, 0xb49ec87541b8f6a6, 0x680d203080a5ee67,
      0xb89adf6b79adae03, 0x2ce7b36e]))) (.leaf 0x2ce775bdd5b)) (.fork (.leaf 0x1d4b3cecee1)
      (.leaf 0x2ce5adf6b6c484cb25))))))

/-- A part of `db8_86`. -/
def db8_86_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b5)
      (.leaf 0x2a15a835a8a6a21a7a69e0d65)) (.leaf 0x4e3d0bf)) (.fork (.fork (.leaf 0x2cf527349af)
      (.leaf 0xb02)) (.leaf 0x2a0d80c6015))) (.fork (.fork (.fork (.leaf 0x1eda7b61ed67b51ed2)
      (.leaf 0xb93dd0142c504340e4de131f40cb)) (.leaf 0x201f645d8c7)) (.fork (.leaf 0x68a4bfd)
      (.leaf 0x4e5938c4e09165)))) (.fork (.fork (.fork (.fork (.leaf 0x4161056)
      (.leaf 0x4824dcd28d48cd)) (.leaf 0xa845209)) (.fork (.leaf 0x1d592c44aa3)
      (.leaf 0x1aa664f92363d98b2f))) (.fork (.fork (.fork (.leaf 0x2cef)
      (.leaf 0x2e4fa8a2a156a41a8b4e050c040e4b272c340cd)) (.leaf 0x1ec96ff5b8d)) (.fork
      (.leaf 0x1a1935ccd65) (.leaf 0x6a51a8a4664d60))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3444d0f) (.leaf 0x1a8469e90342ff092c)) (.leaf 0x1ec942ed04f)) (.fork
      (.leaf 0x46e4ab1) (.leaf 0x2e4fadeeb73))) (.fork (.fork (.fork (.leaf 0x689c0d7)
      (.leaf 0x2a0a6a2d381410d0392c34afd050c0d7)) (.leaf 0x1ec16a25a25)) (.fork
      (.leaf 0x29f731bcc65) (.leaf 0x1ee67b71321)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18c263018be62f18ba) (.leaf
      (words [0x3832108cd23148b9, 0xd0c142f90b140d0f, 0x4a990f4e09380484, 0xc69e194365019306,
      0xa15a846a036a39a8, 0xb376b7bada6]))) (.leaf 0xbf1d397)) (.fork (.leaf 0xdf53234b9d)
      (.leaf 0x1eb67ab131c4134944))) (.fork (.fork (.fork (.leaf 0x43049b7) (.leaf 0x1eb343040cb))
      (.leaf 0x2a1775add4b)) (.fork (.leaf 0x10cf3d9ce81) (.leaf 0xb3d6a2a31fc9af)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e78b9c) (.leaf 0x810a04080f203a))
      (.leaf 0x1bf342cd03b)) (.fork (.leaf 0xdff2cbca35) (.leaf 0x2cdda8269ff))) (.fork (.fork
      (.fork (.leaf 0xae26b87) (.leaf 0x2cdbade2b76ada6a08a80d38042c4d602c30b0a))
      (.leaf 0x1bef6a25a13)) (.fork (.leaf 0x7574c7f) (.leaf 0xa85aa0ca80920b3738afe)))) (.fork
      (.fork (.fork (.fork (.leaf 0x48e5237) (.leaf 0x2b7a4e6d377484c9af)) (.leaf 0x1ed34e6d31d))
      (.fork (.leaf 0x2a032c4caff) (.leaf 0x20307b21d606fe0c87))) (.fork (.fork (.fork
      (.leaf 0xc8526d48c5) (.leaf 0x4e050c84301039)) (.leaf 0x2e4d702dbf9)) (.fork
      (.leaf 0x29ff378cdcd) (.leaf 0x2b72a82938a43010be32089b2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3b84edf) (.leaf 0xadeaa174e593944e30c922c749c1)) (.leaf 0x1b8546b51a3))
      (.fork (.leaf 0x688cab3) (.leaf 0x68a18c04c811b83ba0aad))) (.fork (.fork (.fork
      (.leaf 0x79a40d7) (.leaf 0x20428101d7275c1c0a70210c54115039)) (.leaf 0x2a296ac5a75)) (.fork
      (.leaf 0x10313584d1b) (.leaf 0x6a992363d98b2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a65a95) (.leaf 0x2fbeb95923a37f8b2e)) (.leaf 0x1cff63258b1)) (.fork
      (.leaf 0x62b4bf3) (.leaf 0x2b7aa8490c9))) (.fork (.fork (.fork (.leaf 0x1d6b270493d)
      (.leaf 0x4e010c8)) (.leaf 0x2a037afdeb3)) (.fork (.leaf 0x20253d14ef5)
      (.leaf 0xae22a2032609c8))))))

/-- A part of `db8_86`. -/
def db8_86_12 : Bank ℕ :=
  .fork db8_86_10 db8_86_11

/-- A part of `db8_86`. -/
def db8_86_13 : Bank ℕ :=
  .fork db8_86_9 db8_86_12

/-- A part of `db8_86`. -/
def db8_86_14 : Bank ℕ :=
  .fork db8_86_6 db8_86_13

/-- A part of `db8_86`. -/
def db8_86_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x2fe8bf0))
      (.leaf 0x29ff3d24f3b)) (.fork (.fork (.leaf 0x1ed126e494b) (.leaf 0x1387))
      (.leaf 0x2a177b4deb3))) (.fork (.fork (.fork (.leaf 0x6e39b8c) (.leaf 0x2a02a7f9209))
      (.leaf 0x1d57648d8b1)) (.fork (.leaf 0x6304bf3) (.leaf 0x2b88a8810d132609c8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ce8f383cd8f34) (.leaf 0xe093464a35)) (.leaf 0x1d5548551b1)) (.fork
      (.leaf 0x6a0cb0d) (.leaf 0x1a2c6310abb))) (.fork (.fork (.fork (.leaf 0x1ec905140d5)
      (.leaf 0x2fccbf0ae4dadf6b6ca85ea04a7f9a8b4e5921342d104540e4c9126b09a8))
      (.leaf 0x2b7b6a75a85)) (.fork (.leaf 0x10bd37b4d1b) (.leaf 0x8051eac7510c65))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3198c64) (.leaf 0xb3d2cf2b3c2cec))
      (.leaf 0x1cf7413d045)) (.fork (.leaf 0x3b7caa7) (.leaf 0x2ce7a85ea03))) (.fork (.fork (.fork
      (.leaf 0x2e5cb96ae58b95ae54) (.leaf 0x1cff73d5b83)) (.leaf 0x1cf5688da1d)) (.fork
      (.leaf 0x75acc93) (.leaf 0xbf12e5cb3d1237)))) (.fork (.fork (.fork (.fork (.leaf 0x4bd92f4)
      (.leaf 0x484c9c026548c522ec143)) (.leaf 0x2a034e0d36f)) (.fork (.leaf 0x2a2b2cecaff)
      (.leaf 0xb0c2c08a49))) (.fork (.fork (.fork (.leaf 0xdd926848cf)
      (.leaf 0xb376a0da81e0307b21d627405bfa6a55a7547090c9410cf4f321cbfb26dc0cb))
      (.leaf 0x1ec97595cf5)) (.fork (.leaf 0x2a1737dcdcf) (.leaf 0x2b7ca85139443290c832309bc))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bf) (.leaf 0x2b904824b06))
      (.leaf 0x18b1410d02b)) (.fork (.fork (.leaf 0x2fc527349c3) (.leaf 0x2a14))
      (.leaf 0x2a29813e01b))) (.fork (.fork (.fork (.leaf 0x80be029) (.leaf
      (words [0x8931f4b1b2c0cab8, 0x5a8969dda2642e8c, 0x559cf76fe9b996a5, 0x37af9d627581d587,
      0x2cdda846a0]))) (.leaf 0x203b64d58c9)) (.fork (.leaf 0x1a8d31f4bfd)
      (.leaf 0x193664b19224634d56)))) (.fork (.fork (.fork (.fork (.leaf 0x43050bb)
      (.leaf 0x2a0ba8129fe6a41a78649d913432902b374cc922fcc9b426c892d)) (.leaf 0xadbd213)) (.fork
      (.leaf 0x1d6f2c9caa5) (.leaf 0x1ab265292423dc8b39))) (.fork (.fork (.fork (.leaf 0x2fcb)
      (.leaf 0x4824dcd2e74a35)) (.leaf 0x20296fbdb99)) (.fork (.leaf 0x1a2d361cd65)
      (.leaf 0x2b74ada92133760b08))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d5f) (.leaf
      (words [0x543230bf027049b9, 0x191a43290c83558d, 0xa75a9964c192a647, 0x6adc2a14a7fdaa26,
      0xb936b89ade2b7]))) (.leaf 0x203142ed059)) (.fork (.leaf 0x484cb0d) (.leaf 0x2fbfae1eb7d)))
      (.fork (.fork (.fork (.leaf 0x6a54145) (.leaf 0x4e55381)) (.leaf 0x1ed36a75a23)) (.fork
      (.leaf 0x2b71321cc6f) (.leaf 0x2a28a87936f3730afc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x649d923) (.leaf 0x2a03643d0b131f48c522ec145)) (.leaf 0x1a9d64d589f)) (.fork
      (.leaf 0x40acbf1) (.leaf 0x2024806932c4164954))) (.fork (.fork (.fork (.leaf 0x136f265c8f7)
      (.leaf
      (words [0x433550c9132249b9, 0xd38d46b90bc41650, 0x5a9d016fb18bf629, 0xf80d20298069ecc7,
      0xce7b36eb7dade69f, 0x2]))) (.leaf 0x2b7d75add55)) (.fork (.leaf 0x13093b44e95)
      (.leaf 0x193d))))))

/-- A part of `db8_86`. -/
def db8_86_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0xb376b69a83138042c4b112c28a2b26b8145)) (.leaf 0x2cdd3d54f4b)) (.fork (.fork
      (.leaf 0x29ff26a4997) (.leaf 0x2a0b)) (.leaf 0x2ce57b65ebf))) (.fork (.fork (.fork
      (.leaf 0x757dd59) (.leaf 0x2e4d7af920942c504340e4c7d28ac0cb)) (.leaf 0x1ec3648d8bf)) (.fork
      (.leaf 0x6854bfb) (.leaf 0xf5e3d50f4a3a2cd10)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fd0ff2) (.leaf 0xa7e53794db4c71)) (.leaf 0x80ed1c5)) (.fork (.leaf 0x1bef2c44a9f)
      (.leaf 0x1a9864c13903d60b1b))) (.fork (.fork (.fork (.leaf 0xa824145)
      (.leaf 0xb9359354318c93321cbf1050c0cd)) (.leaf 0x1d5b6fcdb85)) (.fork (.leaf 0x18b135ccd5b)
      (.leaf 0x2a164e590c732389be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc8d)
      (.leaf 0x1a946a49a90321cbfb)) (.leaf 0x1d6d4315043)) (.fork (.leaf 0x10592ae4a4b)
      (.leaf 0x2ce5adf6b69))) (.fork (.fork (.fork (.leaf 0x190d) (.leaf 0x10b1))
      (.leaf 0x1d6b6a75a19)) (.fork (.leaf 0x80bcc7d) (.leaf 0x194864f92f54090d54)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x10b131f4b0323dc8c322e0143)) (.leaf 0xb3b5381))
      (.fork (.leaf 0x31312ce4b2f) (.leaf 0x191c64490272fc8922))) (.fork (.fork (.fork
      (.leaf 0x3d5c9b9) (.leaf
      (words [0xae321cc7f2fec9b7, 0x9bf868898b04e191, 0xc1ec07581cff6fe, 0xdadeea15a836a078,
      0xb39ecd]))) (.leaf 0x203d75b5cff)) (.fork (.leaf 0x3133382ce01) (.leaf 0x2b8632589c6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c0caff) (.leaf 0x69e9a7869d9a74))
      (.leaf 0x1a994305035)) (.fork (.fork (.leaf 0xd1b292ca37) (.leaf 0x995))
      (.leaf 0x2e4d80ee039))) (.fork (.fork (.fork (.leaf 0x2b6eadb2b6aada2b66)
      (.leaf 0x104540e40cb)) (.leaf 0x2b916525917)) (.fork (.leaf 0x6fd4c7f)
      (.leaf 0x7b69ed07b191b53608ab2)))) (.fork (.fork (.fork (.fork (.leaf 0x48292084819204)
      (.leaf 0xdd731bc99f)) (.leaf 0x189f4bfd2f5)) (.fork (.leaf 0x20232c34abb)
      (.leaf 0x20147ab1d446f70c67))) (.fork (.fork (.fork (.leaf 0xb9f233c8c5)
      (.leaf 0x2e4d4e290c042d4c87050c0cb)) (.leaf 0x2b736fe5be9)) (.fork (.leaf 0x1eb3374cd83)
      (.leaf 0xbf19399))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800dfe)
      (.leaf 0x139b4e450c8)) (.leaf 0xadc50c1)) (.fork (.leaf 0x647cb13)
      (.leaf 0x102e4090ff23a00a4b))) (.fork (.fork (.fork (.leaf 0x75440cd)
      (.leaf 0x2ce7a85ea0775bdd5c7559cf5643cc912fc40cb)) (.leaf 0x29ff6a25a7b)) (.fork
      (.leaf 0x2fcf329cc93) (.leaf 0x18c84ca11c03bc0ab9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a846a09a8069f9a7c) (.leaf 0xb936cdda822a0342c4de331f48b9)) (.leaf 0x1bf964b58a7))
      (.fork (.leaf 0x137731bcbc5) (.leaf 0x2b70a8210bf))) (.fork (.fork (.fork
      (.leaf 0x1b8f251c933) (.leaf 0x139a43210b4)) (.leaf 0x202b7afde67)) (.fork
      (.leaf 0x1d693d64ee1) (.leaf 0x3764b0728d4a2b))))))

/-- A part of `db8_86`. -/
def db8_86_17 : Bank ℕ :=
  .fork db8_86_15 db8_86_16

/-- A part of `db8_86`. -/
def db8_86_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930)
      (.leaf 0xb376b80adeab69a825a946a4992c42c4f4e3578d543220c86292ca3726e09b6))
      (.leaf 0x2a253db4f3b)) (.fork (.fork (.leaf 0x203926e4955) (.leaf 0x10c1))
      (.leaf 0x2b897b75ebd))) (.fork (.fork (.fork (.leaf 0x7401cfe) (.leaf 0x643d21342c4c7d))
      (.leaf 0x1d6d64d58b3)) (.fork (.leaf 0x19293224bf1) (.leaf 0x26f89b426a88ed23388ba)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d5cf55) (.leaf 0x40d102a)) (.leaf 0x7b251b7)) (.fork
      (.leaf 0x1b8f2abca9b) (.leaf 0x1a8864813803d20b11))) (.fork (.fork (.fork (.leaf 0x2013)
      (.leaf 0x2cdd7405a8b4e0504340e4b02)) (.leaf 0x1cf76e3db85)) (.fork (.leaf 0x4824dd1)
      (.leaf 0x80e9ed275a8c91))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3220c863210c82)
      (.leaf 0xb93ca35)) (.leaf 0x1d5742c5045)) (.fork (.leaf 0x3bd4abb) (.leaf 0x2e59a886a0d)))
      (.fork (.fork (.fork (.leaf 0xbf3efcd) (.leaf 0x42c4c7d)) (.leaf 0x1d596a2da19)) (.fork
      (.leaf 0x7b24c89) (.leaf 0xca03258bc72e70a2a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4db936c) (.leaf 0xadaea0642c4c7d)) (.leaf 0x2b714e45379)) (.fork
      (.leaf 0x2b7d2c94b07) (.leaf 0xf443ce8e83))) (.fork (.fork (.fork (.leaf 0x3b8493f)
      (.leaf 0x2e4db376b73adb1d607561bf86a51a1862e9213430104340e4d65321cc7f))
      (.leaf 0x20297565cff)) (.fork (.leaf 0x2cdb37acde1) (.leaf 0xb36eb73adbab6c2c6cb09))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2928a48) (.leaf 0x63318ca63218c6))
      (.leaf 0x1a23413d02f)) (.fork (.fork (.leaf 0xc712c24a2d) (.leaf 0xb25))
      (.leaf 0x2b83810e025))) (.fork (.fork (.fork (.leaf 0xa836a0b) (.leaf 0xa80921342c4c7d))
      (.leaf 0x2a1764dd90f)) (.fork (.leaf 0x1aa13244bfb) (.leaf 0x1aa26a61a8e4664d64)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43690d8) (.leaf 0x3734c652bf4a2d)) (.leaf 0xaded215)) (.fork
      (.leaf 0x1ec92c74aad) (.leaf 0xef43ba8ee03b58ba7))) (.fork (.fork (.fork (.leaf 0xb07267c8b9)
      (.leaf 0x2fceb936b91add2a10a83aa0c4e050cb43010be3230c8426f09b4)) (.leaf 0x29ff6fddbdf))
      (.fork (.leaf 0x1bed3774d6f) (.leaf 0x6aa12ff40c0d60))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x374cdcd) (.leaf 0xb3fab86a85539043210b73244c7a31e09c126a89a8)) (.leaf 0xa8150b7))
      (.fork (.leaf 0x62c4aa9) (.leaf 0xbfc2fc8a2d))) (.fork (.fork (.fork (.leaf 0x6fe4145)
      (.leaf 0x1929)) (.leaf 0x20296a25a2f)) (.fork (.leaf 0x2cf53274c7f)
      (.leaf 0xb992e5a4e2d0be)))) (.fork (.fork (.fork (.fork (.leaf 0x64ed937)
      (.leaf 0x2cdda80938142c4c7d28ac8c322e0145)) (.leaf 0x1b8f62f58a7)) (.fork (.leaf 0x42fcc89)
      (.leaf 0xada2a004e010b731e09a8))) (.fork (.fork (.fork (.leaf 0x192f26e4921)
      (.leaf 0x19316488d5b)) (.leaf 0x2ce575b5d59)) (.fork (.leaf 0x1cf53b94edb)
      (.leaf 0x37acb1b28dc9b3))))))

/-- A part of `db8_86`. -/
def db8_86_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b3)
      (.leaf 0x2ce5a80d3804304c8d3210b112c24a3527089c026d08b9)) (.leaf 0x4e150b5)) (.fork (.fork
      (.leaf 0x2b7b26f49a1) (.leaf 0xddd)) (.leaf 0x29ff80a6017))) (.fork (.fork (.fork
      (.leaf 0x7b1dec1) (.leaf 0x3bc8ee83b78ed4)) (.leaf 0x1ed364d58bf)) (.fork (.leaf 0x68acbfb)
      (.leaf 0x43290c042d8ff5)))) (.fork (.fork (.fork (.fork (.leaf 0x4111042)
      (.leaf 0x8cf23148bb)) (.leaf 0xa825207)) (.fork (.leaf 0x1d532c34aa7)
      (.leaf 0x1a9e64d93963d78b27))) (.fork (.fork (.fork (.leaf 0x2b93) (.leaf
      (words [0x1b28d499522ec0cb, 0xcd54321cbf12c9cb, 0xe290c042d5059413, 0xda835cff6a4992a4,
      0x2e4]))) (.leaf 0x1ebf6fbdb8f)) (.fork (.leaf 0x191d3774d5b) (.leaf 0x64d192a463cd54)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x329cca3) (.leaf 0xb9d28d48cd))
      (.leaf 0x1ec9430504d)) (.fork (.leaf 0x10db2ceca4b) (.leaf 0x2e4fadf6b71))) (.fork (.fork
      (.fork (.leaf 0x68740cd) (.leaf 0xa82a0307b21a906a2d92a4e0504340e4c882c34afd))
      (.leaf 0x1ec16a2da23)) (.fork (.leaf 0x810cc91) (.leaf 0x1c16703130d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18ae62b18aa62a18a6) (.leaf
      (words [0x383210a3726548c5, 0xd0c142f90b140d0f, 0x4a990f4e09380484, 0xc69e194365019306,
      0xa15a846a036a39a8, 0xb376b7bada6]))) (.leaf 0xb995391)) (.fork (.leaf 0xdeb320cb9d)
      (.leaf 0x1d507519314411493c))) (.fork (.fork (.fork (.leaf 0x42fc9b7)
      (.leaf 0xb936a176a61a943774c913224bfb2c349c1)) (.leaf 0x2a1175a5d4b)) (.fork
      (.leaf 0x10bd3d54e83) (.leaf 0x491923c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cc0b2e) (.leaf 0x8092022807a01c)) (.leaf 0x1bef42cd039)) (.fork
      (.leaf 0xdf52c94a35) (.leaf 0x2b91a8a69f7))) (.fork (.fork (.fork (.leaf 0xadf6b7b)
      (.leaf 0xadeea0c80ea01e7b31ec379a5d5b6fe9be246e10b140e4c9231f4b1126d09b2))
      (.leaf 0x1b9768bda11)) (.fork (.leaf 0x755cc7f) (.leaf 0xa84aa08a7f9209)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4855213) (.leaf 0x4e6d3824ddd213)) (.leaf 0x1d6b4e6d315)) (.fork
      (.leaf 0x203b2c9cabd) (.leaf 0x20267af9d566fb8c7d))) (.fork (.fork (.fork
      (.leaf 0xc7b26ac8c5) (.leaf
      (words [0x226871209321cbfb, 0x1cff7021b8f6a41a, 0x5c1d6e75a9d60754, 0xa80c1ed87b49eca7,
      0xe4dae0eb73810203, 0x2]))) (.leaf 0x2ce7701dbf3)) (.fork (.leaf 0x203137b4d8b)
      (.leaf 0x9c026d89ac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b5ced5)
      (.leaf 0xadeaa144e2d380484cc922c749c1)) (.leaf 0x189f465d18d)) (.fork (.leaf 0x688caad)
      (.leaf 0x1a1862c0aa7))) (.fork (.fork (.fork (.leaf 0x75bc0cd) (.leaf 0x3bd0eea3b80ed6))
      (.leaf 0x2a176a6da7b)) (.fork (.leaf 0xf5f37dcd11) (.leaf 0x64d93963d78b25)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6a55a93) (.leaf 0x2e4fadf2a094e090cb37acc8c26f09b6))
      (.leaf 0x1cf562ed8b5)) (.fork (.leaf 0x62bcbf1) (.leaf 0xadfaa164e590c732389be))) (.fork
      (.fork (.fork (.leaf 0x1d6126dc941) (.leaf 0x138043209c0)) (.leaf 0x29ff7b05eaf)) (.fork
      (.leaf 0x1ed13d64eeb) (.leaf 0xe0b2ceca35))))))

/-- A part of `db8_86`. -/
def db8_86_20 : Bank ℕ :=
  .fork db8_86_18 db8_86_19

/-- A part of `db8_86`. -/
def db8_86_21 : Bank ℕ :=
  .fork db8_86_17 db8_86_20

/-- A part of `db8_86`. -/
def db8_86_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23388cc) (.leaf 0x3590d5a))
      (.leaf 0x2a093d64f37)) (.fork (.fork (.leaf 0x2015265494f) (.leaf 0xc91))
      (.leaf 0x2b737b25ebd))) (.fork (.fork (.fork (.leaf 0x1bf66fd1bf26fc1bee)
      (.leaf 0x643d0b131f40cb)) (.leaf 0x1d6364ad8b3)) (.fork (.leaf 0x192531f4bf1)
      (.leaf 0x26f89b426a88eb23388ba)))) (.fork (.fork (.fork (.fork (.leaf 0x3d2cf49)
      (.leaf 0xa8a5aa969e191340b8dd3)) (.leaf 0x75ad1ad)) (.fork (.leaf 0x6a6cb27)
      (.leaf 0x69d990e4db92063cd8aff))) (.fork (.fork (.fork (.leaf 0x7b4c0d5)
      (.leaf 0xbf3afccae453964e510cb3238c8c26f89bc)) (.leaf 0x2e4d6a75a93)) (.fork
      (.leaf 0x10d93824d19) (.leaf 0x20287b01d5842c0c79))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31fcc79) (.leaf 0x2a0b4e310c132109b4)) (.leaf 0x7535045)) (.fork (.leaf 0x3ba4ab3)
      (.leaf 0x2e4da85ea09))) (.fork (.fork (.fork (.leaf 0xbf0efbf) (.leaf 0x42c503931f4b11))
      (.leaf 0x1cff68b5a1d)) (.fork (.leaf 0x7afcc7f) (.leaf 0x9d627308f5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4c65315) (.leaf 0x1a9c6a299224e513903d60f563d50f4e37acd5e2c94b1b))
      (.leaf 0x2a154e5536d)) (.fork (.leaf 0x2b732c6cb07) (.leaf 0xddc3748d19))) (.fork (.fork
      (.fork (.leaf 0xdf726fc8cf) (.leaf 0xb936cdbadceb6eadb10bd2c30b0a)) (.leaf 0x1ed575b5cf5))
      (.fork (.leaf 0x2b7137b4dd7) (.leaf 0x4e593944e3138a)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x274c9d1) (.leaf 0x42c49b7)) (.leaf 0x1a1140e502f)) (.fork (.fork
      (.leaf 0xb9f28dca2d) (.leaf 0x136e)) (.leaf 0x2b7980e6025))) (.fork (.fork (.fork
      (.leaf 0x2a06a812a02a8029fe) (.leaf 0x799dcff6e5db85)) (.leaf 0x2a07649d913)) (.fork
      (.leaf 0x1a99321cbfb) (.leaf 0x1a9e6a51a8a465cd60)))) (.fork (.fork (.fork (.fork
      (.leaf 0x432d0c5) (.leaf 0xd553440a35)) (.leaf 0xaddd215)) (.fork (.leaf 0x1ebd2c34ab3)
      (.leaf 0xaba2ac0aa62a70a2d))) (.fork (.fork (.fork (.leaf 0xa37233c8bb)
      (.leaf 0xb935d6e758cf633d4cedc324cb1b2a98aa4)) (.leaf 0x20316fedb99)) (.fork
      (.leaf 0x1a7b374cd65) (.leaf 0x2e54b3b123b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3608d8035f8d7c) (.leaf 0x2e4dae1aa144e6920943290c8)) (.leaf 0x203b432d059)) (.fork
      (.leaf 0x629ca9b) (.leaf 0x2fbfb95ee4d))) (.fork (.fork (.fork (.leaf 0x6e340d5)
      (.leaf 0x6fed92a64a10c63bc8ee83550c932fc4b272a600d7)) (.leaf 0x202569fda2d)) (.fork
      (.leaf 0x2b713224c71) (.leaf 0x2b92ae213773760b08)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64c592d) (.leaf 0x2e4db36ca37)) (.leaf 0x1b8562cd8a7)) (.fork (.leaf 0x42d4c7d)
      (.leaf 0xadbaa064e190b131f89ae))) (.fork (.fork (.fork (.leaf 0x138b26cc8f5) (.leaf
      (words [0xd63558c912a989c1, 0x58b64e411ae413ce, 0xfb1a98687991c62f, 0x98069e6775f9d6a6,
      0x9ff80da03480c202, 0x9ecdbadf6b79adae, 0xb3]))) (.leaf 0x2cdd7585d59)) (.fork
      (.leaf 0x1be93d04ed3) (.leaf 0x2a0b320c9b3))))))

/-- A part of `db8_86`. -/
def db8_86_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ab)
      (.leaf 0x1a8e4e010b12fc4b1128ac9ad)) (.leaf 0x2e573d9cf53)) (.fork (.fork
      (.leaf 0x2b7126e499f) (.leaf 0x1394)) (.leaf 0x2e4d7b6dec9))) (.fork (.fork (.fork
      (.leaf 0x1eb27ac1eae7ab1eaa) (.leaf 0x2e4fb376b69a825382432cc8c26f09b6))
      (.leaf 0x1ed764d58bb)) (.fork (.leaf 0x6884bfb) (.leaf 0x3d88f583d38e8d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40d103240c102e) (.leaf 0x191340d4b03)) (.leaf 0xa81d209)) (.fork
      (.leaf 0x1cf52ab4aa3) (.leaf 0x1a9c64d13943d70b25))) (.fork (.fork (.fork (.leaf 0x2b67)
      (.leaf
      (words [0x652fc4b2728d499f, 0x1045356cc93321cc, 0x2c138248e90c6430, 0xe6fe1b836a2d9356,
      0x9ff80d20307b21d6, 0xeb73a8a2a1ca836, 0xae]))) (.leaf 0x1d6d7015b83)) (.fork
      (.leaf 0x18bb35fcd5b) (.leaf 0xae190d132589c6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3270c9a3260c96) (.leaf 0x10bf26d09b2)) (.leaf 0x1e67415d04d)) (.fork
      (.leaf 0x10c72c9ca4b) (.leaf 0x2ce5adeeb6f))) (.fork (.fork (.fork (.leaf 0x1933)
      (.leaf 0xadcda946a40c872fecb0d)) (.leaf 0x1e6968b5a25)) (.fork (.leaf 0x80e4c87)
      (.leaf 0x1ab06a992ff40b8d5e)))) (.fork (.fork (.fork (.fork (.leaf 0x4e5d395)
      (.leaf 0xb3750b12c74a37)) (.leaf 0xb95538b)) (.fork (.leaf 0xdcf319cb9f)
      (.leaf 0x1a8469e90312ff092c))) (.fork (.fork (.fork (.leaf 0x40d492b)
      (.leaf 0x80a5a9468892132fecaa6)) (.leaf 0x2a03755dd4b)) (.fork (.leaf 0x104d3b94e81)
      (.leaf 0xdff3464a35)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c48b10)
      (.leaf 0x6fb1bea6fa1be6)) (.leaf 0x1b8d4135039)) (.fork (.leaf 0xde12c44a35)
      (.leaf 0x2b75a8269f7))) (.fork (.fork (.fork (.leaf 0x2b78addab74adcab70)
      (.leaf 0x1b8548250b140e4c7d)) (.leaf 0x2e5b650d92f)) (.fork (.leaf 0x7004c87)
      (.leaf 0x810a03880b91bf3630abc)))) (.fork (.fork (.fork (.fork (.leaf 0x4851212484120e)
      (.leaf 0x382cb3b)) (.leaf 0x1bfd4e3530b)) (.fork (.leaf 0x20332c6cab7)
      (.leaf 0x20207ae1d506fa0c71))) (.fork (.fork (.fork (.leaf 0xc6526548c3)
      (.leaf 0xbf3ae4dae46a10a83aa0b4e050cb43010be3230c8426f09b4)) (.leaf 0x2cdd6fedbef)) (.fork
      (.leaf 0x1ec937b4d83) (.leaf 0x485120a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a58e94) (.leaf 0x1aa648d8f66)) (.leaf 0xaded0cb)) (.fork (.leaf 0x64f4b31)
      (.leaf 0x1a0e6298a9d))) (.fork (.fork (.fork (.leaf 0x1d63050c0cb)
      (.leaf 0xbf32fc2a85ea04a7f9e676e15a94484d0c742d0c912c9c9ac26a00cb)) (.leaf 0x2a096a65a77))
      (.fork (.leaf 0xf493784d0f) (.leaf 0x6428b01)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a2da89) (.leaf 0xb936b74a822a024e050b131f48b9)) (.leaf 0x1c0764d58a7)) (.fork
      (.leaf 0x138d3214bc7) (.leaf 0xadf2a144e510c532309bc))) (.fork (.fork (.fork
      (.leaf 0x1cf7251c93d) (.leaf 0x43049c0)) (.leaf 0x20317b35e67)) (.fork (.leaf 0x1ebf3d2cee9)
      (.leaf 0x194a4908f72))))))

/-- A part of `db8_86`. -/
def db8_86_24 : Bank ℕ :=
  .fork db8_86_22 db8_86_23

/-- A part of `db8_86`. -/
def db8_86_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e) (.leaf 0x2ff0bf2))
      (.leaf 0x2b7b3d7cf45)) (.fork (.fork (.leaf 0x2043270c955) (.leaf 0x1215))
      (.leaf 0x2cdd7b25ec1))) (.fork (.fork (.fork (.leaf 0x1d547549d507539d4c) (.leaf 0x643cc7d))
      (.leaf 0x1eb3643d8bb)) (.fork (.leaf 0x19313224bf3) (.leaf 0x3248c8831f8bbb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d8cf5f) (.leaf 0xd5e3550d0e)) (.leaf 0x80c51c1)) (.fork
      (.leaf 0x1bed2c34a9f) (.leaf 0x1a8a64893823d28b13))) (.fork (.fork (.fork (.leaf 0x80d4145)
      (.leaf 0xbf31a8b4e050c042d504340e4b2726ac0cb)) (.leaf 0x1d576fcdb83)) (.fork
      (.leaf 0x4c84d81) (.leaf 0x2b684e010b331e09a8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3224c85) (.leaf 0x42dd0b432189c0)) (.leaf 0x1d6342ed043)) (.fork
      (.leaf 0x10432a8ca49) (.leaf 0x2cdbadceb69))) (.fork (.fork (.fork (.leaf 0x62cc0cb)
      (.leaf 0x6e5db8d)) (.leaf 0x1d636a55a19)) (.fork (.leaf 0x7b4cc93)
      (.leaf 0x49012364594ff2)))) (.fork (.fork (.fork (.fork (.leaf 0x4e0d381)
      (.leaf 0xa81921342c4c7d2f1cb9f2c1c143)) (.leaf 0x2b7b4e55379)) (.fork (.leaf 0x2ce52c94b11)
      (.leaf 0x12144828ff5))) (.fork (.fork (.fork (.leaf 0x3bd4953)
      (.leaf 0x2b734e190c94301039321c0cb)) (.leaf 0x2033758dcff)) (.fork (.leaf 0x2e4d37d4deb)
      (.leaf 0x27589cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2accab1)
      (.leaf 0x64e993864d9934)) (.leaf 0x69f5035)) (.fork (.fork (.leaf 0xc8d2c94a2b)
      (.leaf 0xc8e)) (.leaf 0x2ce580f6029))) (.fork (.fork (.fork (.leaf 0xa86ea17)
      (.leaf 0x42c504340e4c7d)) (.leaf 0x2b7364ad917)) (.fork (.leaf 0x6fbcc79)
      (.leaf 0x75c9d6875791ab35e0aa8)))) (.fork (.fork (.fork (.fork (.leaf 0x46991a446891a0)
      (.leaf 0x29f72c34145)) (.leaf 0xbf0d23b)) (.fork (.leaf 0x1ec92c74ab3)
      (.leaf 0x1a2c6889a186838bfb))) (.fork (.fork (.fork (.leaf 0xb2526f48b9)
      (.leaf 0x2e4dae0eb7380c1ec87ae1d627581d016a55a7f6860c93321cbfb)) (.leaf 0x2a117005be3))
      (.fork (.leaf 0x1d553774d79) (.leaf 0xa8a136d3730afc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3774dd9) (.leaf 0x2a164e5d0c832449c1)) (.leaf 0xa83d0c1)) (.fork (.leaf 0x642cb03)
      (.leaf 0x3578d543438a37))) (.fork (.fork (.fork (.leaf 0x1cf503540cb) (.leaf 0x10c737dcb27))
      (.leaf 0x203d6a75a2f)) (.fork (.leaf 0x2e67329cc89) (.leaf 0xbf3afc44e5d0ca)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a206879a1c6869a18) (.leaf 0x2b864e04c7d27349ad))
      (.leaf 0x1be3643d8a7)) (.fork (.leaf 0x432cc91) (.leaf 0xade2a104e410bb32209b8))) (.fork
      (.fork (.fork (.leaf 0x1a9126dc92d) (.leaf 0x29ff64c4d5b2fc49b9)) (.leaf 0x2e4d75bdd61))
      (.fork (.leaf 0x1d593d24edb) (.leaf 0x64d992c6488d56))))))

/-- A part of `db8_86`. -/
def db8_86_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc)
      (.leaf 0x6ac1aa640b8d5e)) (.leaf 0x4e650c9)) (.fork (.fork (.leaf 0x2cff275c9af)
      (.leaf 0x9b9)) (.leaf 0x2a1780ee015))) (.fork (.fork (.fork (.leaf 0x201a80620168052012)
      (.leaf 0x2e4f42c504340e4c7d2c4c0cb)) (.leaf 0x203364ad8c7)) (.fork (.leaf 0x68d4bfb)
      (.leaf 0x4e5138a4e01167)))) (.fork (.fork (.fork (.fork (.leaf 0x42d50b1)
      (.leaf 0x136f2f1c8f7)) (.leaf 0xa83d20b)) (.fork (.leaf 0x1d572c4caa9)
      (.leaf 0x1aac651123c3db0b2f))) (.fork (.fork (.fork (.leaf 0xb93c145)
      (.leaf 0xb9350c63550c93321cbf1050c0cd)) (.leaf 0x1ec96fedb8f)) (.fork (.leaf 0x1a1935dcd65)
      (.leaf 0x203a80c11c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf 0xb93ea144e5920943290c832449c1)) (.leaf 0x8075059)) (.fork (.leaf 0x470cabd)
      (.leaf 0x2e55ae26b73))) (.fork (.fork (.fork (.leaf 0x1a73)
      (.leaf 0x2e4dadcea1ca8369ff6a51a774e0923a42f4c882c34afd)) (.leaf 0x1ecb6a55a23)) (.fork
      (.leaf 0x29ff31e4c67) (.leaf 0x204e811132b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1912644190e643190a) (.leaf
      (words [0x343ce0c8423148b9, 0x121343050be42c50, 0x4c192a643d3824e0, 0xe6a31a78650d9406,
      0xb69a856a11a80da8, 0x2cddadee]))) (.leaf 0xbf3539b)) (.fork (.leaf 0xe013264b9f)
      (.leaf 0x1eb87ab931e413c946))) (.fork (.fork (.fork (.leaf 0x43249c3)
      (.leaf 0x80a1ec07560c7e)) (.leaf 0x2b737585d51)) (.fork (.leaf 0x118f3afce8d)
      (.leaf 0x65299404098d56)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ef0bba)
      (.leaf 0xa86aa18a85aa14)) (.leaf 0x1bf94305039)) (.fork (.leaf 0xe0b2ceca37)
      (.leaf 0x2cdba826a03))) (.fork (.fork (.fork (.leaf 0xb39ace4)
      (.leaf 0x6e15a8942c503931f4ab8)) (.leaf 0x1cf5689da19)) (.fork (.leaf 0x7584c89)
      (.leaf 0xadfab74ada92133760b08)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5239)
      (.leaf 0x191f)) (.leaf 0x29f74ddd36d)) (.fork (.leaf 0x2a0d2c74aff)
      (.leaf 0x80d1ecc7591bfc42f0c89))) (.fork (.fork (.fork (.leaf 0xc8f26fc8c5) (.leaf
      (words [0x433d3cd65321c9b7, 0xda8b68611c243250, 0x561d016fe9b856a4, 0xda81e0307b21d627,
      0xb376a0]))) (.leaf 0x1eb7753dcf5)) (.fork (.leaf 0x2a03378cdcf)
      (.leaf 0xadcaa0a4e290ca43010be32409c0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bacee9) (.leaf 0x2b6b64699164e08f4a378cddd3584b11)) (.leaf 0x1be3482d1a7)) (.fork
      (.leaf 0x68b4ab9) (.leaf 0x1a2262e8ab1))) (.fork (.fork (.fork (.leaf 0x7aac0d7)
      (.leaf 0x2a0780ae01a8051ec47af9cff6e1590f631d8b562b98ac)) (.leaf 0x2b736a4da7f)) (.fork
      (.leaf 0x104f35fcd1b) (.leaf 0x65292423dc8b39)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a8da9d) (.leaf 0x643d0b131f4b0c28dc8b8)) (.leaf 0x1cff631d8b3)) (.fork
      (.leaf 0x62e4bf1) (.leaf 0xadfaa164e590cb32389be))) (.fork (.fork (.fork
      (.leaf 0x1ebf26b4945) (.leaf 0x103b)) (.leaf 0x2a0d7b25ead)) (.fork (.leaf 0x20313d4cef3)
      (.leaf 0x13944e29380))))))

/-- A part of `db8_86`. -/
def db8_86_27 : Bank ℕ :=
  .fork db8_86_25 db8_86_26

/-- A part of `db8_86`. -/
def db8_86_28 : Bank ℕ :=
  .fork db8_86_24 db8_86_27

/-- A part of `db8_86`. -/
def db8_86_29 : Bank ℕ :=
  .fork db8_86_21 db8_86_28

/-- A part of `db8_86`. -/
def db8_86_30 : Bank ℕ :=
  .fork db8_86_14 db8_86_29

/-- A part of `db8_86`. -/
def db8_86_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x10b13d78f543d24d1b))
      (.leaf 0x2a033d2cf37)) (.fork (.fork (.leaf 0x1ec926dc94b) (.leaf 0x10c8))
      (.leaf 0x2a177b4dead))) (.fork (.fork (.fork (.leaf 0x6e11b82)
      (.leaf 0x2a03686190f42c5059413cc7d)) (.leaf 0x1d47643d8b5)) (.fork (.leaf 0x62ecbf3)
      (.leaf 0x2b86a8790d132589c6)))) (.fork (.fork (.fork (.fork (.leaf 0x3bd4ef3)
      (.leaf 0x3d70f523d20d0e)) (.leaf 0x1d4b482d1b1)) (.fork (.leaf 0x69f4b0d)
      (.leaf 0x68c98ca4ca91c23bc8ab9))) (.fork (.fork (.fork (.leaf 0x7afc0d7)
      (.leaf 0xbf32fc2a85ea04a7f9a8b42d104540e4c912c9cb0326b09a8)) (.leaf 0x2b7d6a75a7f)) (.fork
      (.leaf 0x10bb37acd19) (.leaf 0x68b1a226860bfb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ff4bfb) (.leaf 0xae0ab80adf2b7a)) (.leaf 0x1cf54135043)) (.fork (.leaf 0x3b5ca9d)
      (.leaf 0x2ce7a8569ff))) (.fork (.fork (.fork (.leaf 0xb93ae4c)
      (.leaf 0x2a117595d627529cf76fe9be242e8c892c6cb032ae8ab8050c0cd)) (.leaf 0x1cf7688da1b))
      (.fork (.leaf 0x75a4c87) (.leaf 0xbefae56b3b923737f8b2e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491d241) (.leaf 0x1ebe42cd04340e4c7d)) (.leaf 0x29ff4e0536f)) (.fork
      (.leaf 0x2a172c9caff) (.leaf 0xb062bf0a4928a88b8))) (.fork (.fork (.fork (.leaf 0xdd7267c8cd)
      (.leaf
      (words [0x872fecb0326dc0cb, 0x5a9569d51c23d3cc, 0x589d607571d56740, 0x9a836a0780c1ec87,
      0xb376a2]))) (.leaf 0x1ec3756dcf7)) (.fork (.leaf 0x2a1537d4dcd) (.leaf 0x3dd8f6c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bf) (.leaf 0xae413774824b06))
      (.leaf 0x18a740e502b)) (.fork (.fork (.leaf 0x2fc327349c1) (.leaf 0x9ae))
      (.leaf 0x2a1780ee01b))) (.fork (.fork (.fork (.leaf 0x202e80b202a80a2026) (.leaf
      (words [0x7d2c6cb032ae0a4b, 0xda1842e90433224c, 0xfe1b856a55a8969d, 0x27581d587405bfa6,
      0xa11a80debe799dd6, 0xb376]))) (.leaf 0x203d64d58c7)) (.fork (.leaf 0x1a8f31f4bfb)
      (.leaf 0x193464a99204634d54)))) (.fork (.fork (.fork (.fork (.leaf 0x43010be42f10ba)
      (.leaf 0xb936b7bade2b76add2b69378cdd7)) (.leaf 0xadb5213)) (.fork (.leaf 0x1d6b2c9caa3)
      (.leaf 0x1aac651123c3db0b31))) (.fork (.fork (.fork (.leaf 0x2fbd)
      (.leaf 0x2fcc6a2d38143210c040e4b27)) (.leaf 0x201f6f9db97)) (.fork (.leaf 0x1a233604d65)
      (.leaf 0x2b7aadc1213))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3584d5f)
      (.leaf 0x6a8993a4e68f62)) (.leaf 0x203142f5057)) (.fork (.leaf 0x484cb0b)
      (.leaf 0x2fc5ae1eb7b))) (.fork (.fork (.fork (.leaf 0x6a44143)
      (.leaf 0x2e4db376b73a856a0da7fda946a41a8a64a1382321cb112c34afd)) (.leaf 0x1ecd6a55a27))
      (.fork (.leaf 0x2b713214c6f) (.leaf 0x2a2ea89136d3748b02)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19266491922648191e) (.leaf 0xb936cdd378cb13)) (.leaf 0x1a9964a58a1)) (.fork
      (.leaf 0x40a4bf1) (.leaf 0x202080593284164950))) (.fork (.fork (.fork (.leaf 0x136d26548f5)
      (.leaf
      (words [0x543244c7e27049b9, 0x1059410ced63558d, 0x31d8bf629d38d42f, 0xb7405bec6a6191c6,
      0x1a7b31d6a7561d4, 0xf6b79adae9ff80d2, 0xb39ecdbad]))) (.leaf 0x2b7b75c5d55)) (.fork
      (.leaf 0x13013b24e97) (.leaf 0xa80da9469e1a74374cd65))))))

/-- A part of `db8_86`. -/
def db8_86_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268099e)
      (.leaf 0x2cddadcd3773770dda2c44b0928d4a2b)) (.leaf 0x2b893da4f41)) (.fork (.fork
      (.leaf 0x29ff26ac995) (.leaf 0x138b)) (.leaf 0x2ce57b5debf))) (.fork (.fork (.fork
      (.leaf 0x756dd57) (.leaf 0x2ce5a825ed67af9d5b64d592362e18b662c8c7d)) (.leaf 0x1eb7645d8bd))
      (.fork (.leaf 0x193b324cbf3) (.leaf 0xf5c3d48f483a2cd0e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ddcf73) (.leaf 0x29f74db4995)) (.leaf 0x80ed1c1)) (.fork (.leaf 0x1bef2c44a9d)
      (.leaf 0x1a9464b138c3d50b1b))) (.fork (.fork (.fork (.leaf 0x2a01)
      (.leaf 0xb93603075b9d6064d592d62ed0c6324cc87)) (.leaf 0x1d596fbdb85)) (.fork
      (.leaf 0x18a735b4d5b) (.leaf 0x2a164e590c532389be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3244c8d) (.leaf 0x6a399264e18f4e)) (.leaf 0x1d6542f5045)) (.fork
      (.leaf 0x104f2abca4b) (.leaf 0x2cddadd6b6b))) (.fork (.fork (.fork (.leaf 0x18c5)
      (.leaf 0xc7d)) (.leaf 0x1d616a4da1d)) (.fork (.leaf 0x80b4c7f) (.leaf 0x124648f1167))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e4138e4e3138a) (.leaf 0x42c4c7d2c0c8f723348c322ec143))
      (.leaf 0x2ce74e5d383)) (.fork (.leaf 0x2e4f2c9cb1d) (.leaf 0x191a64410272fc0920))) (.fork
      (.fork (.fork (.leaf 0x3d5c9b7)
      (.leaf 0xa81deb275a1be269d5a2268618b0482d1ae3d8ceea3b58dd32fecb03)) (.leaf 0x203b75bdcff))
      (.fork (.leaf 0x31313824dff) (.leaf 0x3770dd2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c0cafd) (.leaf 0x68d1a3268b9a2c)) (.leaf 0x1a8f42dd035)) (.fork (.fork
      (.leaf 0xd192924a35) (.leaf 0x8f5)) (.leaf 0x2e4d80f6033))) (.fork (.fork (.fork
      (.leaf 0xa8bea2b) (.leaf 0x7405b854115039)) (.leaf 0x2b896505919)) (.fork (.leaf 0x6fd4c7d)
      (.leaf 0x7b51eca7b011b535f0aac)))) (.fork (.fork (.fork (.fork (.leaf 0x47111c247011be)
      (.leaf 0x137731bc99f)) (.leaf 0xbf35247)) (.fork (.leaf 0x201b2c0cabd)
      (.leaf 0x201a7ac9d4a6f88c65))) (.fork (.fork (.fork (.leaf 0xb9d23348c3)
      (.leaf 0x2e4dae0eb7380c1ed67b21eb8799dd626e15a9068610b5321cbfb)) (.leaf 0x2b696fbdbed))
      (.fork (.leaf 0x1d6137b4d79) (.leaf 0xae213793760b08))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37d8df4) (.leaf 0x6a65a9448250c832449c1)) (.leaf 0xadc50bd)) (.fork
      (.leaf 0x647cb11) (.leaf 0x103440a8a49))) (.fork (.fork (.fork (.leaf 0x75140cb)
      (.leaf 0x20147ab1d44)) (.leaf 0x29ff6a2da79)) (.fork (.leaf 0x2fcd329cc91)
      (.leaf 0x6298a9d)))) (.fork (.fork (.fork (.fork (.leaf 0x1a7a69e1a7669d1a72)
      (.leaf 0x190f42c4c7d22e0145)) (.leaf 0x1bf3648d8ab)) (.fork (.leaf 0x136f319cbc7)
      (.leaf 0xade2a104e410bd32209b8))) (.fork (.fork (.fork (.leaf 0x1aa3270c92d)
      (.leaf 0x4e05039)) (.leaf 0x20157ab5e67)) (.fork (.leaf 0x1d633d4cedb)
      (.leaf 0x42f4ded2c74a35))))))

/-- A part of `db8_86`. -/
def db8_86_33 : Bank ℕ :=
  .fork db8_86_31 db8_86_32

/-- A part of `db8_86`. -/
def db8_86_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23d88f4)
      (.leaf 0x6a4992a4e34f5237acc883218a3726e09b6)) (.leaf 0x2a113d64f3b)) (.fork (.fork
      (.leaf 0x203126dc955) (.leaf 0x2b7a)) (.leaf 0x2b837b6debd))) (.fork (.fork (.fork
      (.leaf 0x73d9cf4) (.leaf 0x190f48250b1410cc7d)) (.leaf 0x1d7364d58b1)) (.fork
      (.leaf 0x192731fcbf3) (.leaf 0x26f09b226a08ed23308b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d64f53) (.leaf 0x4db4c6526548c5)) (.leaf 0x7b251b5)) (.fork (.leaf 0x1b8d2ab4a99)
      (.leaf 0x1a7c6450b0b))) (.fork (.fork (.fork (.leaf 0x7b9c0d5)
      (.leaf 0x2fcc6a2d38143010b540e4df52fe89ab)) (.leaf 0x1cf56e35b83)) (.fork (.leaf 0x46ecd81)
      (.leaf 0x20287b01d5842c0c7f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc7d)
      (.leaf 0x69f9a7c4824d65)) (.leaf 0x1d5942c5043)) (.fork (.leaf 0x3bccabd)
      (.leaf 0x2e4fa85ea0d))) (.fork (.fork (.fork (.leaf 0xbf36fc9) (.leaf 0x10b140e4c7d))
      (.leaf 0x1d5569fda19)) (.fork (.leaf 0x7b1cc7d) (.leaf 0xca63270bc5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4cb5329) (.leaf 0x643d0b131f48c522ec143)) (.leaf 0x2b714e2d379)) (.fork
      (.leaf 0x2b7b2c9cb07) (.leaf 0xf443ce8e81))) (.fork (.fork (.fork (.leaf 0x3b7c93f)
      (.leaf 0x1d606fe1b8542ed04340e4c87)) (.leaf 0x201f753dcff)) (.fork (.leaf 0x2b7d37d4dd7)
      (.leaf 0x12133784dd72c24a35)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28d8a34)
      (.leaf 0x62b98ac62a98a6)) (.leaf 0x1a194115035)) (.fork (.fork (.leaf 0xc6f2c1ca2b)
      (.leaf 0xb08)) (.leaf 0x2b7d80ee025))) (.fork (.fork (.fork (.leaf 0x2a10a83aa0ca82aa08)
      (.leaf 0xb36eb69a822a034e010c842c4b112c24145)) (.leaf 0x2a1164c5913)) (.fork
      (.leaf 0x1a9b324cbfb) (.leaf 0x1a9e6a51a8a4664d60)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43410ce) (.leaf 0x6a09a7c4824d652fe892a)) (.leaf 0xae0d213)) (.fork
      (.leaf 0x1ebf2c44ab3) (.leaf 0xef23ba0ede3b50ba7))) (.fork (.fork (.fork (.leaf 0xaff265c8bb)
      (.leaf 0x6a2d38143210c040e4b27)) (.leaf 0x203d7015b97)) (.fork (.leaf 0x1a8b378cd61)
      (.leaf 0x65212f74090d54))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3748dd03738dcc)
      (.leaf 0xae193974320c9127349c1)) (.leaf 0xa7fd0b7)) (.fork (.leaf 0x62c4aa5)
      (.leaf 0xbfa2fc0a2d))) (.fork (.fork (.fork (.leaf 0x1bf1)
      (.leaf 0x2cdd7405cf56e5da8b4e0505940e4b02)) (.leaf 0x202b6a25a2d)) (.fork
      (.leaf 0x2cf33274c7d) (.leaf 0xb3f2cf24e050b4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64ed935) (.leaf 0xa80d90f42c4c7d22e0145)) (.leaf 0x1b8f62ed8a7)) (.fork
      (.leaf 0x42fcc87) (.leaf 0x2b66a7f90b5))) (.fork (.fork (.fork (.leaf 0x139726fc8f7)
      (.leaf 0x138140e40cb)) (.leaf 0x2ce575bdd57)) (.fork (.leaf 0x1bf73d3ced7)
      (.leaf 0xb396b7d484cdf5))))))

/-- A part of `db8_86`. -/
def db8_86_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b3) (.leaf 0x2ce537b4de3))
      (.leaf 0x11b54134ff3)) (.fork (.fork (.leaf 0x2b7b26fc99f) (.leaf 0xb0d))
      (.leaf 0x29ff80b6015))) (.fork (.fork (.fork (.leaf 0x1ec67b11ec27b01ebe)
      (.leaf 0x4e050b131f4b03)) (.leaf 0x1ed564d58bd)) (.fork (.leaf 0x68a4bfb)
      (.leaf 0x43210be42d0ff5)))) (.fork (.fork (.fork (.fork (.leaf 0x40e9038) (.leaf 0x48e4ff2))
      (.leaf 0xa825205)) (.fork (.leaf 0x1d4b2c0caa9) (.leaf 0x1a9c64d13943d70b27))) (.fork (.fork
      (.fork (.leaf 0x2b7f) (.leaf
      (words [0x1b270c99522ec0d7, 0xc93321cbf12c9cb, 0xe3592a4318f53355, 0xda8360307581d446,
      0x2e4]))) (.leaf 0x1e696e65b8f)) (.fork (.leaf 0x1917375cd55) (.leaf 0x64d192a4634d54)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x328cca1) (.leaf 0xbefae5648f123a37f8b2e))
      (.leaf 0x1ebf42c504f)) (.fork (.leaf 0x10d92ce4a49) (.leaf 0x2e4dadeeb71))) (.fork (.fork
      (.fork (.leaf 0x68640cb) (.leaf 0x2a153734afd)) (.leaf 0x1ebd69fda23)) (.fork
      (.leaf 0x8104c93) (.leaf 0x1ab26aa130140c0d60)))) (.fork (.fork (.fork (.fork
      (.leaf 0x628189e) (.leaf
      (words [0x8d31bcb1b28dca2b, 0xd16742c50343ce0c, 0x43d3824e0136f484, 0xe6a31a7865019306,
      0xb69a856a11a80da8, 0xadee]))) (.leaf 0xb97d391)) (.fork (.leaf 0xde131e4b9d)
      (.leaf 0x1d4e7511312411493a))) (.fork (.fork (.fork (.leaf 0x42dc9ad) (.leaf 0x13814301039))
      (.leaf 0x2a0d7585d4b)) (.fork (.leaf 0x10bb3d4ce81) (.leaf 0x2cdbadceb6eadb0b1b2c30b0a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c9cb25) (.leaf 0x806a018805a014))
      (.leaf 0x1b99416503b)) (.fork (.leaf 0xded2c74a37) (.leaf 0x2b89a8869f9))) (.fork (.fork
      (.fork (.leaf 0x2b82ae02b7eadf2b7a)
      (.leaf 0xa831ecc7b21d5b6fe9be26a250ba42c50393224c7d2a900d5)) (.leaf 0x1b8f689da13)) (.fork
      (.leaf 0x702cc91) (.leaf 0x80ea03080991c3)))) (.fork (.fork (.fork (.fork (.leaf 0x4855211)
      (.leaf 0x12093734b9d28d4a2d)) (.leaf 0x1d654e35315)) (.fork (.leaf 0x203b2c9cab7)
      (.leaf 0x80a1ec07561bf042c0c7b))) (.fork (.fork (.fork (.leaf 0xc7126848c5) (.leaf
      (words [0x9569fda226870bfb, 0x9d6a7541cff6e3da, 0xb61ed27b25d7075b, 0xdae0eb73810203a7,
      0x2e4]))) (.leaf 0x2ce5702dbef)) (.fork (.leaf 0x203137b4d87) (.leaf 0x3d10f3a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b58ed43b48ed0) (.leaf 0x3764b0928d49a1))
      (.leaf 0x13014665167)) (.fork (.leaf 0x6864aa9) (.leaf 0x68798b64c591ae3b78aa5))) (.fork
      (.fork (.fork (.leaf 0x75ac0cb)
      (.leaf 0x2ce7810a04075b5cff6a75a8b68d1a3268a9a286881a1e6870c7f)) (.leaf 0x2a156a75a75))
      (.fork (.leaf 0xf5537b4d11) (.leaf 0x6a213803d20b13)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a986a59a946a49a90) (.leaf 0xa81938142c4c7d)) (.leaf 0x1cf762ed8b3)) (.fork
      (.leaf 0x62b4bf1) (.leaf 0xadf2a144e510c732309bc))) (.fork (.fork (.fork
      (.leaf 0x1d6126dc93d) (.leaf 0x29f94dbc997)) (.leaf 0x2a037afdead)) (.fork
      (.leaf 0x1ec93d4cee9) (.leaf 0xa8ace0b2ceca35))))))

/-- A part of `db8_86`. -/
def db8_86_36 : Bank ℕ :=
  .fork db8_86_34 db8_86_35

/-- A part of `db8_86`. -/
def db8_86_37 : Bank ℕ :=
  .fork db8_86_33 db8_86_36

/-- A part of `db8_86`. -/
def db8_86_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23108c2) (.leaf 0x42c4c7c))
      (.leaf 0x2a093d5cf37)) (.fork (.fork (.leaf 0x1ed3270494b) (.leaf 0x9c3))
      (.leaf 0x2b737b25eb9))) (.fork (.fork (.fork (.leaf 0x6fb5be9) (.leaf 0x1e6773fd057))
      (.leaf 0x1d6164b58b3)) (.fork (.leaf 0x632cbf3) (.leaf 0x26f09b226a08eb23308b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d38f4c3d28f48) (.leaf 0x2c18afc28a88b8)) (.leaf 0x75851b1))
      (.fork (.leaf 0x6a6cb25) (.leaf 0x69d190c4db12043cd0aff))) (.fork (.fork (.fork
      (.leaf 0x1ecd05140d7) (.leaf 0xbf3eb86324c9c3)) (.leaf 0x2ce56a75a89)) (.fork
      (.leaf 0x10d13804d1b) (.leaf 0x7ae1d506fa0c71))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31f4c79) (.leaf 0xbf3afccbf22fc6)) (.leaf 0x750d043)) (.fork (.leaf 0x3ba4ab1)
      (.leaf 0x2cfba8aea03))) (.fork (.fork (.fork (.leaf 0x2fc4bf0afc0befafbc)
      (.leaf 0x1a8942c503931f4b11)) (.leaf 0x1d0168b5a1b)) (.fork (.leaf 0x75ccc91)
      (.leaf 0xbefae56b3b923d37f8b2e)))) (.fork (.fork (.fork (.fork (.leaf 0x4c55313)
      (.leaf 0x10ba42c4b1326548c522ec143)) (.leaf 0x2a0d4e3536f)) (.fork (.leaf 0x2b712c74b07)
      (.leaf 0xdd63730d192e708cc))) (.fork (.fork (.fork (.leaf 0xdf526f48cd)
      (.leaf 0xa83538643250b740e4c87050c0cb)) (.leaf 0x1ed375bdcf5)) (.fork (.leaf 0x2b6b378cdd9)
      (.leaf 0x13964e5138c4e29165)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27349c9)
      (.leaf 0x10b13d24de1)) (.leaf 0x193b432d02b)) (.fork (.fork (.leaf 0xb9d28d4a2b)
      (.leaf 0x2cdb)) (.leaf 0x2b7380c6025))) (.fork (.fork (.fork (.leaf 0xa7e29f6)
      (.leaf 0xb93d0b1410d03931f40cb)) (.leaf 0x29ff648d913)) (.fork (.leaf 0x1a973224bfb)
      (.leaf 0x1a9c6a49a88465cd5e)))) (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4)
      (.leaf 0xada138042d90b431e09a8)) (.leaf 0xadc5215)) (.fork (.leaf 0x1eb32c0cab3)
      (.leaf 0xabc2ac8aa82a78a2b))) (.fork (.fork (.fork (.leaf 0xa3523348b9)
      (.leaf 0x2e4f80e203675a1d667001bfe43010be40e40cd)) (.leaf 0x20336fedb97)) (.fork
      (.leaf 0x1a77373cd61) (.leaf 0x2fbeb95923937f8b2e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35e0d7635d0d72) (.leaf 0x2b864e3138a4320c9127349c1)) (.leaf 0x203b4325059)) (.fork
      (.leaf 0x629ca99) (.leaf 0x2e4fb39ecdd))) (.fork (.fork (.fork (.leaf 0x6e0c0cb)
      (.leaf 0xb9359284318d54324cbf1050c0d7)) (.leaf 0x201569d5a2f)) (.fork (.leaf 0x2b71321cc71)
      (.leaf 0x2b90ae193773758b06)))) (.fork (.fork (.fork (.fork (.leaf 0x64c592b)
      (.leaf 0xb376a0242c4c7a28ac8cd22ec145)) (.leaf 0x1b8562c58a7)) (.fork (.leaf 0x40d4bfb)
      (.leaf 0xadaaa024e090b131e89aa))) (.fork (.fork (.fork (.leaf 0x138126a48f5)
      (.leaf 0x740538140e40cb)) (.leaf 0x2cdb758dd59)) (.fork (.leaf 0x1a753cd4ec7)
      (.leaf 0xa85939643210c03220c8626e09b6))))))

/-- A part of `db8_86`. -/
def db8_86_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab)
      (.leaf 0xb376b80adeab69a825a9464b138042c4f4e292ca37)) (.leaf 0x2cf53db4f4f)) (.fork (.fork
      (.leaf 0x2b6b26ac9a1) (.leaf 0x9ad)) (.leaf 0x2e4d7b5dec9))) (.fork (.fork (.fork
      (.leaf 0x79a1e66) (.leaf 0x7af920942c5059410d03931f4a35)) (.leaf 0x1ecd64b58bf)) (.fork
      (.leaf 0x687cbfb) (.leaf 0xf5e3d50f4a3a34d10)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40ad027) (.leaf 0x1211)) (.leaf 0xa815209)) (.fork (.leaf 0x1c072c9ca9b)
      (.leaf 0x1a9864c13903d60b1d))) (.fork (.fork (.fork (.leaf 0x2a1f) (.leaf
      (words [0x2728d49c326dc99f, 0xcc93321cc652fc4b, 0x3190c04115039356, 0xb4e693914e0923a4,
      0xa1ca8369ff73d5a8, 0x2cddae0eb73a8a2]))) (.leaf 0x1d656ff5b85)) (.fork (.leaf 0x18bb35f4d5b)
      (.leaf 0xae190cf32589c6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc91)
      (.leaf 0x274c8f723308b8)) (.leaf 0x1d6b432d045)) (.fork (.leaf 0x10bd2c74a4b)
      (.leaf 0x2ce5adeeb6d))) (.fork (.fork (.fork (.leaf 0x64ac143) (.leaf 0x4e2d381))
      (.leaf 0x1e6768bda25)) (.fork (.leaf 0x80dcc89) (.leaf 0x194a65012f74098d56)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e693984e59394) (.leaf 0xa825aa36a21a8440d0d5e2ff09c3))
      (.leaf 0xb3f5387)) (.fork (.leaf 0xdcd3194b9d) (.leaf 0x1a8269e10312fe892a))) (.fork (.fork
      (.fork (.leaf 0x3d8c9c1) (.leaf 0x2ce7adeea15a836a04a7f9d6a4e18c8731fc9b7050c0cd))
      (.leaf 0x29ff757dd49)) (.fork (.leaf 0x10453b74e83) (.leaf 0x2c30b02)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c34b09) (.leaf 0x6a89aa06a71a9a))
      (.leaf 0x1b85411503b)) (.fork (.fork (.leaf 0xdd92c24a37) (.leaf 0x0))
      (.leaf 0x2b69a7fe9f9))) (.fork (.fork (.fork (.leaf 0xadbeb6b)
      (.leaf 0x7af9b8548250b140e4c7d)) (.leaf 0x2e4d64d592b)) (.fork (.leaf 0x6ffcc89)
      (.leaf 0x7b49ec87af91b9)))) (.fork (.fork (.fork (.fork (.leaf 0x482d209)
      (.leaf 0x64719122fc4922)) (.leaf 0x1be94de530b)) (.fork (.leaf 0x20312c74ab7)
      (.leaf 0x20247af1d546fb0c6f))) (.fork (.fork (.fork (.leaf 0xbc723dc8c5)
      (.leaf 0x138143210c040e40cb)) (.leaf 0x2b897035bed)) (.fork (.leaf 0x1ec937b4d81)
      (.leaf 0x10ca43010b6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a30e8a)
      (.leaf 0x192b4e30f54)) (.leaf 0xaded0c7)) (.fork (.leaf 0x64f4b2f)
      (.leaf 0x68518ac4c311a43b50a9b))) (.fork (.fork (.fork (.leaf 0x1d6105140cb)
      (.leaf 0x2ce7a85ea0780b1e677571d566fd1b853244bf12c0c0cb)) (.leaf 0x2a0b6a4da75)) (.fork
      (.leaf 0xf353734d0f) (.leaf 0x1a744db12043cd0aff)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a8e6a31a8a6a21a86) (.leaf 0x2e4db376b74adad381484d0b131f48b9))
      (.leaf 0x1bfd64b58ab)) (.fork (.leaf 0x138b320cbc5) (.leaf 0xadd2a0c4e310c132109b4))) (.fork
      (.fork (.fork (.leaf 0x1bf926dc937) (.leaf 0x10b732189c0)) (.leaf 0x20317b25e67)) (.fork
      (.leaf 0x1ebf3d24ee9) (.leaf 0xa3528ac8b9))))))

/-- A part of `db8_86`. -/
def db8_86_40 : Bank ℕ :=
  .fork db8_86_38 db8_86_39

/-- A part of `db8_86`. -/
def db8_86_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944)
      (.leaf 0x1a8942c4bf12c449ad)) (.leaf 0x2b7b3d74f45)) (.fork (.fork (.leaf 0x203b2704955)
      (.leaf 0x120f)) (.leaf 0x2cdb7b2dec1))) (.fork (.fork (.fork (.leaf 0x752dd47)
      (.leaf 0x190f410cc7d)) (.leaf 0x1ead643d8bb)) (.fork (.leaf 0x1931321cbf1)
      (.leaf 0x3240c8631f0bbb)))) (.fork (.fork (.fork (.fork (.leaf 0x3d8cf5d)
      (.leaf 0x2e748cf23148bb)) (.leaf 0x80c51bf)) (.fork (.leaf 0x1be32c0ca9f)
      (.leaf 0x1a8864813803d20b13))) (.fork (.fork (.fork (.leaf 0x80c4143) (.leaf 0x10bd3d54ded))
      (.leaf 0x1d576fbdb83)) (.fork (.leaf 0x484cddd) (.leaf 0x2b684e010b131e09a8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x321cc85) (.leaf 0xdd72c30b0a28d48cd))
      (.leaf 0x1d614305043)) (.fork (.leaf 0x10392a64a49) (.leaf 0x2fc9a8a6a15))) (.fork (.fork
      (.fork (.leaf 0x62c40cd) (.leaf 0x40e4c7d)) (.leaf 0x1d576a25a1d)) (.fork (.leaf 0x7b44c87)
      (.leaf 0xf763db0e97)))) (.fork (.fork (.fork (.fork (.leaf 0x4e193844e09380)
      (.leaf 0x42c4c7d2e7cb082c0c9a123dc143)) (.leaf 0x2b7d4e55377)) (.fork (.leaf 0x2cdd2c74b13)
      (.leaf 0x12124820ff5))) (.fork (.fork (.fork (.leaf 0x3bcc953)
      (.leaf 0x2a0780ae01a7ac9d58740590f631d8ba31fcbf1)) (.leaf 0x20317595cff)) (.fork
      (.leaf 0x2ce737dcde3) (.leaf 0xada138043249af)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ac8ab02ab8aac) (.leaf 0x6499924648991e)) (.leaf 0x69e5035)) (.fork (.fork
      (.leaf 0xc852c74a2d) (.leaf 0xc8d)) (.leaf 0x2cdd80c602f))) (.fork (.fork (.fork
      (.leaf 0xa86ea15) (.leaf 0x2e4db376a08a80d38042c4de331f4145)) (.leaf 0x2b6b648d919)) (.fork
      (.leaf 0x1aa3324cbfd) (.leaf 0x7009bf86fb91a5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4661196) (.leaf 0xa7e4c67267c997)) (.leaf 0xb995247)) (.fork (.leaf 0x1ec92c6cab3)
      (.leaf 0x18c462e98b06298bf1))) (.fork (.fork (.fork (.leaf 0xb1d26d48bb)
      (.leaf 0x1eb87541be8)) (.leaf 0x2a0d6fe5be3)) (.fork (.leaf 0x1d4b374cd79)
      (.leaf 0x813932b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3774dd7) (.leaf 0xae21209))
      (.leaf 0xa8250c1)) (.fork (.leaf 0x62ecab3) (.leaf 0xd643568a35))) (.fork (.fork (.fork
      (.leaf 0x1c17) (.leaf 0x2ce76a75a8b3244c7f2fec0cb)) (.leaf 0x203b6a75a2d)) (.fork
      (.leaf 0x2e5d3274c89) (.leaf 0xbf32fc24e5d0c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a166851a126841a0e) (.leaf 0xb37590f42c4c7d22e0145)) (.leaf 0x1b9963258ab)) (.fork
      (.leaf 0x4324c93) (.leaf 0xadd2a0c4e310bb32109b4))) (.fork (.fork (.fork
      (.leaf 0x1a8f26b492b) (.leaf
      (words [0xd63774d5b2fc4b0d, 0x18ba62c13903bd0e, 0xb21d697551d506a6, 0x9adae0247b99ed27,
      0x2b8]))) (.leaf 0x2ce775add5f)) (.fork (.leaf 0x1d553d14ee1)
      (.leaf 0x4e34deb3220c862c6ca3726e09b6))))))

/-- A part of `db8_86`. -/
def db8_86_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b7) (.leaf 0xb976a2a32249b9))
      (.leaf 0x4e450bf)) (.fork (.fork (.leaf 0x2cfd275c9ad) (.leaf 0xdd2)) (.leaf 0x2a0d80c601b)))
      (.fork (.fork (.fork (.leaf 0x7b5ded5) (.leaf
      (words [0x132a98aa22a70a98, 0x8f4b3224c7d2c6cb, 0x8a1a266859a1442e, 0xa6e65a956a25a2a6,
      0xd627561d5673ddbf, 0x7af9]))) (.leaf 0x203164b58c7)) (.fork (.leaf 0x68ccbfb)
      (.leaf 0x4e693904e19165)))) (.fork (.fork (.fork (.fork (.leaf 0x42d90b442c90b0)
      (.leaf 0x29f94dbcc67)) (.leaf 0xa82520b)) (.fork (.leaf 0x1d5b2c4caa5)
      (.leaf 0x1aa865012383da0b2f))) (.fork (.fork (.fork (.leaf 0x2cf7) (.leaf 0x104340e40cd))
      (.leaf 0x1ec96fe5b8f)) (.fork (.leaf 0x1a1935d4d65) (.leaf 0x1bf86fb91a5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3468d18) (.leaf 0xa85939643290c832389be))
      (.leaf 0x1ed3432504f)) (.fork (.leaf 0x470cabb) (.leaf 0x2e4dadeeb75))) (.fork (.fork (.fork
      (.leaf 0x1a31) (.leaf 0xbf0eb83a894f683d98f63)) (.leaf 0x1ec36a2da27)) (.fork
      (.leaf 0x29f931c4c67) (.leaf 0x205481293293628aba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18cc63298c863198c4) (.leaf
      (words [0x383210a3723148b9, 0xd0c142f90b140d0f, 0x4a990f4e09380484, 0xc69e194365019306,
      0xa15a846a036a39a8, 0xb376b7bada6]))) (.leaf 0xbf1d39b)) (.fork (.leaf 0xdf7323cb9f)
      (.leaf 0x1eb67ab131c413c944))) (.fork (.fork (.fork (.leaf 0x43249c1) (.leaf
      (words [0x433550c9132249b9, 0xd8a74e350bc41650, 0x5a9d467405bec62f, 0xf80d20298069ecc7,
      0xce7b36eb7dade69f, 0x2]))) (.leaf 0x2b697565d4f)) (.fork (.leaf 0x11673a5ce8d)
      (.leaf 0xa8aaa203738afe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ea0ba6)
      (.leaf 0xa81aa04a80a9fe)) (.leaf 0x1bf942f5039)) (.fork (.leaf 0xe092ce4a35)
      (.leaf 0x2cdda82e9ff))) (.fork (.fork (.fork (.leaf 0xb372cda) (.leaf 0x1ebe6e150b140e4c7d))
      (.leaf 0x1bf36a2da13)) (.fork (.leaf 0x757cc7d) (.leaf 0xadeab70ad99213)))) (.fork (.fork
      (.fork (.fork (.leaf 0x48f5237) (.leaf 0x2b6aa80938242d90b431e89aa)) (.leaf 0x20314e45329))
      (.fork (.leaf 0x2a092c74afd) (.leaf 0x80c9eca7589bfa42e8c89))) (.fork (.fork (.fork
      (.leaf 0xc8d26f48c3) (.leaf
      (words [0x65321cc7f2c0c9b7, 0xd1b83d8cf4f374cd, 0xa4da8b68d1a32482, 0x87589d607561d016,
      0xcdda836a0780c1ec, 0x2]))) (.leaf 0x1e6773fdcf5)) (.fork (.leaf 0x29ff3784dcf)
      (.leaf 0xc903218c7c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba8ee83b98ee4)
      (.leaf 0x3734c652c08b0028d48c5)) (.leaf 0x1b9947051a3)) (.fork (.leaf 0x68b4ab7)
      (.leaf 0x68a18c04c811b83ba0aaf))) (.fork (.fork (.fork (.leaf 0x7ab40d5)
      (.leaf 0x2ce76a69a8b3244c7f2fec0cd)) (.leaf 0x2b696a25a7f)) (.fork (.leaf 0x104d35f4d19)
      (.leaf 0x6a992363d98b31)))) (.fork (.fork (.fork (.fork (.leaf 0x1aa26a81a9e6a71a9a)
      (.leaf 0xb95acecb3753824e0120942c502e31f4bfb)) (.leaf 0x1d01631d8b1)) (.fork
      (.leaf 0x62dcbf1) (.leaf 0xadf2a144e510cb32309bc))) (.fork (.fork (.fork
      (.leaf 0x1d6b2704941) (.leaf 0x4e1d380)) (.leaf 0x2a077b1deb3)) (.fork (.leaf 0x20293d24eef)
      (.leaf 0x2b83a824f583d58f4e))))))

/-- A part of `db8_86`. -/
def db8_86_43 : Bank ℕ :=
  .fork db8_86_41 db8_86_42

/-- A part of `db8_86`. -/
def db8_86_44 : Bank ℕ :=
  .fork db8_86_40 db8_86_43

/-- A part of `db8_86`. -/
def db8_86_45 : Bank ℕ :=
  .fork db8_86_37 db8_86_44

/-- A part of `db8_86`. -/
def db8_86_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22e88b8) (.leaf 0x42c49c1))
      (.leaf 0x29ff3d2cf3b)) (.fork (.fork (.leaf 0x1ed32704945) (.leaf 0x10cb))
      (.leaf 0x2a297b9deb3))) (.fork (.fork (.fork (.leaf 0x6e61b96) (.leaf 0x6e3d90f31f40cb))
      (.leaf 0x1d5b648d8b5)) (.fork (.leaf 0x632cbf1) (.leaf 0x2b92a8a90d932889d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d10f423d00f3e) (.leaf 0x9a123dc8c5)) (.leaf 0x75851ab)) (.fork
      (.leaf 0x6a44b1b) (.leaf 0x68c18c84ca11c03bc0abd))) (.fork (.fork (.fork
      (.leaf 0x1ecb050c0d5) (.leaf
      (words [0x4540e4b2726b09a8, 0x938143210c742d10, 0xa39a8a64d539b4e5, 0x275c1d5c7559bf46,
      0x4080b1ec47af9d7, 0x2a17a8129fe810a]))) (.leaf 0x2b916ac5a7f)) (.fork (.leaf 0x10c737dcd1b)
      (.leaf 0x8051eac7510c67))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31c0c6e)
      (.leaf 0xb3facfcb3eacf8)) (.leaf 0x1cff415d043)) (.fork (.leaf 0x3b7caa9)
      (.leaf 0x2cf5a88e9ff))) (.fork (.fork (.fork (.leaf 0xb976e57)
      (.leaf 0x6fbda8942c503931f4ab8)) (.leaf 0x1cff68b5a19)) (.fork (.leaf 0x75c4c91)
      (.leaf 0xbefae56b3b923937f8b2e)))) (.fork (.fork (.fork (.fork (.leaf 0x4c012fe)
      (.leaf 0x10b12c00a4b26548c522ec143)) (.leaf 0x2a0b4e2d36d)) (.fork (.leaf 0x2b692c44b07)
      (.leaf 0xb062bf0a4b28a88b8))) (.fork (.fork (.fork (.leaf 0xdeb26cc8cd) (.leaf
      (words [0x872fecb0326dc0cb, 0xda9569d51b83d3cc, 0x589d607571d5673d, 0x9a836a0780c1ec87,
      0xb376a2]))) (.leaf 0x1ecb758dcf5)) (.fork (.leaf 0x2a2b382cdcf) (.leaf 0xb93cded))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9c1) (.leaf 0x1aa840c0d60))
      (.leaf 0x192742dd02b)) (.fork (.fork (.leaf 0x2fcd275c9c1) (.leaf 0x2b68))
      (.leaf 0x2b6980a601f))) (.fork (.fork (.fork (.leaf 0x203880da03480ca030) (.leaf
      (words [0x7d2c6cb032ae0a4b, 0x10ba410d0393224c, 0xa55a8969dda26686, 0x27581d586fe9bf86,
      0xa11a80debe799dd6, 0xb376]))) (.leaf 0x2a03648d90f)) (.fork (.leaf 0x1a913224bfb)
      (.leaf 0x193464a9920463cd54)))) (.fork (.fork (.fork (.fork (.leaf 0x43050bd)
      (.leaf 0x28b48cd230c8b9)) (.leaf 0xaddd213)) (.fork (.leaf 0x1d6b2c9caa9)
      (.leaf 0x1ab265292423dc8b3b))) (.fork (.fork (.fork (.leaf 0xa2b230c8b9) (.leaf
      (words [0x272c6ca35230c0cb, 0x504f356cc872fc4b, 0xe2936d43010b5416, 0xda835cff6a499354,
      0x2e4]))) (.leaf 0x202b6fcdb99)) (.fork (.leaf 0x1a2d3624d65)
      (.leaf 0x2b74ada92153760b08))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d61)
      (.leaf 0x2a146a65a854e5920943290c832449c1)) (.leaf 0x203542f5059)) (.fork (.leaf 0x4c34a9d)
      (.leaf 0x2fc9ae46b7d))) (.fork (.fork (.fork (.leaf 0x1a9f) (.leaf 0xb93d0be410d039321c0d7))
      (.leaf 0x201b69d5a2d)) (.fork (.leaf 0x2b713224c6f) (.leaf 0x2a2aa88136f3738afe)))) (.fork
      (.fork (.fork (.fork (.leaf 0x193064b992c64a9928) (.leaf 0xb936cdd42c4a37))
      (.leaf 0x1ab1652589f)) (.fork (.leaf 0x40ccbfb) (.leaf 0xa7e137831c09a0))) (.fork (.fork
      (.fork (.leaf 0x1377267c8f5) (.leaf
      (words [0x9131f8bf127049b9, 0x90bc4165043356cc, 0x8618ba62c138d46b, 0x87511d016e5da986,
      0xeb27aa9e6775a9d5, 0x5e9ff80d201a7b31, 0xb36eb7dade6b6ba8]))) (.leaf 0x2b8375cdd55)) (.fork
      (.leaf 0x13793d04e97) (.leaf 0x193464a8d54))))))

/-- A part of `db8_86`. -/
def db8_86_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49a9)
      (.leaf 0x2b70a832a0a64b192a643921331f8bf1)) (.leaf 0x2ce53d74f49)) (.fork (.fork
      (.leaf 0x2a0b26cc995) (.leaf 0x120a)) (.leaf 0x2ce57b6debf))) (.fork (.fork (.fork
      (.leaf 0x1d687599d647589d60) (.leaf 0x1ebe48250b1416504340e4c7d28d48b8))
      (.leaf 0x1ec964b58bb)) (.fork (.leaf 0x685cbfb) (.leaf 0x3d88f583d38e8b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40a90284099024) (.leaf 0x4ddcc6f267c8f7)) (.leaf 0xa7fd205)) (.fork
      (.leaf 0x1bef2c4ca9f) (.leaf 0x1a9264a938a3d48b1d))) (.fork (.fork (.fork (.leaf 0xa82c143)
      (.leaf
      (words [0xf12c9ca3526dc99f, 0x4d5b324cc873194b, 0xe0923a43190c040e, 0xb64d58b062993914,
      0xd6e73d5bf86e5da8, 0xcea28a872a0da7fd, 0x2b83ad]))) (.leaf 0x1d616ff5b83)) (.fork
      (.leaf 0x18b135d4d5b) (.leaf 0xade90c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3244c8f) (.leaf 0x1a884e00f48)) (.leaf 0x1d6b4315045)) (.fork (.leaf 0x10b12c44a49)
      (.leaf 0x2ce7adeeb69))) (.fork (.fork (.fork (.leaf 0x1915) (.leaf 0xa825386))
      (.leaf 0x1d6d6a75a1b)) (.fork (.leaf 0x80c4c89) (.leaf 0x194a65012f54098d56)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e4538b) (.leaf 0x42c4c7d2f1cb0c23348c322ec143)) (.leaf 0xb3b5387))
      (.fork (.leaf 0x31332cecb31) (.leaf 0x1a8269e102f2fe892a))) (.fork (.fork (.fork
      (.leaf 0x3d649b7) (.leaf 0x2ce7adeea0780e20307b1dec075a1be26a2da2262c138646b8ed631fcbfb))
      (.leaf 0x203b75b5d01)) (.fork (.leaf 0xff33a2ce81) (.leaf 0x2a2a32889d2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c30b0a2c20b06) (.leaf 0x6a11a8269f9a7c))
      (.leaf 0x1aa3432d035)) (.fork (.fork (.leaf 0xdcd2bf4a35) (.leaf 0x8f6))
      (.leaf 0x2fcd8156043))) (.fork (.fork (.fork (.leaf 0xadaeb69)
      (.leaf 0x204380a5ed762c18a648250b14164f493bc8c7d)) (.leaf 0x2cdd64b5923)) (.fork
      (.leaf 0x6fdcc7d) (.leaf 0x7b51eca7b011b735f0aac)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4825205) (.leaf 0x6ab194448f0f6c)) (.leaf 0x190f4dbd2f7)) (.fork
      (.leaf 0x20292c44ab7) (.leaf 0x201a7ac9d4a6f88c67))) (.fork (.fork (.fork
      (.leaf 0xbbd23b48c5) (.leaf 0xb936b73a856a0da7fda946a29382321cb1d)) (.leaf 0x2b736fe5bed))
      (.fork (.leaf 0x1ebd3774d83) (.leaf 0x2fc04e6d0c637d8b26))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3828e08) (.leaf 0xb936a17a834dcf)) (.leaf 0xaddd0c1)) (.fork
      (.leaf 0x64a4b1b) (.leaf 0x103440a8a4b))) (.fork (.fork (.fork (.leaf 0x75640cb)
      (.leaf 0xb39ea17a81dd5c7559d016fd1b85643cc912fc40cb)) (.leaf 0x29ff6a2da7b)) (.fork
      (.leaf 0xe813464d0f) (.leaf 0x68b0abb)))) (.fork (.fork (.fork (.fork (.leaf 0x6a15a7d)
      (.leaf 0x2a03643d0b131f4145)) (.leaf 0x1bfb64b58a7)) (.fork (.leaf 0x137931c4bc7)
      (.leaf 0xadd2a0c4e310bf32109b4))) (.fork (.fork (.fork (.leaf 0x1bf926dc931)
      (.leaf 0x4e35380)) (.leaf 0x20297afde69)) (.fork (.leaf 0x1d733d8cee1)
      (.leaf 0x6a71a926a20d5e))))))

/-- A part of `db8_86`. -/
def db8_86_48 : Bank ℕ :=
  .fork db8_86_46 db8_86_47

/-- A part of `db8_86`. -/
def db8_86_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x2b69a80da89648d0cb42c50353d38b11)) (.leaf 0x2b733d4cf3f)) (.fork (.fork
      (.leaf 0x203b270494f) (.leaf 0xc86)) (.leaf 0x2cdd7b2debf))) (.fork (.fork (.fork
      (.leaf 0x1d4a7521d467511d42) (.leaf 0x190f42c4c7d)) (.leaf 0x1d6b64d58b5)) (.fork
      (.leaf 0x192f321cbf1) (.leaf 0x27009b626b08ed)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d64f55) (.leaf 0x29f74db4c65)) (.leaf 0x7b251bb)) (.fork (.leaf 0x1b972adca99)
      (.leaf 0x1a8a64893823d28b11))) (.fork (.fork (.fork (.leaf 0x2021) (.leaf
      (words [0x8731c4bf12c9cb1b, 0x58ba62c90b5356cc, 0x581cff73dd93564b, 0x3adce0347b59d6f7,
      0x2b8]))) (.leaf 0x1cff6e5db83)) (.fork (.leaf 0x4824dd3) (.leaf 0x1ed675b9c064318c93)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x321cc83) (.leaf 0x2cf4b3c1387))
      (.leaf 0x1d5b42cd045)) (.fork (.leaf 0x3ce4b03) (.leaf 0x2e63a8aea0d))) (.fork (.fork (.fork
      (.leaf 0xc4cb130) (.leaf 0x1ebe40e4c7d)) (.leaf 0x1d5b6a25a19)) (.fork (.leaf 0x7b3cc87)
      (.leaf 0xca63270bc7)))) (.fork (.fork (.fork (.fork (.leaf 0x4dbd36d) (.leaf 0x102b356cb0d))
      (.leaf 0x2b7b4e5d377)) (.fork (.leaf 0x2b7b2c94b09) (.leaf 0x12124820ff3))) (.fork (.fork
      (.fork (.leaf 0x3ba4949) (.leaf 0x8069eb27405b85643d8c962e18b662c8b032abca98))
      (.leaf 0x202b756dd01)) (.fork (.leaf 0x2cdd37b4de3) (.leaf 0x9c226e09ae)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a78a9c2a68a98) (.leaf 0x6449910643990a))
      (.leaf 0x1a25413502f)) (.fork (.fork (.leaf 0xc792c44a2b) (.leaf 0xb26))
      (.leaf 0x2cdb80ce029))) (.fork (.fork (.fork (.leaf 0x2a1aa862a16a852a12)
      (.leaf 0x2e4db376b73a822a034ddd0b13770dda31f4b112c30b0a)) (.leaf 0x2a21650590f)) (.fork
      (.leaf 0x1aa1324cbfb) (.leaf 0x7029c006fd91a135b8a9e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4599164) (.leaf 0x40acd5b3558b0d)) (.leaf 0xae05215)) (.fork (.leaf 0x1ecb2c6caad)
      (.leaf 0xef23ba0ede3b50ba9))) (.fork (.fork (.fork (.leaf 0xb0926848bb)
      (.leaf 0x4e050c042d50393550bf12c940cb)) (.leaf 0x2a036fbdbe3)) (.fork (.leaf 0x1bef378cd6d)
      (.leaf 0x6aa130140c0d60))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x374cdcf)
      (.leaf 0x2a15a7f92094320c91275c9c1)) (.leaf 0xa8250bb)) (.fork (.leaf 0x62ecaad)
      (.leaf 0x3578d543438a35))) (.fork (.fork (.fork (.leaf 0x6fec143)
      (.leaf 0x1d6a431504340e4c91)) (.leaf 0x20336a55a2d)) (.fork (.leaf 0x2cfd329cc7d)
      (.leaf 0xbf32fc24e550c8)))) (.fork (.fork (.fork (.fork (.leaf 0x1944650994064f993c)
      (.leaf 0xbf0afc0adf538131f49cd270c9ad)) (.leaf 0x1b9763258a7)) (.fork (.leaf 0x4304c87)
      (.leaf 0xadaaa024e090b731e89aa))) (.fork (.fork (.fork (.leaf 0x193126e4923)
      (.leaf 0xae26b6b80e60247b99ed27b21d547541a9862e98b04e40ee03774d5b2fc4b0d))
      (.leaf 0x2ce775add59)) (.fork (.leaf 0x1cf73b9cedd)
      (.leaf 0xbf32fc2b3950c842d0df52c9c9b826b09a8))))))

/-- A part of `db8_86`. -/
def db8_86_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b5)
      (.leaf 0x6a3938042c4bf12c449ad)) (.leaf 0x4e1d0b5)) (.fork (.fork (.leaf 0x2cf327349ad)
      (.leaf 0x9b6)) (.leaf 0x29ff80a6019))) (.fork (.fork (.fork (.leaf 0x1ed07b39ecc7b29ec8)
      (.leaf
      (words [0x132a98aa22a70a98, 0x8f4b3224c7d2c6cb, 0xa25a3468c98ba42e, 0x67405bfa6e3da956,
      0x7af9d627561d5]))) (.leaf 0x2017643d8c9)) (.fork (.leaf 0x688cbfd)
      (.leaf 0x4e5138a4e01165)))) (.fork (.fork (.fork (.fork (.leaf 0x413904c)
      (.leaf 0x650102b3558d54)) (.leaf 0xa83d209)) (.fork (.leaf 0x1d552c34aa9)
      (.leaf 0x1aa264e939a3d88b27))) (.fork (.fork (.fork (.leaf 0xb36c143)
      (.leaf 0xa8a2a15a835a8b4e3138143010b540e4b2726540cb)) (.leaf 0x1ec16fbdb8f)) (.fork
      (.leaf 0x193537d4d55) (.leaf 0x6a51a8a465cd60))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3440d0e) (.leaf 0x9bc26c89a823308b8)) (.leaf 0x1ecb42ed04d)) (.fork
      (.leaf 0x46bcaa7) (.leaf 0x2e4dadf6b73))) (.fork (.fork (.fork (.leaf 0x688c0d5)
      (.leaf 0xa8293814824c89)) (.leaf 0x1ec36a25a23)) (.fork (.leaf 0x812cc9d)
      (.leaf 0x1d7e75d1317)))) (.fork (.fork (.fork (.fork (.leaf 0x18b862d98b462c98b0)
      (.leaf 0x9be26d09aa23388ba)) (.leaf 0xbf0d39b)) (.fork (.leaf 0xded3214b9f)
      (.leaf 0x1d5475293184114940))) (.fork (.fork (.fork (.leaf 0x42fc9b9) (.leaf 0x201b43040cb))
      (.leaf 0x2a1775add45)) (.fork (.leaf 0x10c73d7ce83) (.leaf 0x2a283730afc)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ce8b38) (.leaf 0x80ba02c80aa028))
      (.leaf 0x1bef42c503b)) (.fork (.leaf 0xdf72c9ca37) (.leaf 0x2cdba8369ff))) (.fork (.fork
      (.fork (.leaf 0xae0eb7d) (.leaf 0x2cdd7af9e69756d0b140e4c7d)) (.leaf 0x1b9968b5a11)) (.fork
      (.leaf 0x7574c7d) (.leaf 0xa852a0aa80120b3730afc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48f123a48e1236) (.leaf 0xbf0939a491d0c8)) (.leaf 0x1ebf4e1d31d)) (.fork
      (.leaf 0x29ff2c44aff) (.leaf 0x80a1ec07561bf042c0c7f))) (.fork (.fork (.fork
      (.leaf 0xc8326cc8c3) (.leaf 0x2e4dae0eb7348250c6324cc87050c0cd)) (.leaf 0x2e4d701dbf9))
      (.fork (.leaf 0x203137b4d8d) (.leaf 0xf623d60f4e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b80ede3b70eda) (.leaf 0x4e0cc7b26ac8f5)) (.leaf 0x1aa748dd197)) (.fork
      (.leaf 0x688caaf) (.leaf 0x68718b44c511ac3b70aa9))) (.fork (.fork (.fork (.leaf 0x75fc0cb)
      (.leaf 0x2ce7810a04075c9d706a75a8b68d1a3268a9a286881a1e31fc0cd)) (.leaf 0x2a216aa5a77))
      (.fork (.leaf 0xf693804d11) (.leaf 0x64d93963d78b27)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a65a93) (.leaf 0x1a18416504f40bcbfb)) (.leaf 0x1cf762fd8b5)) (.fork
      (.leaf 0x629cbf3) (.leaf 0xae0aa1a4e690c732489c2))) (.fork (.fork (.fork
      (.leaf 0x1d6b270493b) (.leaf 0x138043210b7)) (.leaf 0x29ff7b05eb1)) (.fork
      (.leaf 0x1edb3d8ceeb) (.leaf 0xdff2ceca35))))))

/-- A part of `db8_86`. -/
def db8_86_51 : Bank ℕ :=
  .fork db8_86_49 db8_86_50

/-- A part of `db8_86`. -/
def db8_86_52 : Bank ℕ :=
  .fork db8_86_48 db8_86_51

/-- A part of `db8_86`. -/
def db8_86_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x233c8cd) (.leaf 0x2b7a6a29a856438b03))
      (.leaf 0x2a093d4cf3b)) (.fork (.fork (.leaf 0x203126dc94f) (.leaf 0xc93))
      (.leaf 0x2b797b45ebd))) (.fork (.fork (.fork (.leaf 0x1c006ff9bfc6fe9bf8)
      (.leaf 0x190f31f40cb)) (.leaf 0x1d6564b58b5)) (.fork (.leaf 0x192731f4bf1)
      (.leaf 0x27009b626b08eb)))) (.fork (.fork (.fork (.fork (.leaf 0x3d60f563d50f52)
      (.leaf 0x1aa669f120940b8d65)) (.leaf 0x1e6947051b7)) (.fork (.leaf 0x1b832a8ca99)
      (.leaf 0x1a726428b01))) (.fork (.fork (.fork (.leaf 0x7b5c0d7)
      (.leaf 0x1a9a6a2d38a43010b5321cbfb)) (.leaf 0x2e4d6a6da99)) (.fork (.leaf 0x10db382cd1b)
      (.leaf 0x20287b01d5842c0c7b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f4c7b)
      (.leaf 0x1033)) (.leaf 0x1d5742cd043)) (.fork (.leaf 0x3bacab1) (.leaf 0x2e4fa856a09)))
      (.fork (.fork (.fork (.leaf 0xbf16fc3) (.leaf 0x2cdd378cb13)) (.leaf 0x1d4b69d5a19)) (.fork
      (.leaf 0x7b14c7d) (.leaf 0x9d027188f723308b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c8d31f) (.leaf 0x192231f4bf1)) (.leaf 0xa87536d)) (.fork (.leaf 0x2b712c6cb09)
      (.leaf 0xdd63730d1b2e708cc))) (.fork (.fork (.fork (.leaf 0xe0b274c8cf)
      (.leaf 0x2ae8ab02a98a9c)) (.leaf 0x1ed375b5cf7)) (.fork (.leaf 0x2b7337acdd7)
      (.leaf 0x2fccbf0938c4e290c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d3)
      (.leaf 0x6a290b140bca4b)) (.leaf 0x1a19411502f)) (.fork (.fork (.leaf 0xc652bf4a2b)
      (.leaf 0x2cdc)) (.leaf 0x2b7d80ee023))) (.fork (.fork (.fork (.leaf 0xa816a03)
      (.leaf 0x1e69410d039)) (.leaf 0x2a0d64b590f)) (.fork (.leaf 0x1a91321cbfd)
      (.leaf 0x1aa26a61a8e465cd64)))) (.fork (.fork (.fork (.fork (.leaf 0x432d0c7)
      (.leaf 0x139743210b632449ac)) (.leaf 0xaded20f)) (.fork (.leaf 0x1ebf2c44aaf)
      (.leaf 0xabc2ac8aa82a78a2d))) (.fork (.fork (.fork (.leaf 0xab925448bb)
      (.leaf 0x73fdcf56e3d8c263018bc62d532847010393a0caba2ad8a4b)) (.leaf 0x20356ff5b99)) (.fork
      (.leaf 0x1a853774d65) (.leaf 0x2fbeb95923d37f8b2e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3604d7d) (.leaf 0xae0aa1a4e690c832489c1)) (.leaf 0xa7fd0b1)) (.fork
      (.leaf 0x629ca9f) (.leaf 0xbfa2fc0a2b))) (.fork (.fork (.fork (.leaf 0x1bdd) (.leaf
      (words [0x272c6ca3526dc0d7, 0xcded3550c932fc4b, 0xe310c642f9059413, 0xc7b21d606fe1b974,
      0x1ec]))) (.leaf 0x201f69fda2f)) (.fork (.leaf 0x2b753214c71) (.leaf 0x2b90ae193793758b06))))
      (.fork (.fork (.fork (.fork (.leaf 0x193a64e193664d1932) (.leaf 0x643d0b131f48c522ec145))
      (.leaf 0x1b8562d58ab)) (.fork (.leaf 0x42d4c7f) (.leaf 0xada2a004e010b331e09a8))) (.fork
      (.fork (.fork (.leaf 0x138d26d48f7) (.leaf
      (words [0x9131f8bf127049b9, 0x51ae413d043356cc, 0xa61a1862e98b04e3, 0xe75a9d5873fdb8d6,
      0xecc7ae1eb2799dd7, 0xe6b6ba7fe0348069, 0xb936ce7b36eb7dad]))) (.leaf 0x2cdd7595d5b)) (.fork
      (.leaf 0x1bef3d2ced5) (.leaf 0x138d32149b5))))))

/-- A part of `db8_86`. -/
def db8_86_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ad)
      (.leaf 0x2b69a826a036a519234e010b13d38b11)) (.leaf 0x2fc33dacf63)) (.fork (.fork
      (.leaf 0x2b7126cc9a1) (.leaf 0x2b72)) (.leaf 0x2e4d7b55ecb))) (.fork (.fork (.fork
      (.leaf 0x7acdead) (.leaf 0x7af920942c504340e4c7d)) (.leaf 0x1edb64d58bb)) (.fork
      (.leaf 0x6864bfd) (.leaf 0x43210be42d0ff3)))) (.fork (.fork (.fork (.fork (.leaf 0x40d502f)
      (.leaf 0xc712c3099f230c8b9)) (.leaf 0xa7fd20b)) (.fork (.leaf 0x1cf72abcaa5)
      (.leaf 0x1a9e64d93963d78b25))) (.fork (.fork (.fork (.leaf 0xadc4143) (.leaf
      (words [0xf12c9ca35267c0cd, 0x4d5b324cc873194b, 0xe0923a43190c0411, 0xda7fdb836a2d9354,
      0xb83adcea28a872a0, 0x2]))) (.leaf 0x1d6f701db85)) (.fork (.leaf 0x18bb3604d5b)
      (.leaf 0xa8a90d932889d2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3274c97)
      (.leaf 0x2b6843290b43274c78275c9ad)) (.leaf 0x1e69416504f)) (.fork (.leaf 0x10cf2cbca49)
      (.leaf 0x2cedae26b69))) (.fork (.fork (.fork (.leaf 0x193f) (.leaf 0x80c1ec842f504340e4c87))
      (.leaf 0x1eb369d5a23)) (.fork (.leaf 0x80ecc93) (.leaf 0x1ab26aa12ff40c0d60)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e6d395) (.leaf 0x29f723dc8c5)) (.leaf 0xb955391)) (.fork
      (.leaf 0xdd731bcb9d) (.leaf 0x1be86f7930a40e4932))) (.fork (.fork (.fork (.leaf 0x42d49ad)
      (.leaf
      (words [0x134114c8731fc9b7, 0x1a9468898b04e452, 0xb01eac7541cff6fe, 0xda81e03480c1ec87,
      0xb376a0]))) (.leaf 0x2a07757dd4b)) (.fork (.leaf 0x10593bc4e83) (.leaf 0x19484090d54))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c70b1a) (.leaf 0x6fd9bf46fc9bee))
      (.leaf 0x1b8f413d03b)) (.fork (.leaf 0xde32c4ca37) (.leaf 0x2b71a82e9f9))) (.fork (.fork
      (.fork (.leaf 0xadd6b73) (.leaf 0x6fbdb8348250b131f40cd)) (.leaf 0x1b83686da11)) (.fork
      (.leaf 0x7024c91) (.leaf 0x810203680b11c13628aba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x484d20f) (.leaf 0x99723dc8c5)) (.leaf 0x1d614e45313)) (.fork (.leaf 0x20312c6cab9)
      (.leaf 0x20247af1d546fb0c71))) (.fork (.fork (.fork (.leaf 0xc67265c8c5)
      (.leaf 0xae0e04080e9ebc73fdcf57015bec6e3da7f6895a206879a1c)) (.leaf 0x2cdd6ff5bf3)) (.fork
      (.leaf 0x201b374cd8d) (.leaf 0x4849208))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3af8ebc) (.leaf 0x10c73d7cdf7)) (.leaf 0xae050cb)) (.fork (.leaf 0x6864aa3)
      (.leaf 0x68798b64c591ae3b78aa3))) (.fork (.fork (.fork (.leaf 0x1d61050c0cd)
      (.leaf 0xbf32fc2adf6b6ca85ea04a7f9a94484d0b4410d03932449ac26a00cb)) (.leaf 0x2a0d6a55a77))
      (.fork (.leaf 0xf4b378cd11) (.leaf 0x69f0b0b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a3da89) (.leaf 0xb936cdda8213834e010b131f48b9)) (.leaf 0x1cf562fd8b1)) (.fork
      (.leaf 0x13953234bc5) (.leaf 0xadfaa164e590c532389be))) (.fork (.fork (.fork
      (.leaf 0x1d01254493d) (.leaf 0x32189c0)) (.leaf 0x20357b25e67)) (.fork (.leaf 0x1ebf3d24eeb)
      (.leaf 0x382cb3b28d49d3))))))

/-- A part of `db8_86`. -/
def db8_86_55 : Bank ℕ :=
  .fork db8_86_53 db8_86_54

/-- A part of `db8_86`. -/
def db8_86_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x255494f) (.leaf 0x6a55a8b))
      (.leaf 0x2b7b3d84f45)) (.fork (.fork (.leaf 0x29f7267c995) (.leaf 0x10b6))
      (.leaf 0x2cdd7b35ec3))) (.fork (.fork (.fork (.leaf 0x7555d51) (.leaf 0x136e48250b13784c7d))
      (.leaf 0x1eb3644d8c3)) (.fork (.leaf 0x19393244bf1) (.leaf 0x3240c8631f0bbd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3db0f6a3da0f66) (.leaf 0xa8baa243748b02)) (.leaf 0x80c51c5)) (.fork
      (.leaf 0x1bef2c44a9b) (.leaf 0x1a8e64993863d38b13))) (.fork (.fork (.fork (.leaf 0x203f)
      (.leaf 0x2fcc6a2d38143010b5410d0392c9c9ab)) (.leaf 0x1d5b6fbdb83)) (.fork
      (.leaf 0x18a735a4d5b) (.leaf 0xa7f90b5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3224c87) (.leaf 0x10264090bf1)) (.leaf 0x1d6142ed045)) (.fork (.leaf 0x10452a94a4b)
      (.leaf 0x2cddadc6b69))) (.fork (.fork (.fork (.leaf 0x62ec0d7) (.leaf 0x6e5d03b))
      (.leaf 0x1d696a55a19)) (.fork (.leaf 0x7b64c93) (.leaf 0x124648f1165)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e1d381) (.leaf 0xb972e58b959391)) (.leaf 0x2b7b4e6d379)) (.fork
      (.leaf 0x2ce72c9cb13) (.leaf 0x191a64410252fc0920))) (.fork (.fork (.fork (.leaf 0x3d349ad)
      (.leaf 0x7b01eb275a1be26a2da2268618b0482d1ae3d8ceea3b58dd33594c7f2fecb03))
      (.leaf 0x20357585cff)) (.fork (.leaf 0x2e4f37dcded) (.leaf 0x2b74a83138c43010be32109b4))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2af0aba2ae0ab6) (.leaf 0x19446509940))
      (.leaf 0x6a0d035)) (.fork (.fork (.leaf 0xc8f2c9ca2d) (.leaf 0x9bf)) (.leaf 0x2ce780ee029)))
      (.fork (.fork (.fork (.leaf 0x2a24a88aa20a87aa1c) (.leaf 0x755dbf3410d03b))
      (.leaf 0x2b7564b5919)) (.fork (.leaf 0x6fbcc7b) (.leaf 0x75c9d6875791ad35e0aa8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x46c11ae46b11aa) (.leaf 0x11652f148f5)) (.leaf 0xbf0d23d))
      (.fork (.leaf 0x1ed72c9caaf) (.leaf 0x7999cf46e3104c))) (.fork (.fork (.fork
      (.leaf 0xb2726fc8bb) (.leaf 0xb936b83adce0307b59ec87ae1d627405b856a55a7f6860c93321cbfb))
      (.leaf 0x2b696fbdbe9)) (.fork (.leaf 0x1d6137b4d73) (.leaf 0xa8a136f3730afc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3788de0) (.leaf 0x4e5d0c832449c1)) (.leaf 0xadb50b7))
      (.fork (.leaf 0x6444b03) (.leaf 0x3580d563440a37))) (.fork (.fork (.fork
      (.leaf 0x1cf7035c0cd) (.leaf 0x2ce76a69a8b3244c7f2fec0cb)) (.leaf 0x29ff6a2da75)) (.fork
      (.leaf 0x2fc33274c91) (.leaf 0x2fc6bef1399)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a2a68a1a266891a22) (.leaf 0x2cdba80938142c4c7d22ec145)) (.leaf 0x1be3644d8af))
      (.fork (.leaf 0x11652f14bbb) (.leaf 0xadcaa0a4e290bd32089b2))) (.fork (.fork (.fork
      (.leaf 0x1a9926e492d) (.leaf
      (words [0xd63774d5b2fc4b0d, 0x18b04e40ef43b80e, 0xb21d697551d506a6, 0x9adae0247b99ed27,
      0x2b8]))) (.leaf 0x2e4d75cdd61)) (.fork (.leaf 0x1d573d2cedf) (.leaf 0x139a4e41386))))))

/-- A part of `db8_86`. -/
def db8_86_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bd) (.leaf 0x3734aff28d48cd))
      (.leaf 0x4e650cb)) (.fork (.fork (.leaf 0x2e5d27349b9) (.leaf 0xafd)) (.leaf 0x2a1780ee019)))
      (.fork (.fork (.fork (.leaf 0x806e015) (.leaf 0x8069eb27529be2)) (.leaf 0x203164ad8c9))
      (.fork (.leaf 0x68b4bfd) (.leaf 0x4e5938c4e09167)))) (.fork (.fork (.fork (.fork
      (.leaf 0x42dd0b1) (.leaf 0x103440c102e)) (.leaf 0xa865209)) (.fork (.leaf 0x1d632c6caa3)
      (.leaf 0x1aa664f92363d98b31))) (.fork (.fork (.fork (.leaf 0xb95c143)
      (.leaf 0xbf0ee4dae0eb73a8a2a15a8369ff6a49a8b64a938142f4f633220b2726548f7))
      (.leaf 0x1ecd6ff5b8f)) (.fork (.leaf 0x1a2335f4d65) (.leaf 0x2a08a7f9209))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x356cd55) (.leaf 0x2b883760b08)) (.leaf 0x202942c5057)) (.fork
      (.leaf 0x4824b01) (.leaf 0x2e57ae1eb73))) (.fork (.fork (.fork (.leaf 0x1a81)
      (.leaf 0xa829a8b4e05059413d04340e4b0d2bf40cb)) (.leaf 0x1ec96a55a25)) (.fork
      (.leaf 0x2a0b320cc65) (.leaf 0x2a28a87936d3730afc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x643d90b) (.leaf 0x2c3099f230c8b9)) (.leaf 0x1a77643d8a1)) (.fork
      (.leaf 0xe0b328cb9f) (.leaf 0x1ebc7ac9322413c94a))) (.fork (.fork (.fork (.leaf 0x432c9c1)
      (.leaf 0x6a619304e40f58)) (.leaf 0x2b737585d55)) (.fork (.leaf 0x11973b1ce8b)
      (.leaf 0x65292134098d5b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f18bc4)
      (.leaf 0xa892a22a882a1c)) (.leaf 0x1bfb42ed039)) (.fork (.leaf 0x3b54a9d)
      (.leaf 0x2cdda836a03))) (.fork (.fork (.fork (.leaf 0x2cf4b3cacf0b3bacec)
      (.leaf 0x1b8542c503931f4b11)) (.leaf 0x1cf76895a19)) (.fork (.leaf 0x759cc87)
      (.leaf 0xadf2b72ada12153758b06)))) (.fork (.fork (.fork (.fork (.leaf 0x48f523b)
      (.leaf 0x3540cb)) (.leaf 0x29f94de536f)) (.fork (.leaf 0x2a092c6cb03)
      (.leaf 0x203a7b49d6a7008c91))) (.fork (.fork (.fork (.leaf 0xdcd26548cd) (.leaf
      (words [0x8731fcb0326dc0cb, 0x8f633d3cdd33594c, 0xa2da2a68a120b470, 0x87589d6073dda936,
      0xcdda836a0780c1ec, 0x2]))) (.leaf 0x1ebf756dcf5)) (.fork (.leaf 0x2a0937acdcf)
      (.leaf 0xc923220c7e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bd0ef23bc0eee)
      (.leaf 0xd613438a35)) (.leaf 0x1bed48551a7)) (.fork (.leaf 0x68b4abd)
      (.leaf 0x68c98ca4ca91c23bc8ab7))) (.fork (.fork (.fork (.leaf 0x7ae40d7)
      (.leaf 0xb39ea17a81e042810202c7b11ebe75b5cff64d58b02fc4b272c0ca98)) (.leaf 0x2b716a55a85))
      (.fork (.leaf 0x10593624d1b) (.leaf 0x65292423dc8b3b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6aa5aa7) (.leaf 0xb93ea03643d21342c4c7d)) (.leaf 0x1d0163258b5)) (.fork
      (.leaf 0x6304bf1) (.leaf 0x2b86a8790cf32589c6))) (.fork (.fork (.fork (.leaf 0x1ec926dc945)
      (.leaf 0x1038)) (.leaf 0x2a0d7b25eb3)) (.fork (.leaf 0x20393d64ef5)
      (.leaf 0x6a89a986a38d64))))))

/-- A part of `db8_86`. -/
def db8_86_58 : Bank ℕ :=
  .fork db8_86_56 db8_86_57

/-- A part of `db8_86`. -/
def db8_86_59 : Bank ℕ :=
  .fork db8_86_55 db8_86_58

/-- A part of `db8_86`. -/
def db8_86_60 : Bank ℕ :=
  .fork db8_86_52 db8_86_59

/-- A part of `db8_86`. -/
def db8_86_61 : Bank ℕ :=
  .fork db8_86_45 db8_86_60

/-- A part of `db8_86`. -/
def db8_86_62 : Bank ℕ :=
  .fork db8_86_30 db8_86_61

/-- The clauses of the refutation of the board 8_86. -/
def db8_86 : Bank ℕ :=
  db8_86_62

end RACatalog.S4N0.RA2997
