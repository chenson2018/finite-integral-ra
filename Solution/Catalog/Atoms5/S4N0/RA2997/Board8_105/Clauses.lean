/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_105 of $2997_{3013}$

The board of the chart 105 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_105.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_105. -/
def board8_105 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0xb5908320c6418c1b, 0x687bc631bde458c6,
        0xc841906304d6b5ad, 0x8c6f791e358c6458, 0x18c131ad6b5ad031, 0x47bc635906359084,
        0x645ad6b5a06318de, 0xc845ac6320c6304c, 0xad6b40c6f791ef1a, 0x1ac8318c131906b5,
        0x87bdef7bc6f22c84, 0x6304c6418d6b5ad6, 0xdef1bde422c6422c, 0x8c8422d6b5ad0f7b,
        0x18d6b58c6318c131, 0x35ad6b5a1ef211e3, 0x6318d6b04c632108, 0xdef1908f78c637ac,
        0x8c1b1ac8358c8f7b, 0x7bdef7bde31bc637, 0x322c63591ef7bde3, 0xef7bc631bde304d6,
        0xc645bdef7bc6f7bd, 0xbc637bc1378c641a, 0x7bdef78def7bdef1, 0x307de318c645906b,
        0xef1bdef7bc6f78de, 0xc635ac8458c6f7bd, 0xbdef1bdef18c137b, 0x22c8358def7bde37,
        0x37bde304de31bc6b, 0x635bdef7bc6f7bde, 0xc1318c631ad6422c, 0xbdef78def7bdef7b,
        0x7bc6378def1bde47, 0xf1bffffffff87def, 0xe31bc6f791ef7bde, 0xfffffe1ffbdef1bd,
        0xbde47bdef7bde37f, 0x87fff7bc6f7bc631, 0xf1bdef7bc6ffffff, 0xe31bdef78def791e,
        0xdef78dffffe1ffff, 0xbdef791ef78c637b, 0x1bff307fffffdef7, 0xf23def18c6f7bdef,
        0x137fffffbdef7bde, 0xc631bdef7bde37fe, 0xffff7bdef7bc8f7b, 0x7bdef7bc6307ffff,
        0xf7bdef791ef78c63, 0x137fffffffe]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x41a40, 0x0, 0x104d000000, 0x0, 0x411c0000000000, 0x0, 0x2040000000000000, 0x10c, 0x0,
        0x2c8100, 0x0, 0x6604000000, 0x0, 0x30000e0000000000, 0x0, 0x3800000000000000, 0x18000])⟩

/-- A part of `db8_105`. -/
def db8_105_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0xaf))
      (.leaf 0x4f826d12f0841)) (.fork (.leaf 0x5514f5a785) (.leaf 0x54965aef71))) (.fork (.fork
      (.leaf 0x96e4b6a5b12d6) (.leaf 0x1e70ee873d)) (.fork (.leaf 0x5035f0af67)
      (.leaf 0xa9754925ad1b4)))) (.fork (.fork (.fork (.leaf 0x1ac0d5e) (.leaf 0x2aa09c7)) (.fork
      (.leaf 0x2f02c2f) (.leaf 0x27692ee840))) (.fork (.fork (.leaf 0x46ac15a099) (.leaf 0xf60774))
      (.fork (.leaf 0x59463931bf) (.leaf 0x59465d90a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x11ba8d7) (.leaf 0x2ccd2e27be396982c8b5)) (.fork (.leaf 0x46fd3a29a9)
      (.leaf 0x59aaccd664))) (.fork (.fork (.leaf 0xaa95542a9d54c) (.leaf 0x1796b3a4c3a3d8d5f))
      (.fork (.leaf 0x503614f089) (.leaf 0x130b)))) (.fork (.fork (.fork (.leaf 0x210307f)
      (.leaf 0x2c095c8a99)) (.fork (.leaf 0x46adc8ae31) (.leaf 0x4fedee6d2f))) (.fork (.fork
      (.leaf 0x55141c20b9) (.leaf 0x501a140c1a)) (.fork (.leaf 0x59ae84f409)
      (.leaf 0xa93c72df0c0cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a797)
      (.leaf 0x23c0889)) (.fork (.leaf 0x429d17287d) (.leaf 0xbc85031f08e62))) (.fork (.fork
      (.leaf 0x280b403) (.leaf 0x140ca014b32354d23)) (.fork (.leaf 0x46de12b077)
      (.leaf 0x85342720fd074)))) (.fork (.fork (.fork (.leaf 0x1e9ef4b) (.leaf 0x35b9a64aa5))
      (.fork (.leaf 0x3e6dcf2e1f) (.leaf 0x10a684e41fa0e8d0b))) (.fork (.fork (.leaf 0x4b841820a3)
      (.leaf 0x284d2d2)) (.fork (.leaf 0x550e5ff2d7) (.leaf 0x594615307e83ab99019608f))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1548aa2) (.leaf 0x1884977)) (.fork (.leaf 0x41dd59aac3)
      (.leaf 0x11de8d13d51c64bee))) (.fork (.fork (.leaf 0x422415a08f) (.leaf 0x9ef)) (.fork
      (.leaf 0x5e4e18f0a9) (.leaf 0x1664b29d50e5d90c485d42a6110f867b83991c9c9dc45d229017208f))))
      (.fork (.fork (.fork (.leaf 0x23631ab) (.leaf 0x12ec96c4b3a100bf9)) (.fork
      (.leaf 0x4225ecef49) (.leaf 0x54c61520cd))) (.fork (.fork (.leaf 0x162e7af)
      (.leaf 0xa06cfe6153089)) (.fork (.leaf 0x62def2f781) (.leaf 0x1960a5))))))

/-- A part of `db8_105`. -/
def db8_105_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e80f2) (.leaf 0xb9)) (.leaf 0x1ab4861))
      (.fork (.leaf 0x276d172841) (.leaf 0xb385011ef8e5a))) (.fork (.fork (.leaf 0x25d92ea)
      (.leaf 0x214d09c83f41d1a0a99e)) (.fork (.leaf 0x5515f36f73)
      (.leaf 0x4bae5991b48d542a21000a3)))) (.fork (.fork (.fork (.leaf 0x1caae4f)
      (.leaf 0x1670a023df1cb49d3)) (.fork (.leaf 0x4feda5ed25) (.leaf 0x1650a92500a138c1b))) (.fork
      (.fork (.leaf 0x47741be099) (.leaf 0x99f)) (.fork (.leaf 0x675e3d31df) (.leaf 0x12ec)))))
      (.fork (.fork (.fork (.fork (.leaf 0x136a9b3) (.leaf 0x46b22690bc841)) (.fork
      (.leaf 0x55253ea9cd) (.leaf 0x23c71b1))) (.fork (.fork (.leaf 0x2f27791)
      (.leaf 0x2b90efc0ad)) (.fork (.leaf 0x553618b093) (.leaf 0x9764201c8e0c3)))) (.fork (.fork
      (.fork (.leaf 0x21530a7) (.leaf 0x23951b68d641d97de888)) (.fork (.leaf 0x4bb5ccae3d)
      (.leaf 0xa98549a5b11b6))) (.fork (.fork (.leaf 0x59c41d60c3) (.leaf 0x854c25517287f)) (.fork
      (.leaf 0x5e26a8b531) (.leaf 0x549a0ee0cb)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10c285f) (.leaf 0x154496c3dc9ca08a5)) (.fork (.leaf 0x54c51768a7)
      (.leaf 0xa06cbae59ee63))) (.fork (.fork (.leaf 0x284f423) (.leaf 0x4b6a370d2d)) (.fork
      (.leaf 0x47a618f077) (.leaf 0x140c9fc82b4146099)))) (.fork (.fork (.fork (.leaf 0x1efaf7b)
      (.leaf 0x1b06b3a554963a7ba)) (.fork (.leaf 0x422dc8ee29) (.leaf 0x2f2d30e))) (.fork (.fork
      (.leaf 0x50141860af) (.leaf 0x8d7)) (.fork (.leaf 0x6c1e63330f) (.leaf 0x54c681f0a9)))))
      (.fork (.fork (.fork (.fork (.leaf 0x17f2bf7) (.leaf 0x8f646c1eb09a9)) (.fork
      (.leaf 0x262eadb) (.leaf 0x22710c0843))) (.fork (.fork (.leaf 0x42ec1be08f) (.leaf 0x8af))
      (.fork (.leaf 0x50363931ab) (.leaf 0x54c67f72ec)))) (.fork (.fork (.fork (.leaf 0x23971c9)
      (.leaf 0x2ca1524a0142718368ae)) (.fork (.leaf 0x4b8defaf5f) (.leaf 0x9764b62153080))) (.fork
      (.fork (.leaf 0x23d67bb) (.leaf 0x5e22a890bc)) (.fork (.leaf 0x18ae8f1430162c7b1)
      (.leaf 0xe0))))))

/-- A part of `db8_105`. -/
def db8_105_2 : Bank ℕ :=
  .fork db8_105_0 db8_105_1

/-- A part of `db8_105`. -/
def db8_105_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x2392afd))
      (.leaf 0x13e8843)) (.fork (.leaf 0x5e24f5a799) (.leaf 0x854c2250c2841))) (.fork (.fork
      (.leaf 0x25b72d9) (.leaf 0x8b845722190c2840)) (.fork (.leaf 0x5495ef6f71)
      (.leaf 0x854427a101076)))) (.fork (.fork (.fork (.leaf 0x1c64e30)
      (.leaf 0x166ea013de9cb09d1)) (.fork (.leaf 0x2106d0b) (.leaf 0x1650a92500a138c15))) (.fork
      (.fork (.leaf 0x46fc182099) (.leaf 0xc42)) (.fork (.leaf 0x5e1e3bb1c9)
      (.leaf 0xb284bb019a0c1))))) (.fork (.fork (.fork (.fork (.leaf 0x12f2977) (.leaf 0x1d00ac))
      (.fork (.leaf 0x4b853a29b3) (.leaf 0x676b3ad9d4))) (.fork (.fork (.leaf 0xb3a59cace166e)
      (.leaf 0x3d29c50d0656126810fc08f)) (.fork (.leaf 0x549613b093) (.leaf 0x975cb661000cd))))
      (.fork (.fork (.fork (.leaf 0x2115088) (.leaf 0x23911b48d541d17da886)) (.fork
      (.leaf 0x472dccae33) (.leaf 0x50225a51b0))) (.fork (.fork (.leaf 0x594c19a0c3)
      (.leaf 0x1421)) (.fork (.leaf 0x5996a87525) (.leaf 0x23960cb)))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1084840) (.leaf 0x14229673da1c8c89b)) (.fork (.leaf 0x4fed14e89d)
      (.leaf 0x1604ae4))) (.fork (.fork (.leaf 0x2813405) (.leaf 0x140ea024b3a358d25)) (.fork
      (.leaf 0x472e153077) (.leaf 0x25a677f)))) (.fork (.fork (.fork (.leaf 0x1ed0f66)
      (.leaf 0x10d084f4251e94ac3)) (.fork (.leaf 0x41ddc66e29) (.leaf 0x152ea924b5a368d2f))) (.fork
      (.fork (.leaf 0x4c541ea0a5) (.leaf 0xf3877e)) (.fork (.leaf 0x59965ff2e1)
      (.leaf 0x1793a06c72e1520cb))))) (.fork (.fork (.fork (.fork (.leaf 0x5902c79638b1a)
      (.leaf 0x21890887a43899a089a5)) (.fork (.leaf 0x472d5feacd) (.leaf 0x16649703de9cb0c14)))
      (.fork (.fork (.leaf 0x427418208f) (.leaf 0x1669)) (.fork (.leaf 0x4bae3931a1)
      (.leaf 0x4bb01960b7)))) (.fork (.fork (.fork (.leaf 0x236f1b5) (.leaf 0x501a140c15)) (.fork
      (.leaf 0x4b35ecef5d) (.leaf 0x975833414a09b))) (.fork (.fork (.leaf 0x217e7af)
      (.leaf 0x85e4201e94e28)) (.fork (.leaf 0x3541a1473d) (.leaf 0xcb))))))

/-- A part of `db8_105`. -/
def db8_105_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe7c73c) (.leaf 0x0))
      (.leaf 0x10ba83f3d21c4c87f)) (.fork (.leaf 0x422513687d) (.leaf 0x1797bc0c7a963c7ba))) (.fork
      (.fork (.leaf 0x261f30b) (.leaf 0x215109e84041d9a0e9a0)) (.fork (.leaf 0x468e103077)
      (.leaf 0x4bb25b1080)))) (.fork (.fork (.fork (.leaf 0x1cd2e63) (.leaf 0xbcb3e29cd09db))
      (.fork (.leaf 0x62bdab6d51) (.leaf 0x10a684e41fa0e8d05))) (.fork (.fork (.leaf 0x4b3415a0a3)
      (.leaf 0x10c1)) (.fork (.leaf 0x54965c32d7) (.leaf 0x4b5a59907e))))) (.fork (.fork (.fork
      (.fork (.leaf 0x13ba9db) (.leaf 0x46c22710c0843)) (.fork (.leaf 0x33b29f5)
      (.leaf 0x26c92ec843))) (.fork (.fork (.leaf 0x41d413208f) (.leaf 0x3e19cc8afe4ee22e8f300cb))
      (.fork (.leaf 0x59ce1970a1) (.leaf 0xa92d0167f2f71)))) (.fork (.fork (.fork (.leaf 0x23451a0)
      (.leaf 0x12ea96b4b320fcbf7)) (.fork (.leaf 0x503dccae47) (.leaf 0x1787b35038419a0c3))) (.fork
      (.fork (.leaf 0x5e4c1d60cd) (.leaf 0x1b06aa92c8163c7ba)) (.fork (.leaf 0x5e26ccf653)
      (.leaf 0x2ca20cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x114c8a4)
      (.leaf 0xaa44b71ca88a7)) (.fork (.leaf 0x305d3a6979) (.leaf 0x478a3bd1dc))) (.fork (.fork
      (.leaf 0x2a6152e) (.leaf 0x2a5d52496b46d1a669c6)) (.fork (.leaf 0x4c3e197085)
      (.leaf 0xaa154be5b31c98d6c29c19a0c1)))) (.fork (.fork (.fork (.leaf 0x1f48fa2)
      (.leaf 0x9da4e326792ee840)) (.fork (.leaf 0x42a5ccae29) (.leaf 0x1ee0e4e6962290f040b9)))
      (.fork (.fork (.leaf 0x549c1860b9) (.leaf 0xf7477e)) (.fork (.leaf 0x54c681f3fb)
      (.leaf 0x5e4a3970a883f2fb81960b7))))) (.fork (.fork (.fork (.fork (.leaf 0x3429a0cd04)
      (.leaf 0x130a9673d79c789b3)) (.fork (.leaf 0x5e5d642b03) (.leaf 0x154c9fc3dc1c9cd2c))) (.fork
      (.fork (.leaf 0x433c1e608f) (.leaf 0x1640ae4)) (.fork (.leaf 0x549e3831b7)
      (.leaf 0x54c65d9093)))) (.fork (.fork (.fork (.leaf 0x23d71e9) (.leaf 0x178caa4509a180c33))
      (.fork (.leaf 0x4fe5ee2f67) (.leaf 0xb29d03e806f87))) (.fork (.fork (.leaf 0x549cf1e785)
      (.leaf 0x5036357089)) (.fork (.leaf 0x1bc0a2) (.leaf 0x281c09b))))))

/-- A part of `db8_105`. -/
def db8_105_5 : Bank ℕ :=
  .fork db8_105_3 db8_105_4

/-- A part of `db8_105`. -/
def db8_105_6 : Bank ℕ :=
  .fork db8_105_2 db8_105_5

/-- A part of `db8_105`. -/
def db8_105_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0xac))
      (.leaf 0x4f726c92ec843)) (.fork (.leaf 0x59bcf6a78d) (.leaf 0x1170840))) (.fork (.fork
      (.leaf 0x25b72d7) (.leaf 0x8b845722190be840)) (.fork (.leaf 0x50adf46f67)
      (.leaf 0x8e446d2355074)))) (.fork (.fork (.fork (.leaf 0x1c50e26)
      (.leaf 0x2a993f87b83939a589cd)) (.fork (.leaf 0x3d9da46cfb) (.leaf 0x11c88da46aa0e8bef)))
      (.fork (.fork (.leaf 0x46d416e099) (.leaf 0xbc6552284d0c0)) (.fork (.leaf 0x59963bb1bf)
      (.leaf 0x281f2ec))))) (.fork (.fork (.fork (.fork (.leaf 0x12dc96c)
      (.leaf 0x17869753e11cc48bb)) (.fork (.leaf 0x47253b69a9) (.leaf 0x5e32f11786))) (.fork (.fork
      (.leaf 0x2ca7651) (.leaf 0x1792b384c2a3d0d61)) (.fork (.leaf 0x50ae18b089)
      (.leaf 0x25d72d9967420019a0c1)))) (.fork (.fork (.fork (.leaf 0x2107081)
      (.leaf 0xd2e692341978a860)) (.fork (.leaf 0x4705cb6e33) (.leaf 0x2f132cf8d7468c1960a5)))
      (.fork (.fork (.leaf 0x553c1d60b9) (.leaf 0x11ed)) (.fork (.leaf 0x5946a5f525)
      (.leaf 0x549e3960cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d81eb8f587aa)
      (.leaf 0x23bd1a27aa38c97dc88d)) (.fork (.leaf 0x47b51ba88d) (.leaf 0x13b8842))) (.fork (.fork
      (.leaf 0x2813403) (.leaf 0xa044b4a360d23)) (.fork (.leaf 0x470613f077)
      (.leaf 0x503e1520cd)))) (.fork (.fork (.fork (.leaf 0x1eb2f55) (.leaf 0x10d084f4251e94ac1))
      (.fork (.leaf 0x3e95d06e1f) (.leaf 0x152ea924b5a368d2d))) (.fork (.fork (.leaf 0x4bac1960a3)
      (.leaf 0x1674a1347b0f3a71f)) (.fork (.leaf 0x59465d72e1)
      (.leaf 0xbc9d9bea5d1b88da3dc5ca08a63dd1ee0f320b7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1584ac0) (.leaf 0x219099f)) (.fork (.leaf 0x42a55feac3) (.leaf 0x4b71ca88a5)))
      (.fork (.fork (.leaf 0x424c16e08f) (.leaf 0xd5a)) (.fork (.leaf 0x4b8637f1a1)
      (.leaf 0x54c65d80c1)))) (.fork (.fork (.fork (.leaf 0x23631ad)
      (.leaf 0x2ca1524a01427182a8ae)) (.fork (.leaf 0x4255ee6f4b) (.leaf 0x304146099))) (.fork
      (.fork (.leaf 0x3df4f1e753) (.leaf 0x41ddc52ac3)) (.fork (.leaf 0x30b97e4733)
      (.leaf 0x503a5ac0cb))))))

/-- A part of `db8_105`. -/
def db8_105_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0xb6))
      (.leaf 0x10bc8403d29c5087d)) (.fork (.leaf 0x341d0fe861) (.leaf 0xbc959c26151e8))) (.fork
      (.fork (.leaf 0x26012fe) (.leaf 0x4282104d05)) (.fork (.leaf 0x594df0ef7d)
      (.leaf 0x4bae5b12d28d5c29e1000a3)))) (.fork (.fork (.fork (.leaf 0x1cbee59)
      (.leaf 0x1790a063e11cc49db)) (.fork (.leaf 0x2f16d5b) (.leaf 0x22e90be842))) (.fork (.fork
      (.leaf 0x479c1d2099) (.leaf 0x9a4)) (.fork (.leaf 0x4fee5b32cf) (.leaf 0x854832c16e08f)))))
      (.fork (.fork (.fork (.fork (.leaf 0x13a49d0) (.leaf 0x11b8841)) (.fork (.leaf 0x594d3ba9d3)
      (.leaf 0xc57478962c7b1))) (.fork (.fork (.leaf 0x2f2f793) (.leaf 0x3dc9ca0d2e4e42298f080b7))
      (.fork (.leaf 0x594614f09d) (.leaf 0x25d9080)))) (.fork (.fork (.fork (.leaf 0x217b0bb)
      (.leaf 0x23911b48d541d17e6886)) (.fork (.leaf 0x4fe5c9ee45) (.leaf 0x25d92d8967c2a61120cb)))
      (.fork (.fork (.leaf 0x5e241c20cd) (.leaf 0x276d3a29b3)) (.fork (.leaf 0x5e4ea9f531)
      (.leaf 0x20ee0cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2231110886)
      (.leaf 0x154296b3dc1c9c8a7)) (.fork (.leaf 0x2fbd356979) (.leaf 0x42fa1790ba))) (.fork (.fork
      (.leaf 0x2a4d524) (.leaf 0x2a6152696c46d9a5e9c8)) (.fork (.leaf 0x4bae14f07f)
      (.leaf 0x4bae5b32ce8d642020e80cd)))) (.fork (.fork (.fork (.leaf 0x1f16f87)
      (.leaf 0x1e70efc733)) (.fork (.leaf 0x4255ca2e29) (.leaf 0x1ea8e325f72b31354099))) (.fork
      (.fork (.leaf 0x503c19a0af) (.leaf 0x1675)) (.fork (.leaf 0x549e80b3fb)
      (.leaf 0x8e5c2a5f0c0cb))))) (.fork (.fork (.fork (.fork (.leaf 0x1868c32)
      (.leaf 0x11e88d63d51c649ab)) (.fork (.leaf 0x509d62eae5) (.leaf 0x10c68453d29c50d06))) (.fork
      (.fork (.leaf 0x43141d208f) (.leaf 0x88c)) (.fork (.leaf 0x509e3c71b1)
      (.leaf 0x4bb214e0cb)))) (.fork (.fork (.fork (.leaf 0x8f647aa3d11e6)
      (.leaf 0x1786aa15082174c33)) (.fork (.leaf 0x4bb5f0ef5f) (.leaf 0xbc44bb1f0ce64))) (.fork
      (.fork (.leaf 0x4c3cf76775) (.leaf 0xa07cfed17289d)) (.fork (.leaf 0x18b68f5432163c7b7)
      (.leaf 0x503417209b))))))

/-- A part of `db8_105`. -/
def db8_105_9 : Bank ℕ :=
  .fork db8_105_7 db8_105_8

/-- A part of `db8_105`. -/
def db8_105_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x152f))
      (.leaf 0x2c595b484d)) (.fork (.leaf 0x5e4cf6e799) (.leaf 0x1adcd32))) (.fork (.fork
      (.leaf 0x25bb2db) (.leaf 0xc165fc2fb978a978)) (.fork (.leaf 0x54bdf0af71)
      (.leaf 0x59465d71c9)))) (.fork (.fork (.fork (.leaf 0x1c78e3a) (.leaf 0xb3a5021cbc9d1))
      (.fork (.leaf 0x23c2d5b) (.leaf 0x1650a92500a138c17))) (.fork (.fork (.leaf 0x4724196099)
      (.leaf 0x1551)) (.fork (.leaf 0x5e463cf1c9) (.leaf 0x2ca12ec))))) (.fork (.fork (.fork (.fork
      (.leaf 0x13549a8) (.leaf 0x1ee8efc71f)) (.fork (.leaf 0x4bad3b69b3) (.leaf 0x162eae5)))
      (.fork (.fork (.leaf 0xbc65e2af11786) (.leaf 0x2b68ee80a3)) (.fork (.leaf 0x54be14f093)
      (.leaf 0x32c16e0ad)))) (.fork (.fork (.fork (.leaf 0x2129092) (.leaf 0x46e235cbed)) (.fork
      (.leaf 0x4b8dcb6e3d) (.leaf 0x975c7241960a5))) (.fork (.fork (.leaf 0x599c1c20c3)
      (.leaf 0x21fd0c0841)) (.fork (.leaf 0x59bea9b525) (.leaf 0x41dc1960c3)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x109884a) (.leaf 0x509a5a489d)) (.fork (.leaf 0x503d17689d)
      (.leaf 0xa97c2a612b08b))) (.fork (.fork (.leaf 0x281f40d) (.leaf 0x2a5d52496b46d1a5a9c6))
      (.fork (.leaf 0x477e17b077) (.leaf 0xa92cb8e5b2f5f)))) (.fork (.fork (.fork (.leaf 0x1ee6f71)
      (.leaf 0x2f3caff)) (.fork (.leaf 0x4205c7ae29) (.leaf 0x152ea924b5a368d33))) (.fork (.fork
      (.leaf 0x4fec1720af) (.leaf 0x59d284d1ec)) (.fork (.leaf 0x5e1e5ff2eb)
      (.leaf 0x594a8190a984f41fa0eaf87))))) (.fork (.fork (.fork (.fork (.leaf 0x2fc97dcbec)
      (.leaf 0x11e68d53d49c609a9)) (.fork (.leaf 0x25b6adb) (.leaf 0x22710c0841))) (.fork (.fork
      (.leaf 0x429c19608f) (.leaf 0x887)) (.fork (.leaf 0x4bfe3bb1a1) (.leaf 0x468e102e3d))))
      (.fork (.fork (.fork (.leaf 0x23811be) (.leaf 0x2ca5526a02427982e8b0)) (.fork
      (.leaf 0x4b65ee6f5f) (.leaf 0x97583341860a5))) (.fork (.fork (.leaf 0x235e77f)
      (.leaf 0xa98cbb65aef87)) (.fork (.leaf 0x2f00797) (.leaf 0xa5))))))

/-- A part of `db8_105`. -/
def db8_105_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782) (.leaf 0x8604211e9c87f)) (.fork
      (.leaf 0x424d14a87d) (.leaf 0x4bb63969dd))) (.fork (.fork (.leaf 0x27f53f8)
      (.leaf 0x214d09c83f41d1a1699e)) (.fork (.leaf 0x46b6117077) (.leaf 0xa07501259d1ac)))) (.fork
      (.fork (.fork (.leaf 0x1d04e80) (.leaf 0x1792a073e19cc89dd)) (.fork (.leaf 0x3d9dc8ae1d)
      (.leaf 0x10a684e41fa0e8d07))) (.fork (.fork (.leaf 0x4b5c16e0a3) (.leaf 0x9cc)) (.fork
      (.leaf 0x54be5d72d7) (.leaf 0xbc9503a15307e83ab99019608f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ea9f1) (.leaf 0x2c815c896d)) (.fork (.leaf 0x38c5596aad) (.leaf 0x4211e9c87f)))
      (.fork (.fork (.leaf 0x41fc14608f) (.leaf 0x3e19cc8afe4ee22e8f300cd)) (.fork
      (.leaf 0x5e2617b0a9) (.leaf 0x42a611687f)))) (.fork (.fork (.fork (.leaf 0x235b1ab)
      (.leaf 0x96e4b4a108bf7)) (.fork (.leaf 0x50b5d06e47) (.leaf 0x12ec96c42a6113080))) (.fork
      (.fork (.leaf 0x6bfc1ea0e9) (.leaf 0x429e11287d)) (.fork (.leaf 0x5e4ece3653)
      (.leaf 0x4b741960a5)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11748b8)
      (.leaf 0x2cd08b1)) (.fork (.leaf 0x46853669a9) (.leaf 0x551aa89542))) (.fork (.fork
      (.leaf 0xaa4551aa89542) (.leaf 0x1790b374c223ccd5f)) (.fork (.leaf 0x4fe6127089)
      (.leaf 0x130e)))) (.fork (.fork (.fork (.leaf 0x20ef075) (.leaf 0x9da4e326792f2840)) (.fork
      (.leaf 0x4685c76e31) (.leaf 0x1530a934b6236cd2c))) (.fork (.fork (.leaf 0x54c419a0b9)
      (.leaf 0x15c877e)) (.fork (.leaf 0x594681b403) (.leaf 0x2a4f1cb8dc42a20ee0cb))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1a4ad23) (.leaf 0x4c3a5a49b5)) (.fork (.leaf 0x2372bf3)
      (.leaf 0x5021cbc9d1))) (.fork (.fork (.leaf 0x4684146099) (.leaf 0x19d9)) (.fork
      (.leaf 0x551e3c71b9) (.leaf 0x54be14e8b9)))) (.fork (.fork (.fork (.leaf 0x25a72cd)
      (.leaf 0x1788aa2508a178c35)) (.fork (.leaf 0x500def6f67) (.leaf 0x12ec96c42001960a2))) (.fork
      (.fork (.leaf 0x54c4f32785) (.leaf 0x8d6c2260eae27)) (.fork (.leaf 0x1ec0ee8715)
      (.leaf 0x140e))))))

/-- A part of `db8_105`. -/
def db8_105_12 : Bank ℕ :=
  .fork db8_105_10 db8_105_11

/-- A part of `db8_105`. -/
def db8_105_13 : Bank ℕ :=
  .fork db8_105_9 db8_105_12

/-- A part of `db8_105`. -/
def db8_105_14 : Bank ℕ :=
  .fork db8_105_6 db8_105_13

/-- A part of `db8_105`. -/
def db8_105_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x10a6))
      (.leaf 0x13e8841)) (.fork (.leaf 0x5944f2e78d) (.leaf 0xa97d0367f68b9))) (.fork (.fork
      (.leaf 0x25b32d7) (.leaf 0x1e70ee873f)) (.fork (.leaf 0x503df0ef69) (.leaf 0x4b8e382e5b))))
      (.fork (.fork (.fork (.leaf 0x1c3ce1c) (.leaf 0x2aa09c9)) (.fork (.leaf 0x2f2ac43)
      (.leaf 0x11c88da46aa0e8bed))) (.fork (.fork (.leaf 0x46b415e09b) (.leaf 0x185cbf2)) (.fork
      (.leaf 0x594e3971c1) (.leaf 0x25d90a7))))) (.fork (.fork (.fork (.fork (.leaf 0x11ba8d9)
      (.leaf 0x17889763e19cc88b9)) (.fork (.leaf 0x47053a69ab) (.leaf 0x59cace166e))) (.fork (.fork
      (.leaf 0x2ca5650) (.leaf 0x1790b374c223ccd61)) (.fork (.leaf 0x503e15308b)
      (.leaf 0xa97cbae5b32ce8d6c29819a0c1)))) (.fork (.fork (.fork (.leaf 0x210b07f)
      (.leaf 0x2c095c8a9b)) (.fork (.leaf 0x46b5c8ee33) (.leaf 0x5e265d60a4))) (.fork (.fork
      (.leaf 0x55341d20b7) (.leaf 0x1aa0d0a)) (.fork (.leaf 0x5e4e85b40f)
      (.leaf 0xa93c72e1500cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799)
      (.leaf 0x23b91a07a938c17d888d)) (.fork (.leaf 0x42a517687f) (.leaf 0xbc95039f0ce64))) (.fork
      (.fork (.leaf 0x280f403) (.leaf 0x140ea024b3a358d23)) (.fork (.leaf 0x46fe13b075)
      (.leaf 0x2a5f40e96ccb3a3580cd)))) (.fork (.fork (.fork (.leaf 0x1eb2f53)
      (.leaf 0x10ce84e4249e90ac1)) (.fork (.leaf 0x3e8dd02e1d) (.leaf 0x10a884f42020ecd0b))) (.fork
      (.fork (.leaf 0x4b8c1860a5) (.leaf 0xbcb59d261d1ec)) (.fork (.leaf 0x554e61f2dd)
      (.leaf 0x472e152aff))))) (.fork (.fork (.fork (.fork (.leaf 0x155caac) (.leaf 0x1884979))
      (.fork (.leaf 0x429d5faac1) (.leaf 0x9673da1c8c89b))) (.fork (.fork (.leaf 0x422c15e091)
      (.leaf 0x9f1)) (.fork (.leaf 0x4b3e35b1a3) (.leaf 0xa98cfe65d80c1)))) (.fork (.fork (.fork
      (.leaf 0x235f1ad) (.leaf 0x96e4b4a108bf9)) (.fork (.leaf 0x424dee2f49)
      (.leaf 0x2a6152596c03341720a3))) (.fork (.fork (.leaf 0x3dc4f06751) (.leaf 0x4316112e27))
      (.fork (.leaf 0x676ef2f78d) (.leaf 0x2ca6f87))))))

/-- A part of `db8_105`. -/
def db8_105_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x13fb))
      (.leaf 0x10ba83f3d21c4c87d)) (.fork (.leaf 0x34150fa85f) (.leaf 0x162cada))) (.fork (.fork
      (.leaf 0x25db2eb) (.leaf 0x215109e84041d9a0a9a0)) (.fork (.leaf 0x5945f0af7b)
      (.leaf 0x2ca740296c429c19a0a3)))) (.fork (.fork (.fork (.leaf 0x1caae51)
      (.leaf 0xb3a5021cbc9d3)) (.fork (.leaf 0x2cd2d5b) (.leaf 0x1652a93501213cc1b))) (.fork (.fork
      (.leaf 0x477c1c209b) (.leaf 0x9a1)) (.fork (.leaf 0x4fe65af2cd) (.leaf 0x12eb))))) (.fork
      (.fork (.fork (.fork (.leaf 0x27313909c6) (.leaf 0x46c22710c0841)) (.fork
      (.leaf 0x59453b69d1) (.leaf 0x2cd7409))) (.fork (.fork (.leaf 0x2f2f791)
      (.leaf 0x2b90efc0af)) (.fork (.leaf 0x553e18f095) (.leaf 0x4bb21000c3)))) (.fork (.fork
      (.fork (.leaf 0x86042fa1790ba) (.leaf 0x46e235cbef)) (.fork (.leaf 0x4bfdceee3b)
      (.leaf 0x5e5af21788a064bb218d0a9844bd290fe861))) (.fork (.fork (.leaf 0x5e1c1be0cb)
      (.leaf 0x844a29d13a87f)) (.fork (.leaf 0x5e46a9b52f) (.leaf 0x178daa94c52624b1e)))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10fc87c) (.leaf 0xaa44b71ca88a5)) (.fork
      (.leaf 0x59d51ba8b5) (.leaf 0x4b8e3469b5))) (.fork (.fork (.leaf 0x285942a)
      (.leaf 0x2a5d52496b46d1a5e9c6)) (.fork (.leaf 0x4b3e117081)
      (.leaf 0x975cb6659d1ac84041dc19a08f)))) (.fork (.fork (.fork (.leaf 0x1f0ef85)
      (.leaf 0x35fcb1f)) (.fork (.leaf 0x424dc9ee27) (.leaf 0x1e94e286832b090fc08f))) (.fork (.fork
      (.leaf 0x50341960ad) (.leaf 0x8d9)) (.fork (.leaf 0x54968073f9) (.leaf 0x5946a5e0cb)))))
      (.fork (.fork (.fork (.fork (.leaf 0x306982cc14) (.leaf 0x11e68d53d49c609ab)) (.fork
      (.leaf 0x280eae5) (.leaf 0x10c48443d21c4cd04))) (.fork (.fork (.leaf 0x42f41c2091)
      (.leaf 0x8b1)) (.fork (.leaf 0x503e3971ad) (.leaf 0x4fe61268a5)))) (.fork (.fork (.fork
      (.leaf 0x8f147823bd1dc) (.leaf 0x2ca5526a0242798368b0)) (.fork (.leaf 0x4badf0af5d)
      (.leaf 0x2f1a774))) (.fork (.fork (.leaf 0x4b4cefe775) (.leaf 0x2a4f40fa01cbb65aef87)) (.fork
      (.leaf 0x18b68f5432163c7b5) (.leaf 0x1789))))))

/-- A part of `db8_105`. -/
def db8_105_17 : Bank ℕ :=
  .fork db8_105_15 db8_105_16

/-- A part of `db8_105`. -/
def db8_105_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x2a5ef85))
      (.leaf 0x2c595b484b)) (.fork (.leaf 0x5e34f6279d) (.leaf 0x5036112861))) (.fork (.fork
      (.leaf 0x25bb2d9) (.leaf 0x8ba45822210c2842)) (.fork (.leaf 0x549defaf73)
      (.leaf 0x47223691aa854420019a0a3)))) (.fork (.fork (.fork (.leaf 0x1c66e31)
      (.leaf 0x1670a023df1cb49d1)) (.fork (.leaf 0x2372d33) (.leaf 0x1652a93501213cc15))) (.fork
      (.fork (.leaf 0x470418609b) (.leaf 0x10c9)) (.fork (.leaf 0x5e263bf1cb)
      (.leaf 0x4bae3920cb))))) (.fork (.fork (.fork (.fork (.leaf 0x269134099e) (.leaf 0x1d40ae))
      (.fork (.leaf 0x4b8d3a69b5) (.leaf 0xf6277f))) (.fork (.fork (.leaf 0x2ce366f)
      (.leaf 0x3d51c64bee56626a9110099)) (.fork (.leaf 0x549e13f095) (.leaf 0x4b6659e0a5)))) (.fork
      (.fork (.fork (.leaf 0x2117089) (.leaf 0x23951b68d641d97da888)) (.fork (.leaf 0x4b3dc8ee3d)
      (.leaf 0xa06500a5991aa))) (.fork (.fork (.leaf 0x59941be0c1) (.leaf 0x1423)) (.fork
      (.leaf 0x599ea8b527) (.leaf 0x214e0cb)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1086841) (.leaf 0x509a5a489b)) (.fork (.leaf 0x503517289b) (.leaf 0x2f1ab17)))
      (.fork (.fork (.leaf 0x281d40c) (.leaf 0xa044b4a360d25)) (.fork (.leaf 0x4776177075)
      (.leaf 0x25a679d)))) (.fork (.fork (.fork (.leaf 0x1ee4f70) (.leaf 0x2f3cafd)) (.fork
      (.leaf 0x41fdc76e27) (.leaf 0x1530a934b6236cd2f))) (.fork (.fork (.leaf 0x4fe416e0ad)
      (.leaf 0x25a679c)) (.fork (.leaf 0x599e6032e3) (.leaf 0xbc9c72e1520cb))))) (.fork (.fork
      (.fork (.fork (.leaf 0x178cbc4) (.leaf 0x218d08a7a538a1a0c9a5)) (.fork (.leaf 0x4b4d5caadb)
      (.leaf 0x16669713df1cb4c16))) (.fork (.fork (.leaf 0x427c186091) (.leaf 0x178b)) (.fork
      (.leaf 0x4bb63971a3) (.leaf 0x503614e8b9)))) (.fork (.fork (.fork (.leaf 0x23731b5)
      (.leaf 0x2ca1524a01427182e8ae)) (.fork (.leaf 0x4b5dee2f5d)
      (.leaf 0x5e4aa9d52f987cb625ac77e))) (.fork (.fork (.leaf 0x217e7b1) (.leaf 0x9fdc24e11287d))
      (.fork (.leaf 0x3541a1473f) (.leaf 0xcc))))))

/-- A part of `db8_105`. -/
def db8_105_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea4750) (.leaf 0x10bc8403d29c5087f)) (.fork
      (.leaf 0x422d13a87f) (.leaf 0xa07c2a61128bb))) (.fork (.fork (.leaf 0x98c4c5a629312)
      (.leaf 0x4282104d07)) (.fork (.leaf 0x46ae113075)
      (.leaf 0x2ccd54c96e4b4a3cd1bf8d846ba3591a086242560ee9a9)))) (.fork (.fork (.fork
      (.leaf 0x1cf0e76) (.leaf 0x1790a063e11cc49dd)) (.fork (.leaf 0x3d75c76e1d)
      (.leaf 0x10a884f42020ecd05))) (.fork (.fork (.leaf 0x4b3c15e0a5) (.leaf 0x9c7)) (.fork
      (.leaf 0x549e5c72d9) (.leaf 0x472e152e65))))) (.fork (.fork (.fork (.fork (.leaf 0x13ea9ef)
      (.leaf 0x11b8843)) (.fork (.leaf 0x38a5586aaf) (.leaf 0x4211e9c87d))) (.fork (.fork
      (.leaf 0x41dc136091) (.leaf 0x3e11cc4afc4ed22e0f2c0cd)) (.fork (.leaf 0x5e1e1770a7)
      (.leaf 0x2108f4e)))) (.fork (.fork (.fork (.leaf 0x8d846ba3591aa)
      (.leaf 0x12ec96c4b3a100bf7)) (.fork (.leaf 0x50add02e45)
      (.leaf 0xbc45532a492eb969432e1000e9070833414608f))) (.fork (.fork (.leaf 0x67541d20df)
      (.leaf 0x4b725a5084)) (.fork (.leaf 0x5e46cdf651) (.leaf 0xa934b601960c1)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22d11608ae) (.leaf 0x2cd08af)) (.fork (.leaf 0x43053ea9a5)
      (.leaf 0x47aa3d11e6))) (.fork (.fork (.leaf 0x2a6352f) (.leaf 0x2a6152696c46d9a669c8)) (.fork
      (.leaf 0x4c4e19f07f) (.leaf 0x12d3)))) (.fork (.fork (.fork (.leaf 0x20ed074)
      (.leaf 0x9dc4e426812ee842)) (.fork (.leaf 0x4315d02e27) (.leaf 0x1eecf3a775))) (.fork (.fork
      (.leaf 0x54bc1960b7) (.leaf 0x26a52ec840)) (.fork (.leaf 0x55368573f9)
      (.leaf 0x54baa490a884f41fc16e091))))) (.fork (.fork (.fork (.fork (.leaf 0x1a48d22)
      (.leaf 0x4c3a5a49b3)) (.fork (.leaf 0x2192c43) (.leaf 0x154e9fd3dc9ca0d2e))) (.fork (.fork
      (.leaf 0x43441ea091) (.leaf 0x19d3)) (.fork (.leaf 0x54be3931b5) (.leaf 0x2a632ec)))) (.fork
      (.fork (.fork (.leaf 0x259f2cd) (.leaf 0x1786aa15082174c35)) (.fork (.leaf 0x4fedee6f69)
      (.leaf 0xb29d4c681f403))) (.fork (.fork (.leaf 0x54bcf2e783) (.leaf 0xbc859ba6111e6)) (.fork
      (.leaf 0x1c00a4) (.leaf 0x2a6340e))))))

/-- A part of `db8_105`. -/
def db8_105_20 : Bank ℕ :=
  .fork db8_105_18 db8_105_19

/-- A part of `db8_105`. -/
def db8_105_21 : Bank ℕ :=
  .fork db8_105_17 db8_105_20

/-- A part of `db8_105`. -/
def db8_105_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x14a0a3) (.leaf 0x2a5e797))
      (.leaf 0x4f826d12f0843)) (.fork (.leaf 0x5e1cf56797) (.leaf 0x6973491a0c860))) (.fork (.fork
      (.leaf 0x25bb2d7) (.leaf 0x8ba45822210be842)) (.fork (.leaf 0x50b5f4af69)
      (.leaf 0x9764b621000a2)))) (.fork (.fork (.fork (.leaf 0x1c52e27)
      (.leaf 0x2a9d3fa7b93941a5c9cd)) (.fork (.leaf 0x3dcda5ecfd) (.leaf 0x11c88da46aa0e8bf3)))
      (.fork (.fork (.leaf 0x46dc17209b) (.leaf 0x21909a4)) (.fork (.leaf 0x599e3bf1c1)
      (.leaf 0xb29d00e5d80c1))))) (.fork (.fork (.fork (.fork (.leaf 0x12f0976)
      (.leaf 0x17889763e19cc88bb)) (.fork (.leaf 0x472d3ba9ab) (.leaf 0x5e5af25790))) (.fork (.fork
      (.leaf 0xb3559a2ccd664) (.leaf 0x1796b3a4c3a3d8d61)) (.fork (.leaf 0x50b618f08b)
      (.leaf 0x12eb96cc20019a0c1)))) (.fork (.fork (.fork (.leaf 0x210b081)
      (.leaf 0xd2e692341978e860)) (.fork (.leaf 0x4725cc6e31) (.leaf 0x4fe61120ad))) (.fork (.fork
      (.leaf 0x59441960c1) (.leaf 0x1426)) (.fork (.leaf 0x594ea63527) (.leaf 0x472e1520cb))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dd1ee0f6c7b4) (.leaf 0x97f3d71c74bf6)) (.fork
      (.leaf 0x4fe514a89b) (.leaf 0x8674272124f48))) (.fork (.fork (.leaf 0x280f405)
      (.leaf 0x140ca014b32354d25)) (.fork (.leaf 0x472614f075) (.leaf 0x140fa02cbae5980cd))))
      (.fork (.fork (.fork (.leaf 0x1ebcf5c) (.leaf 0x10ce84e4249e90ac3)) (.fork
      (.leaf 0x41d5c62e27) (.leaf 0x1530a934b6236cd2d))) (.fork (.fork (.leaf 0x4bb419a0a5)
      (.leaf 0xf38774)) (.fork (.leaf 0x594e5db2e3) (.leaf 0xb29549a80909e))))) (.fork (.fork
      (.fork (.fork (.leaf 0x1598aca) (.leaf 0x21909a1)) (.fork (.leaf 0x47255faacb)
      (.leaf 0x4b71ca88a7))) (.fork (.fork (.leaf 0x4254172091) (.leaf 0x11e1)) (.fork
      (.leaf 0x4b8e3831a3) (.leaf 0x54c67f60b9)))) (.fork (.fork (.fork (.leaf 0x23631af)
      (.leaf 0x2ca5526a02427982a8b0)) (.fork (.leaf 0x46fdef6f53)
      (.leaf 0xa984bae5b00cd05c82b414608f))) (.fork (.fork (.leaf 0x2106775)
      (.leaf 0x8e546da359076)) (.fork (.leaf 0x30b97e4735) (.leaf 0x281e0cb))))))

/-- A part of `db8_105`. -/
def db8_105_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe68732) (.leaf 0x13f8))
      (.leaf 0x8604211e9c87d)) (.fork (.leaf 0x34b514a85f) (.leaf 0x2f2e77e))) (.fork (.fork
      (.leaf 0x261f309) (.leaf 0x214d09c83f41d1a0e99e)) (.fork (.leaf 0x46860ff075)
      (.leaf 0x12d88da8334146099)))) (.fork (.fork (.fork (.leaf 0x1cbee5b)
      (.leaf 0x1792a073e19cc89db)) (.fork (.leaf 0x2f3ed6f) (.leaf 0x22e90c2842))) (.fork (.fork
      (.leaf 0x47a41d609b) (.leaf 0x9c9)) (.fork (.leaf 0x500e5c32cd)
      (.leaf 0x179086242a60fcae4))))) (.fork (.fork (.fork (.fork (.leaf 0x13b89da)
      (.leaf 0x46b22690bc843)) (.fork (.leaf 0x33a69f5) (.leaf 0x26d12f0841))) (.fork (.fork
      (.leaf 0x19dacec675b3a99d2) (.leaf 0x3dc1c9cd2c4e32290f040b9)) (.fork (.leaf 0x59ae17f0a1)
      (.leaf 0xa98cbb01820b7)))) (.fork (.fork (.fork (.leaf 0x865432218d0c4)
      (.leaf 0x23951b68d641d97e6888)) (.fork (.leaf 0x5035cc6e45) (.leaf 0xa97d49419a0b7))) (.fork
      (.fork (.leaf 0x5e441d20cb) (.leaf 0x1f0ce6457f2771174798)) (.fork (.leaf 0x5e1eccb651)
      (.leaf 0xbc4d94e3420cb)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x113889a)
      (.leaf 0x154496c3dc9ca08a7)) (.fork (.leaf 0x30553a2977) (.leaf 0x432a18d0c4))) (.fork (.fork
      (.leaf 0x2a4f525) (.leaf 0x4b6a370d2f)) (.fork (.leaf 0x4bb6153081)
      (.leaf 0x25d72d996746b21000cd)))) (.fork (.fork (.fork (.leaf 0x1f34f98)
      (.leaf 0x1e70efc735)) (.fork (.leaf 0x429dcc6e27) (.leaf 0x1ee4e506972298f080b7))) (.fork
      (.fork (.leaf 0x54941820b7) (.leaf 0x8f61eecf3a775)) (.fork (.leaf 0x54be81b3f9)
      (.leaf 0xaa646b23430a884ac22a0fd07543f9dfc186091))))) (.fork (.fork (.fork (.fork
      (.leaf 0x19f8cfa) (.leaf 0x8f646c1eb09ab)) (.fork (.leaf 0x5e3562eb03) (.leaf 0x2360f58)))
      (.fork (.fork (.leaf 0x431c1d6091) (.leaf 0x8b4)) (.fork (.leaf 0x549637f1b5)
      (.leaf 0xa98d03e5d908b)))) (.fork (.fork (.fork (.leaf 0x23d31e7)
      (.leaf 0x1788aa2508a178c33)) (.fork (.leaf 0x4bfdf32f5d) (.leaf 0x25d92d8840032c1820a2)))
      (.fork (.fork (.leaf 0x509cf6277f) (.leaf 0x5e1aa850ba)) (.fork (.leaf 0x31607b9)
      (.leaf 0x503a15209b))))))

/-- A part of `db8_105`. -/
def db8_105_24 : Bank ℕ :=
  .fork db8_105_22 db8_105_23

/-- A part of `db8_105`. -/
def db8_105_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x1530))
      (.leaf 0x1ab485f)) (.fork (.leaf 0x5e5cf7679d) (.leaf 0x11b97c339913b88ba))) (.fork (.fork
      (.leaf 0x25c52e0) (.leaf 0xc165fc2fb978e978)) (.fork (.leaf 0x54c5f0ef73)
      (.leaf 0x594ea620cd)))) (.fork (.fork (.fork (.leaf 0x1c8ce44) (.leaf 0x166ea013de9cb09d3))
      (.fork (.leaf 0x25b6d33) (.leaf 0x1652a93501213cc17))) (.fork (.fork (.leaf 0x472c19a09b)
      (.leaf 0x1795)) (.fork (.leaf 0x5e4e3d31cb) (.leaf 0x25d80cd))))) (.fork (.fork (.fork (.fork
      (.leaf 0x13689b2) (.leaf 0x1ee8efc721)) (.fork (.leaf 0x4bb53ba9b5) (.leaf 0x315ed51)))
      (.fork (.fork (.leaf 0xbcb5e52f25790) (.leaf 0x2b68ee80a5)) (.fork (.leaf 0x54c6153095)
      (.leaf 0xb29d50aa634049fdcbae5b92da96b4b3a3cd1c88d1c22416e099)))) (.fork (.fork (.fork
      (.leaf 0x21510a6) (.leaf 0x23911b48d541d17de886)) (.fork (.leaf 0x4badcc6e3b)
      (.leaf 0x1789975cb3e153089))) (.fork (.fork (.leaf 0x59bc1d20c1) (.leaf 0x261d2d2)) (.fork
      (.leaf 0x59c6a9f527) (.leaf 0x2ca69dd)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10c085e) (.leaf 0x154296b3dc1c9c8a5)) (.fork (.leaf 0x54bd1728a5)
      (.leaf 0x9764b6259d080))) (.fork (.fork (.leaf 0x284f421) (.leaf 0x2a6152696c46d9a5a9c8))
      (.fork (.leaf 0x479e18b075) (.leaf 0x25d72d996746b213908083b833414609b)))) (.fork (.fork
      (.fork (.leaf 0x1ef8f7a) (.leaf 0x1b06b3a55496367ba)) (.fork (.leaf 0x4225c8ae27)
      (.leaf 0x1530a934b6236cd33))) (.fork (.fork (.leaf 0x500c1820ad) (.leaf 0x8dc)) (.fork
      (.leaf 0x5e266032ed) (.leaf 0x594a15309e83f41d5f0e0cb))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17f0bf6) (.leaf 0x11e88d63d51c649a9)) (.fork (.leaf 0x4c3d642adb)
      (.leaf 0x22690bc843))) (.fork (.fork (.leaf 0x42a419a091) (.leaf 0x889)) (.fork
      (.leaf 0x4c063bf1a3) (.leaf 0x868427a128f4a)))) (.fork (.fork (.fork (.leaf 0x23951c8)
      (.leaf 0x501a140c17)) (.fork (.leaf 0x4b85ef6f5d) (.leaf 0x4bae5b12d2854c2221000cd))) (.fork
      (.fork (.leaf 0x23d67b9) (.leaf 0x976c72d3ba9b3)) (.fork (.leaf 0x2f00799) (.leaf 0xa2))))))

/-- A part of `db8_105`. -/
def db8_105_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0x23c0887)) (.fork
      (.leaf 0x425514e87f) (.leaf 0xb375009ef4e58))) (.fork (.fork (.leaf 0xa04501a809402)
      (.leaf 0x215109e84041d9a169a0)) (.fork (.leaf 0x46d6127075) (.leaf 0x1531975cb661000cd))))
      (.fork (.fork (.fork (.leaf 0x1e9ef49) (.leaf 0x35b9a64aa3)) (.fork (.leaf 0x3da5c8ee1f)
      (.leaf 0x10a884f42020ecd07))) (.fork (.fork (.leaf 0x4b641720a5) (.leaf 0x1549)) (.fork
      (.leaf 0x54c65db2d9) (.leaf 0x2ca71cb))))) (.fork (.fork (.fork (.fork (.leaf 0x1534a98)
      (.leaf 0x2c815c896f)) (.fork (.leaf 0x41d5596ac1) (.leaf 0x11dc8d03d49c60bec))) (.fork (.fork
      (.leaf 0x420414a091) (.leaf 0x9f4)) (.fork (.leaf 0x5e4618b0a7) (.leaf 0x594e3969dd))))
      (.fork (.fork (.fork (.leaf 0x235f1ab) (.leaf 0x12ea96b4b320fcbf9)) (.fork
      (.leaf 0x594dccae5b) (.leaf 0xb28549280509c))) (.fork (.fork (.leaf 0x6bfc1e60eb)
      (.leaf 0x4705368840)) (.fork (.leaf 0x62c6f2f781) (.leaf 0x549c1960a5)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11768b9) (.leaf 0x2cc92e07bd39618288b5)) (.fork
      (.leaf 0x468d36a9ab) (.leaf 0x554aa9d54c))) (.fork (.fork (.leaf 0x2a8b543)
      (.leaf 0x1792b384c2a3d0d5f)) (.fork (.leaf 0x4fee12b08b) (.leaf 0x1309)))) (.fork (.fork
      (.fork (.leaf 0x842420a10107e) (.leaf 0x9dc4e426812f2842)) (.fork (.leaf 0x468dc7ae33)
      (.leaf 0x60b2fe17dc978))) (.fork (.fork (.leaf 0x550c1be0b7) (.leaf 0x15b4774)) (.fork
      (.leaf 0x594e81f405) (.leaf 0x1790aa654c63591a1854425611507e83b21fc186091))))) (.fork (.fork
      (.fork (.fork (.leaf 0x34c9a5cd2c) (.leaf 0xa153d99c88d22)) (.fork (.leaf 0x2aa2c43)
      (.leaf 0x5021cbc9d3))) (.fork (.fork (.leaf 0x468c14a09b) (.leaf 0x47b2360f58)) (.fork
      (.leaf 0x554e3d71b9) (.leaf 0x4fe65d90a7)))) (.fork (.fork (.fork (.leaf 0x25a72cf)
      (.leaf 0x178caa4509a180c35)) (.fork (.leaf 0x5015efaf69) (.leaf 0x54be81b0a7))) (.fork (.fork
      (.leaf 0x550cf56783) (.leaf 0x975a6d1086840)) (.fork (.leaf 0x1ec0ee8717) (.leaf 0x10a9))))))

/-- A part of `db8_105`. -/
def db8_105_27 : Bank ℕ :=
  .fork db8_105_25 db8_105_26

/-- A part of `db8_105`. -/
def db8_105_28 : Bank ℕ :=
  .fork db8_105_24 db8_105_27

/-- A part of `db8_105`. -/
def db8_105_29 : Bank ℕ :=
  .fork db8_105_21 db8_105_28

/-- A part of `db8_105`. -/
def db8_105_30 : Bank ℕ :=
  .fork db8_105_14 db8_105_29

/-- The clauses of the refutation of the board 8_105. -/
def db8_105 : Bank ℕ :=
  db8_105_30

end RACatalog.S4N0.RA2997
