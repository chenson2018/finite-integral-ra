/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_108 of $2997_{3013}$

The board of the chart 108 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_108.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_108. -/
def board8_108 : Board :=
  ⟨34,
    (words [0x842108410842101, 0xc6110c22088220a1, 0x820a08220886110, 0x7bdeb5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7ad6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bdeb, 0x111088f7bdef7bde, 0xdef7ad6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdeb5ad6b, 0xf7bdef7bdef7bde,
        0x641906306d6b5ad, 0xbdef18c6f7bde421, 0x5ad6b40c6f78c637, 0x423de420c831826b,
        0x6f7bc6318def7bde, 0xc131ad6b5ad0318c, 0xbde423def7908418, 0x40c6318c637bdef7,
        0x320c6098c8b5ad6b, 0xef7bc8423def78c6, 0xd6b5ad0f78c6f7bd, 0x8c6f78c6304c641a,
        0x7bdef210847bdef7, 0x320c8b5ad6b43def, 0xef78c6f78c631826, 0xd0f7bde4211ef7bd,
        0x8c13190841ad6b5a, 0x7bdef18c6318c6f7, 0xb5ad6b43de423def, 0x6318c6098c632108,
        0xdef7bdef7bdef78c, 0x8def23def7bc2423, 0xfffffffff304de37, 0xf13fffffffffffff,
        0x6378de37bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc2ffffffff, 0xfcc1ffcc6f1bde47,
        0xffffffffffffffff, 0x6f791ef7bdef13ff, 0xfffffff09bff31bc, 0xbc2fffffffffffff,
        0xfcc637bc8f7bdef7, 0xffffffffff307fff, 0xef7bdef13fffffff, 0x26fffff318def23d,
        0xfffffffffffffffc, 0x791ef1bdef7bc2ff, 0xf98c1ffffffffc6f, 0xef1bffffffffffff,
        0xfff1bde47bc6f7bd, 0xffffffe609bfffff, 0x1bdef7bc4fffffff, 0xffffffffc6f791ef,
        0xffffffffffff84c6, 0xc8f78def7bdef0bf, 0x83ffffffffffff7b, 0x7bc6ffffffffe631,
        0xfffdef23de37bdef, 0xff98c137ffffffff, 0xdef7bdef1bffffff, 0xfffffffff7bc8f78,
        0xfffffffe6098dfff, 0xf23de37bdef7bc4f, 0x637fffffffffffde, 0xdef0bffffffff84c,
        0xffff791ef1bc6f7b, 0x183fffffffffffff, 0xf1bdef7bc6fffff3, 0xfffffffffde47bc6,
        0xffffcc137fffffff, 0x91ef1bc6f7bdef13, 0xfffffffffffffff7, 0xf7bc2fffff098dff,
        0xffffc8f78c637bde, 0xffffffffffffffff, 0x8def7bdef13ff307, 0xffffffffff23de31,
        0xffc26fffffffffff, 0xef7bc631bdef7bc2, 0xffffffffffffffd1, 0xbdef10c1ffffffff,
        0xffff47bdef18c6f7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3a80000000000, 0x0, 0x0, 0x33400000, 0x0, 0x0, 0x30e, 0x0, 0x70104000000000,
        0x0, 0x0, 0x1e00020000, 0x0, 0x1400000000000000, 0x38000, 0x0, 0x300000e000000000, 0x0,
        0x0, 0x3000001c000])⟩

/-- A part of `db8_108`. -/
def db8_108_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x5ec165c498110c3990a6d))
      (.fork (.leaf 0x13bd3464c83) (.leaf 0x18fb54254b1))) (.fork (.fork (.leaf 0x15f7)
      (.leaf 0x6981a4c4ef5338376cd1a2cd4a6b)) (.leaf 0x16574ebd341))) (.fork (.fork (.fork
      (.leaf 0x44191044409100) (.leaf 0x134647c8f4a32888ab)) (.fork (.leaf 0x8974e71)
      (.leaf 0xb31))) (.fork (.fork (.leaf 0x13b929b49e1) (.leaf 0x1a665960f4339c4e0f32ec8be))
      (.leaf 0x1a53595d607)))) (.fork (.fork (.fork (.fork (.leaf 0x3210c82)
      (.leaf 0x49a125e4950f23)) (.fork (.leaf 0x135d3834ddd) (.leaf 0xe5d))) (.fork (.fork
      (.leaf 0x17b124548a7) (.leaf 0x696125e4428e68299ca6127809dd)) (.leaf 0x1665544548f))) (.fork
      (.fork (.fork (.leaf 0x5435507) (.leaf 0xa7629b0a62)) (.fork (.leaf 0x190544350a9)
      (.leaf 0x125f))) (.fork (.fork (.leaf 0x1a6129c4a0d)
      (.leaf 0x1908641965857f551152a13b4399cde53410afc22b88ab)) (.leaf 0x2ce8b302bf884d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c) (.leaf 0x1a4c63e12544400bb3)) (.fork
      (.leaf 0x17b7347cca5) (.leaf 0x57e0f433834ddb))) (.fork (.fork (.leaf 0x3d0c8a1)
      (.leaf 0x1a5859609e022fc8a0)) (.leaf 0x19094ee5355))) (.fork (.fork (.fork
      (.leaf 0x13404cf933c4ce9338) (.leaf 0x6961a4e3d7c8ba)) (.fork (.leaf 0x5edcf4f)
      (.leaf 0x1a60))) (.fork (.fork (.leaf 0x59aca75) (.leaf 0x3d34d1a3414b2e))
      (.leaf 0x1a575eb575b)))) (.fork (.fork (.fork (.fork (.leaf 0x397ce5d)
      (.leaf 0x1a666971a523d7c8be)) (.fork (.leaf 0x150f39ccde5)
      (.leaf 0x19124ef1256446908f383cafc284c9e1))) (.fork (.fork (.leaf 0x39c4a75)
      (.leaf 0x5251492524148e)) (.leaf 0x1a67545d4b3))) (.fork (.fork (.fork (.leaf 0x644d90f)
      (.leaf 0x6971a58695164e3d0ce0e2840a0d28188bf)) (.leaf 0x165d49851e9)) (.fork (.fork
      (.leaf 0x16652f14b43) (.leaf 0x1a4f64215114ee111a3974d1a32e8a75))
      (.leaf 0x15164f0926e347891f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2428908)
      (.leaf 0xcba32c0aff)) (.fork (.leaf 0x1657342cc9d) (.leaf 0x644d8fe3d34e71))) (.fork (.fork
      (.leaf 0x640c11b) (.leaf 0x150853f8b3a)) (.leaf 0x17ad4ecd34b))) (.fork (.fork (.fork
      (.leaf 0x47f11fa) (.leaf 0x5f591323a28a91)) (.fork (.leaf 0x597cf45) (.leaf 0xe04))) (.fork
      (.fork (.leaf 0x150d29b49eb)
      (.leaf 0x697190864115064f093c044691103988d0e3428d062cc4afd299811d)) (.leaf 0x19035ebd74b))))
      (.fork (.fork (.fork (.fork (.leaf 0x3454d0f) (.leaf 0x599165a5940f452d0889a)) (.fork
      (.leaf 0x14a73814de5) (.leaf 0xb52))) (.fork (.fork (.leaf 0x376c9df)
      (.leaf 0x54313b34991260)) (.leaf 0x18fd540d4a7))) (.fork (.fork (.fork (.leaf 0x5d6d755)
      (.leaf 0x376ca0827749be)) (.fork (.leaf 0x148f479d1dd) (.leaf 0x17a4))) (.fork (.fork
      (.leaf 0x4d4cb33) (.leaf 0x19084ee535f39989e1)) (.leaf 0x14fe4ea92563418909))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cc4b2f) (.leaf 0x29d8a6c29889bd)) (.fork
      (.leaf 0x1a593444cb7) (.leaf 0x5938ddb))) (.fork (.fork (.leaf 0x4ec4915)
      (.leaf 0x69653b54d7935c29a4a1228409db)) (.leaf 0x160152b548f))) (.fork (.fork (.fork
      (.leaf 0x4f053bd) (.leaf 0x13bc4ec8b2e)) (.fork (.leaf 0x13c3446d085) (.leaf 0x190f))) (.fork
      (.fork (.leaf 0x190529a4a05) (.leaf
      (words [0x8f3d0cd042ce88ae, 0x9499496925849510, 0x7f551454394a8529, 0x864197b45ea964f5,
      0x1a66644990]))) (.leaf 0x26575ee57ad)))) (.fork (.fork (.fork (.fork (.leaf 0x3d14f41)
      (.leaf 0x4210ddc2cd09e0)) (.fork (.leaf 0x191339c4e03) (.leaf 0x190f38108b5))) (.fork (.fork
      (.leaf 0x49bca75) (.leaf 0x6949a506939a4c)) (.leaf 0x18fd593d5fd))) (.fork (.fork (.fork
      (.leaf 0x9f5e7d5) (.leaf 0x6939a4c4d3125b3974ddb)) (.leaf 0x14994d15331)) (.fork (.fork
      (.leaf 0x443cd15) (.leaf 0xd1a)) (.leaf 0x174857d0a07))))))

/-- A part of `db8_108`. -/
def db8_108_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ac8a5) (.leaf 0x8be22d084d)) (.fork
      (.leaf 0x15fd32c4c9d) (.leaf 0x19125939509))) (.fork (.fork (.leaf 0x1757)
      (.leaf 0x69494b14ef5338376cd1a2cd4a6b27ac8be)) (.leaf 0x16674efd33d))) (.fork (.fork (.fork
      (.leaf 0x444510d) (.leaf 0x57d0a07)) (.fork (.leaf 0x595cf43) (.leaf 0x14a6))) (.fork (.fork
      (.leaf 0x14a7281c9eb) (.leaf 0x52c4de5)) (.leaf 0x24f7597564f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb7) (.leaf 0x13c24ee13ae3cb4b34)) (.fork (.leaf 0x13b9399cddb) (.leaf 0x17bd)))
      (.fork (.fork (.leaf 0xc8527749ab) (.leaf 0x52c52644978e6829b0a6727809dd))
      (.leaf 0x17ad541d49f))) (.fork (.fork (.fork (.leaf 0x16565951652594164e)
      (.leaf 0x27c09ed97bc59a15144f00e713814d1f)) (.fork (.leaf 0x134547c51d3) (.leaf 0xcb7)))
      (.fork (.fork (.leaf 0x3d34b51)
      (.leaf 0x6959908640975b57e551053fd3b8423ce5e3468a6b2988a0922e88b8))
      (.leaf 0x529935232b88b1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a71)
      (.leaf 0x1a5c64212644440bbd)) (.fork (.leaf 0x19093454cb1) (.leaf 0x64118fb5964f433794b2e)))
      (.fork (.fork (.leaf 0x4d348af) (.leaf 0x1905380cd1132c0a69)) (.leaf 0x1a674f0d35f))) (.fork
      (.fork (.fork (.leaf 0x13ae4eb13aa4ea13a6) (.leaf 0x4468e723478a75)) (.fork
      (.leaf 0x12614435077) (.leaf 0x1912))) (.fork (.fork (.leaf 0x5ecca6d)
      (.leaf 0x3460d0e3410afc)) (.leaf 0x1a655edd75b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x39cce6f) (.leaf 0x17e05f591f32d308a4)) (.fork (.leaf 0x18ff3974e03)
      (.leaf 0x643ce0437948b5))) (.fork (.fork (.leaf 0x4444a6b) (.leaf 0x5959654594964e))
      (.leaf 0x17af596d5ed))) (.fork (.fork (.fork (.leaf 0x6975a59)
      (.leaf 0x13bd4ed511b376cd1a2cd4a7629ac9dd)) (.leaf 0x17b749ad1f1)) (.fork (.fork
      (.leaf 0x697cbc7) (.leaf 0x19083998d1a)) (.leaf 0xf4e3d109bf)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27749db) (.leaf 0x4d793544210b35)) (.fork (.leaf 0x175b32ecca7)
      (.leaf 0x191263f8e6638148b4))) (.fork (.fork (.leaf 0x93dc11b) (.leaf 0xd1a29ac9e0))
      (.leaf 0x17b74ef534b))) (.fork (.fork (.fork (.leaf 0x498525f) (.leaf 0x54214fe3cdcb3a))
      (.fork (.leaf 0x5eccf4d) (.leaf 0x1a4d))) (.fork (.fork (.leaf 0x593ca5d)
      (.leaf 0x693d4ff52b4d0732e8cb8)) (.leaf 0x19355f8574b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x376cdd7) (.leaf 0x190c64098f83d548ae)) (.fork (.leaf 0x15013974de5) (.leaf 0xb4d)))
      (.fork (.fork (.leaf 0x3834a13) (.leaf 0xd1a27809db)) (.leaf 0x1a4d53f54ad))) (.fork (.fork
      (.fork (.leaf 0x63fd8fb) (.leaf 0x13bd4d68e713834ddb)) (.fork (.leaf 0x15ed47c51e7)
      (.leaf 0x1103))) (.fork (.fork (.leaf 0x149f2d4cb3f) (.leaf 0x63fd5103998d1a))
      (.leaf 0x15064ec925e3438915))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d48b502d38b4c)
      (.leaf 0x39c8e683978db9)) (.fork (.leaf 0x1353380cddb) (.leaf 0xa5f))) (.fork (.fork
      (.leaf 0x5414915) (.leaf 0x99557ac4ed5268498125e399cd18342ca7729c0a6929849e0))
      (.leaf 0x1657540d495))) (.fork (.fork (.fork (.leaf 0x52c54ad) (.leaf 0x3d38f44)) (.fork
      (.leaf 0x165b442d093) (.leaf 0x13b8))) (.fork (.fork (.leaf 0x1a53298ca13)
      (.leaf 0x1a6054393b84cf4e723998e033794d1e3468cb029d8a61)) (.leaf 0x2657940e4f9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4211082420107e) (.leaf 0x498110c3990d102ef0a68245011b)) (.fork
      (.leaf 0x1a5d39a4e0f) (.leaf 0x135d))) (.fork (.fork (.leaf 0x135928349db)
      (.leaf 0xd1a2cb89e0)) (.leaf 0x190359655fd))) (.fork (.fork (.fork (.leaf 0x13db)
      (.leaf 0x1a604f0926e3834de732eca6b)) (.leaf 0x15fd4d55341)) (.fork (.fork
      (.leaf 0x120732dcc7b) (.leaf 0x18fa5424de5)) (.leaf 0x5e9165049511003960a63))))))

/-- A part of `db8_108`. -/
def db8_108_2 : Bank ℕ :=
  .fork db8_108_0 db8_108_1

/-- A part of `db8_108`. -/
def db8_108_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21d0872)
      (.leaf 0x5ee966649a911639b8a77)) (.fork (.leaf 0x14ad32d4c8d) (.leaf 0x19355d411fd47ccf43)))
      (.fork (.fork (.leaf 0x596c11b) (.leaf 0xb3a2cc0afe)) (.leaf 0x165d4ed533d))) (.fork (.fork
      (.fork (.leaf 0x441d105) (.leaf 0x53f1254341090b)) (.fork (.leaf 0x13333cdcf2d)
      (.leaf 0xb3f))) (.fork (.fork (.leaf 0x13c329dc9e1) (.leaf 0x52794944238de5))
      (.leaf 0x1a595965607)))) (.fork (.fork (.fork (.fork (.leaf 0x32c0cae32b0caa)
      (.leaf 0x13be4ed13aa3cacb30)) (.fork (.leaf 0x13ad3974ddd) (.leaf 0x125b))) (.fork (.fork
      (.leaf 0x25012474909) (.leaf 0x2cfc9e0)) (.leaf 0x175b52cd49f))) (.fork (.fork (.fork
      (.leaf 0x57b95ec) (.leaf 0x3830e02)) (.fork (.leaf 0x9f0511b) (.leaf 0xd10))) (.fork (.fork
      (.leaf 0xd192f14afd) (.leaf 0x134b3834d1a)) (.leaf 0xde63770861))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29b4a67) (.leaf 0x1a5864112604430bbb)) (.fork (.leaf 0x18fb341ccad)
      (.leaf 0x63f9659594d5f83d0cddb))) (.fork (.fork (.leaf 0x110d2454875) (.leaf 0x190c64088ae))
      (.leaf 0x1a574ecd359))) (.fork (.fork (.fork (.leaf 0x4d4d351) (.leaf 0x64d11fd28088ae))
      (.fork (.leaf 0x11df422d077) (.leaf 0x13b3))) (.fork (.fork (.leaf 0x5eaca61)
      (.leaf 0x3468b2e)) (.leaf 0x1a615ee5755)))) (.fork (.fork (.fork (.fork (.leaf 0x39a4e65)
      (.leaf 0xfee3f90f23)) (.fork (.leaf 0x151539c4de7) (.leaf 0x13404210ddb))) (.fork (.fork
      (.leaf 0x42349eb) (.leaf 0x540950053f94fc)) (.leaf 0x2655543d50d))) (.fork (.fork (.fork
      (.leaf 0x694da4f) (.leaf 0x54513c049ad11b39c4d1f29d89bf)) (.leaf 0x17a549551f1)) (.fork
      (.fork (.leaf 0x17b12ef4b4f) (.leaf 0xcbb2cbc8bf)) (.leaf 0xb522d209a1)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x26a89a8) (.leaf 0xe0e3810b09)) (.fork
      (.leaf 0x1659344cc9d) (.leaf 0x16525938f43))) (.fork (.fork (.leaf 0x695411b)
      (.leaf 0x5eb56665991517541d492524089a)) (.leaf 0x17b94ef5345))) (.fork (.fork (.fork
      (.leaf 0x4965255) (.leaf 0x643926a4458bc7)) (.fork (.leaf 0x5eacf4d) (.leaf 0x18ff))) (.fork
      (.fork (.leaf 0x57d4a03) (.leaf 0x5938e043468b2e)) (.leaf 0x190d5edd751)))) (.fork (.fork
      (.fork (.fork (.leaf 0x347cd19) (.leaf 0x5ee97b05e98f4f2d388a6)) (.fork (.leaf 0x14b1383cde5)
      (.leaf 0x8a7))) (.fork (.fork (.leaf 0x380ca07)
      (.leaf 0x4ef533839c8e69380cd1a342ca7628409e0)) (.leaf 0x1907542d4a7))) (.fork (.fork (.fork
      (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x1a5869388ba)) (.fork (.leaf 0x14ad48151dd)
      (.leaf 0x11d5))) (.fork (.fork (.leaf 0x13b52ef4b31) (.leaf 0x57f55103998d1a))
      (.leaf 0x15024eb925a342890b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cecb39)
      (.leaf 0xd1a3440d063194afe)) (.fork (.leaf 0x6ee4d1f) (.leaf 0x164e2cb88bf))) (.fork (.fork
      (.leaf 0x529c8b5) (.leaf 0x93e510d2984915)) (.leaf 0x164f53f5493))) (.fork (.fork (.fork
      (.leaf 0x149e527149a5261496) (.leaf 0xe7239a0e5e)) (.fork (.leaf 0x1507442d089)
      (.leaf 0x13aa))) (.fork (.fork (.leaf 0x190929b4a09) (.leaf 0x13b94cf4f4329d89e1))
      (.leaf 0x24f964158fb)))) (.fork (.fork (.fork (.fork (.leaf 0x3d3cf4d)
      (.leaf 0x3810cb028208b4)) (.fork (.leaf 0x1a533974e0d) (.leaf 0x8be))) (.fork (.fork
      (.leaf 0x4cfc9e1) (.leaf 0x13bd39c4ddb27749be)) (.leaf 0x190559755f9))) (.fork (.fork (.fork
      (.leaf 0x1357) (.leaf 0x1a4e4ef534c496ce5d376cd1f29ac9dd)) (.leaf 0x15114ef5331)) (.fork
      (.fork (.leaf 0x11df323cc7b) (.leaf 0x4d4cf43)) (.leaf 0x175257f8a11))))))

/-- A part of `db8_108`. -/
def db8_108_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48b1) (.leaf 0xa1228209a1)) (.fork
      (.leaf 0x1653341cc99) (.leaf 0x644d8fe63f564e57e4f43))) (.fork (.fork (.leaf 0x17bb)
      (.leaf 0x3790dda)) (.leaf 0x17a74ead347))) (.fork (.fork (.fork (.leaf 0x47511d2)
      (.leaf 0x166649a911639b8a73)) (.fork (.leaf 0x5964f41) (.leaf 0xe0f))) (.fork (.fork
      (.leaf 0x1507299c9e5) (.leaf 0x18fb53fd4a85298e03341ccb0)) (.leaf 0x24f95975653)))) (.fork
      (.fork (.fork (.fork (.leaf 0x342cd05) (.leaf 0x151054194fc3cdcb38)) (.fork
      (.leaf 0x13c339c4ddb) (.leaf 0x1353))) (.fork (.fork (.leaf 0xd0f299c9a9)
      (.leaf 0x24f754313b8499125e4428e62299811d)) (.leaf 0x17bf545d49f))) (.fork (.fork (.fork
      (.leaf 0x599d665) (.leaf 0x134c380cddb27749be)) (.fork (.leaf 0x135b481d1d5) (.leaf 0xcb4)))
      (.fork (.fork (.leaf 0x423cb3d) (.leaf 0x695990857e550c54214a84ee0e5e3834d1a29a8a62))
      (.leaf 0x52c135c32e08bb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bf8afc)
      (.leaf 0x1a6064312684450bc7)) (.fork (.leaf 0x1a4d3414cb5) (.leaf 0x63f964e))) (.fork (.fork
      (.leaf 0x4d748bf) (.leaf 0x4ed13b2399cddb)) (.leaf 0x26574efd3b5))) (.fork (.fork (.fork
      (.leaf 0x4ee53b3) (.leaf 0x3468d103418afe)) (.fork (.leaf 0x13b54435081) (.leaf 0xe73)))
      (.fork (.fork (.leaf 0x5edca77) (.leaf 0x1a67697175b52b54993d3ce663794a6c284c8be))
      (.leaf 0x25015edd7a7)))) (.fork (.fork (.fork (.fork (.leaf 0x3c88f20)
      (.leaf 0x9f5a7cc49aca76)) (.fork (.leaf 0x1909399ce03)
      (.leaf 0x640d3c24d1526a4980e0f3438cbb))) (.fork (.fork (.leaf 0x496ca61)
      (.leaf 0x5ea97a85e997a4)) (.leaf 0x18fb594d5f9))) (.fork (.fork (.fork (.leaf 0x940a500)
      (.leaf 0x69398fa4959102)) (.leaf 0x265549a525f)) (.fork (.fork (.leaf 0x26552f14bbb)
      (.leaf 0x346811d)) (.leaf 0x149e525108e37989e5)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2820a062810a02) (.leaf 0x52c94a84238b3f)) (.fork (.leaf 0x17ad343cca7)
      (.leaf 0x18fe63ed64e57e4f4d))) (.fork (.fork (.leaf 0x32bc8b5)
      (.leaf 0x5ec1665597965c5969511543549249b910c3990a69)) (.leaf 0x18fd4eb5353))) (.fork (.fork
      (.fork (.leaf 0x49ad269) (.leaf 0x17b05e98f4f2d388a6)) (.fork (.leaf 0x5edcf49)
      (.leaf 0x1a57))) (.fork (.fork (.leaf 0x5964a69)
      (.leaf 0x1a5869319125edd50652513b249b92603444a0927848b4)) (.leaf 0x1a5d5eb5755)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3834e09) (.leaf 0x1a626961a4e3d748ba)) (.fork
      (.leaf 0x150b399cde5) (.leaf 0x1759))) (.fork (.fork (.leaf 0x397ca61)
      (.leaf 0x4d7935c4d69358)) (.leaf 0x1a5d54354b3))) (.fork (.fork (.fork (.leaf 0x6425905)
      (.leaf 0x380ccb032b0caa)) (.fork (.leaf 0x164f49551e9) (.leaf 0x1075))) (.fork (.fork
      (.leaf 0x57d4b49) (.leaf 0x69398fa57e55114ebd26e3974d1a3428cba))
      (.leaf 0x15124ef926a346891d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ef0bba)
      (.leaf 0x44691104418f19)) (.fork (.leaf 0x1353380cddd) (.leaf 0xf45))) (.fork (.fork
      (.leaf 0x160722fc8a1) (.leaf 0x4ed526e49a110d4418a7029b0a6a299c9e0)) (.leaf 0x16595425493)))
      (.fork (.fork (.fork (.leaf 0x540d4fd) (.leaf 0x54593c249b8d1e)) (.fork (.leaf 0x17a7440d09f)
      (.leaf 0x111a))) (.fork (.fork (.leaf 0x1a5d29aca11)
      (.leaf 0x1a5359655104ed511039a0d1a3438a6c27848ab)) (.leaf 0x9ea2780843)))) (.fork (.fork
      (.fork (.fork (.leaf 0x423d08d) (.leaf 0x12684450e6c3460bc429c091c)) (.fork
      (.leaf 0x1a6539c4e0f) (.leaf 0xde5))) (.fork (.fork (.leaf 0x13af298c9e1)
      (.leaf 0x14fc4950d04)) (.leaf 0x1a4f594d603))) (.fork (.fork (.fork (.leaf 0x14af)
      (.leaf 0x13514ce0f4d2cd4a1028188b5)) (.leaf 0x164f4ebd33d)) (.fork (.fork
      (.leaf 0x135132b4c85) (.leaf 0x1a6763ed509)) (.leaf 0x5eb965a497910a3988a69))))))

/-- A part of `db8_108`. -/
def db8_108_5 : Bank ℕ :=
  .fork db8_108_3 db8_108_4

/-- A part of `db8_108`. -/
def db8_108_6 : Bank ℕ :=
  .fork db8_108_2 db8_108_5

/-- A part of `db8_108`. -/
def db8_108_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213084a) (.leaf 0x17b65988a75)) (.fork
      (.leaf 0x14a332acc8d) (.leaf 0x150952c0cbb))) (.fork (.fork (.leaf 0x1651)
      (.leaf 0x3d0ce0e32eca1228408bf)) (.leaf 0x16594edd33d))) (.fork (.fork (.fork
      (.leaf 0x441d101) (.leaf 0x52a88bd)) (.fork (.leaf 0x27d73a6ce73) (.leaf 0xde6))) (.fork
      (.fork (.leaf 0x13bf29cc9dd) (.leaf 0x14b0423ce713468b3f2ce8b312cb8afd))
      (.leaf 0x1a595975603)))) (.fork (.fork (.fork (.fork (.leaf 0x3270c9a3260c96)
      (.leaf 0x49b92644968f23)) (.fork (.leaf 0x13ad397cddb) (.leaf 0x1105))) (.fork (.fork
      (.leaf 0x24f7244c909) (.leaf 0x545950c5408b3e)) (.leaf 0x174b528d499))) (.fork (.fork (.fork
      (.leaf 0x15165451512544150e) (.leaf 0x4ef93b44ea8b30)) (.fork (.leaf 0x2655445510b)
      (.leaf 0x126a))) (.fork (.fork (.leaf 0xd052ec4afd) (.leaf 0xd1a27848a0))
      (.leaf 0xde6377085f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca61)
      (.leaf 0x1a5263f925a4418bb3)) (.fork (.leaf 0x17b7346cca7)
      (.leaf 0x17504ef53514d2933d479cf43380ccb031e4a76276c8ae))) (.fork (.fork (.leaf 0x3d348ab)
      (.leaf 0x995650193e491d)) (.leaf 0x19134f0d355))) (.fork (.fork (.fork
      (.leaf 0x13544d493504d3934c) (.leaf 0x5a311e72d0889a)) (.fork (.leaf 0x9f2cfe5)
      (.leaf 0xe67))) (.fork (.fork (.leaf 0x5d4ca13)
      (.leaf 0x24f9696565d595d6013444d083410cba32e0c9a)) (.leaf 0x1a5b5eb575b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x39a4e63) (.leaf 0xe9a3a40dcf)) (.fork (.leaf 0x151539ccde5)
      (.leaf 0x2cbc8b5))) (.fork (.fork (.leaf 0x39cca75) (.leaf 0x52a14a652914a2))
      (.leaf 0x250154454fd))) (.fork (.fork (.fork (.leaf 0x693da4d) (.leaf 0x32e8cb0))
      (.leaf 0x166749ad1e9)) (.fork (.fork (.leaf 0x5d4cb53) (.leaf 0x1a605eb575b22e88b8))
      (.leaf 0x8aa2280843)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247891c)
      (.leaf 0xe0e3810b07)) (.fork (.leaf 0x1659343cc9d) (.leaf 0x191363f98fd59395f9))) (.fork
      (.fork (.leaf 0x192b) (.leaf 0x108539c4d1a29aca0f27808bf)) (.leaf 0x17b54ee534b))) (.fork
      (.fork (.fork (.leaf 0x49692584959254) (.leaf 0x69312544400bb3)) (.fork (.leaf 0x59a4f45)
      (.leaf 0xcbb))) (.fork (.fork (.leaf 0x151529d49eb) (.leaf 0x164e53fce043468b2e))
      (.leaf 0x19055eb5751)))) (.fork (.fork (.fork (.fork (.leaf 0x3478d1c3468d18)
      (.leaf 0x5ed97ac5e88f4d)) (.fork (.leaf 0x14a7380cde7) (.leaf 0xd05))) (.fork (.fork
      (.leaf 0x37949e9) (.leaf 0x13bd34689e0276c8a1)) (.leaf 0x1903541d4a3))) (.fork (.fork (.fork
      (.leaf 0x5e9d7a5) (.leaf 0x1a5f)) (.fork (.leaf 0x149947c51dd) (.leaf 0x1206))) (.fork (.fork
      (.leaf 0x4d4cb35) (.leaf 0x1a5c693990863e9665594d2544469110))
      (.leaf 0x14fc4ea1254341090b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cd4b31)
      (.leaf 0x29d8a6c29889bf)) (.fork (.leaf 0x1a613464cb5) (.leaf 0x164e38108b5))) (.fork (.fork
      (.leaf 0x525c8ab) (.leaf 0xd1a29b0a69298c9e0)) (.leaf 0x164f53f5491))) (.fork (.fork (.fork
      (.leaf 0x4f0d3bf) (.leaf 0x126e499125a)) (.fork (.leaf 0x14ff440d08b) (.leaf 0xe68))) (.fork
      (.fork (.leaf 0x190129aca09)
      (.leaf 0x1a6664498fa545150e52b54a852993c24ed126e4969256423cd042bf08b0))
      (.leaf 0x26575edd7af)))) (.fork (.fork (.fork (.fork (.leaf 0x3d38f4c3d28f48)
      (.leaf 0x3d10c9c2d208a0)) (.fork (.leaf 0x191339cce05) (.leaf 0xe04376c8be))) (.fork (.fork
      (.leaf 0x4ce49dd) (.leaf 0x9f5a7d49f427ce)) (.leaf 0x1901596d5f9))) (.fork (.fork (.fork
      (.leaf 0x1343) (.leaf 0x18f7)) (.leaf 0x15074ecd331)) (.fork (.fork (.leaf 0x446cd1d)
      (.leaf 0xd1f)) (.leaf 0x5d5160048110b03820a0f))))))

/-- A part of `db8_108`. -/
def db8_108_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae) (.leaf 0xa12282099f))
      (.fork (.leaf 0x160332dcc99) (.leaf 0x1509))) (.fork (.fork (.leaf 0x5eb411b)
      (.leaf 0x13bd4ce0ddb3468b352cc0a6b27ac8be)) (.leaf 0x17514d5534b))) (.fork (.fork (.fork
      (.leaf 0x446d115) (.leaf 0x5938a61)) (.fork (.leaf 0x5954f45) (.leaf 0xe03))) (.fork (.fork
      (.leaf 0x150129849eb) (.leaf 0x164e53f0d1a2d20b2e)) (.leaf 0x24f9596d64f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3428d083418d04) (.leaf 0x151254214fe3cd4b3a)) (.fork
      (.leaf 0x13c139c4ddb) (.leaf 0xb49))) (.fork (.fork (.leaf 0xcb528349a9)
      (.leaf 0xd1a29b09e0)) (.leaf 0x17b95445499))) (.fork (.fork (.fork (.leaf 0x597565b)
      (.leaf 0x2820a0426f899f)) (.fork (.leaf 0x135147f51d5) (.leaf 0xc78))) (.fork (.fork
      (.leaf 0x4214b33) (.leaf 0x160357e51e9)) (.leaf 0x52a135432c08b5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x29dca75) (.leaf 0x1a62643926a4458bc5)) (.fork (.leaf 0x190f346ccad)
      (.leaf 0x18fe3998de53454b2f29808b4))) (.fork (.fork (.leaf 0x4d348b5)
      (.leaf 0x6959912644190e63e93b439a0e033450cb029b0a6922c011d)) (.leaf 0x25034efd3ab))) (.fork
      (.fork (.fork (.leaf 0x13b84ed93b44ec93b0) (.leaf 0x17d644c8e8a)) (.fork
      (.leaf 0x13af441d085) (.leaf 0x17be))) (.fork (.fork (.leaf 0x5edca71)
      (.leaf 0x53f93aa4958d06)) (.leaf 0x24f95ec57a7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a44e8b) (.leaf 0x193464a91fd28088ae)) (.fork (.leaf 0x18ff397ce05)
      (.leaf 0x64217ae54093b84ec9261379cd0e32ecb3e27ac11d))) (.fork (.fork (.leaf 0x446ca75)
      (.leaf 0x5d4174e5d3174a)) (.leaf 0x18ab580d5f9))) (.fork (.fork (.fork (.leaf 0x699da61)
      (.leaf 0x69393bd4ed4e713834ddb)) (.leaf 0x18a948151fb)) (.fork (.fork (.leaf 0x24f92ef4bb3)
      (.leaf 0x3998d1a)) (.leaf 0x4d1133a474907e37589dd)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27a89e827989e4) (.leaf 0x52b14a247710883cd0b3b)) (.fork (.leaf 0x17ad3454ca3)
      (.leaf 0x14b05299352423108232ec8bf))) (.fork (.fork (.leaf 0x27d3) (.leaf 0x9e022d48a1))
      (.leaf 0x17bf4f0d34b))) (.fork (.fork (.fork (.leaf 0x498d261) (.leaf 0x16645968f452d0889a))
      (.fork (.leaf 0x5eb4f4f) (.leaf 0x1a58))) (.fork (.fork (.leaf 0x593ca63)
      (.leaf 0x1a4f5960f433838a1228408bf)) (.leaf 0x1a5d5eb5753)))) (.fork (.fork (.fork (.fork
      (.leaf 0x379cde5) (.leaf 0x191264218fe3d548b4)) (.fork (.leaf 0x1503397cde7) (.leaf 0x174f)))
      (.fork (.fork (.leaf 0x3974a61) (.leaf 0x4d293484d19344)) (.leaf 0x1a57541d4ad))) (.fork
      (.fork (.fork (.leaf 0x6415903) (.leaf 0x69719084991110)) (.fork (.leaf 0x15f947f51e9)
      (.leaf 0x1100))) (.fork (.fork (.leaf 0x52acb3f) (.leaf 0x175034688b5))
      (.leaf 0x150c4ee12643450915))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d4cb4f)
      (.leaf 0x39c8e683978dbb)) (.fork (.leaf 0x1355380cddb) (.leaf 0xf3f))) (.fork (.fork
      (.leaf 0x543c91f) (.leaf 0x59613b5497910d399ca61278011b)) (.leaf 0x165b541d48f))) (.fork
      (.fork (.fork (.leaf 0x150254014fe53f14fa) (.leaf 0x13b1)) (.fork (.leaf 0x1667445d095)
      (.leaf 0x1084))) (.fork (.fork (.leaf 0x1a57299ca0d) (.leaf 0x150f)) (.leaf 0x9ea2780841))))
      (.fork (.fork (.fork (.fork (.leaf 0x4215083) (.leaf 0x497910a3988d0e2ee8a66244811d)) (.fork
      (.leaf 0x1a6539cce0d) (.leaf 0x175b))) (.fork (.fork (.leaf 0x13ab297c9dd)
      (.leaf 0x3794b3e2ce8b38)) (.leaf 0x190759655fd))) (.fork (.fork (.fork (.leaf 0x149b)
      (.leaf 0x699d90d4ef5351380cd1c3468cb0)) (.leaf 0x16534ebd339)) (.fork (.fork
      (.leaf 0x125f343cc79) (.leaf 0x63ed7b454254ac52893aa4d1d2643960d0e32d8a63))
      (.leaf 0x5eb965a497910a3988a67))))))

/-- A part of `db8_108`. -/
def db8_108_9 : Bank ℕ :=
  .fork db8_108_7 db8_108_8

/-- A part of `db8_108`. -/
def db8_108_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489d) (.leaf 0x17d65a091323a28a91))
      (.fork (.leaf 0x15093444c8f) (.leaf 0x54254b1))) (.fork (.fork (.leaf 0x1683)
      (.leaf 0x1a4c4ef53384230ddb3468b352cc0a6b)) (.leaf 0x16594ed5341))) (.fork (.fork (.fork
      (.leaf 0x443510b) (.leaf 0x4ef926a346891f)) (.fork (.leaf 0x593cf41) (.leaf 0x108d))) (.fork
      (.fork (.leaf 0x525c9eb) (.leaf 0x593d4953468c9d2ce8afe29d89e1)) (.leaf 0x1a615995601))))
      (.fork (.fork (.fork (.fork (.leaf 0x32c4caf) (.leaf 0x13bc4ec93a83cb4b2e)) (.fork
      (.leaf 0x13b7399cddb) (.leaf 0x17b3))) (.fork (.fork (.leaf 0x26552474913)
      (.leaf 0x27909da26f09a8)) (.leaf 0x17ad5435499))) (.fork (.fork (.fork (.leaf 0x57f55f9)
      (.leaf 0x4d4cddb)) (.fork (.leaf 0x133147751d3) (.leaf 0xc7b))) (.fork (.fork
      (.leaf 0x3d0cb47) (.leaf 0x5440e5d380cd1a)) (.leaf 0x526934647c8f4a32888ab))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29b4a6b) (.leaf 0x1a56640925e4428bbd)) (.fork
      (.leaf 0x1903343ccab) (.leaf 0x4d44f43380cde5))) (.fork (.fork (.leaf 0x4cfc8a1)
      (.leaf 0x644d8fa22c08ae)) (.leaf 0x1a5d4ee535f))) (.fork (.fork (.fork
      (.leaf 0x135e4d7135a4d61356) (.leaf 0x3fb8fe4)) (.fork (.leaf 0x12554405075) (.leaf 0xe70)))
      (.fork (.fork (.leaf 0x5eb4a69) (.leaf 0x126a4981256)) (.leaf 0x1a675edd755)))) (.fork (.fork
      (.fork (.fork (.leaf 0x39cce6d) (.leaf 0x168c5a091e72d0889a)) (.fork (.leaf 0x18fd3974e03)
      (.leaf 0x126b38108b5))) (.fork (.fork (.leaf 0x441ca61) (.leaf 0x57f15fa57e15f4))
      (.leaf 0x175558055ed))) (.fork (.fork (.fork (.leaf 0x6965a57)
      (.leaf 0xf433810cb12840a06280c8b5)) (.leaf 0x17af497d1f1)) (.fork (.fork (.leaf 0x63dcbb3)
      (.leaf 0x599d3c24f013aa4cf526b479d11a446110d4210b2f)) (.leaf 0xf4e3d109bd)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0x4d713524208b2f)) (.fork
      (.leaf 0x174d32b4ca3) (.leaf 0x18fb57f0f4d39c4e04))) (.fork (.fork (.leaf 0x1a63)
      (.leaf 0x4d290842d249e0)) (.leaf 0x17b74ef5349))) (.fork (.fork (.fork (.leaf 0x496d257)
      (.leaf 0x4ef13b23cb4b2e)) (.fork (.leaf 0x5eb4f49) (.leaf 0x14b2))) (.fork (.fork
      (.leaf 0x57eca09) (.leaf 0xe043468b2e)) (.leaf 0x19115edd751)))) (.fork (.fork (.fork (.fork
      (.leaf 0x36e8db8) (.leaf 0x190e64118fa3d4c8b0)) (.fork (.leaf 0x14ab3834de7) (.leaf 0x1497)))
      (.fork (.fork (.leaf 0x3814a07) (.leaf 0x54413bc49a0d18)) (.leaf 0x190954354a9))) (.fork
      (.fork (.fork (.leaf 0x62a98a8) (.leaf 0xddb2cc49e0)) (.fork (.leaf 0x1507497d1dd)
      (.leaf 0x11d2))) (.fork (.fork (.leaf 0x13bf2f1cb31)
      (.leaf 0x642175b59495f954254a94ee135f4d4cd1a)) (.leaf 0x15084ed12603440913))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d24b43) (.leaf 0xd1a3440d06319cafe)) (.fork (.leaf 0x7984d1f)
      (.leaf 0x164e))) (.fork (.fork (.leaf 0x52c48bf) (.leaf 0x1a594ed4e0d376ca6928409db))
      (.leaf 0x164f53f5495))) (.fork (.fork (.fork (.leaf 0x52a54a3) (.leaf 0x111a4441106)) (.fork
      (.leaf 0x150d444508f) (.leaf 0x149f))) (.fork (.fork (.leaf 0x191329dca09)
      (.leaf 0x52b4d1a27848a0)) (.leaf 0x24f96965a4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d78f5c) (.leaf 0x12564408e5a3418bb2297890a)) (.fork (.leaf 0x1a5b399ce0d)
      (.leaf 0x8bb))) (.fork (.fork (.leaf 0x135128149dd) (.leaf 0x3974d1a2cb89e0))
      (.leaf 0x190159655fd))) (.fork (.fork (.fork (.leaf 0x4ecc11b)
      (.leaf 0x4ef4ddb3468b352cc0a6b27ac9dd)) (.leaf 0x15fd4d45339)) (.fork (.fork
      (.leaf 0x11fb32acc79) (.leaf 0x59395093794b2e)) (.leaf 0x5ea165449611043970a5f))))))

/-- A part of `db8_108`. -/
def db8_108_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9) (.leaf 0xcba32c0afd)) (.fork
      (.leaf 0x164f341cc9d) (.leaf 0xe713834de5))) (.fork (.fork (.leaf 0x18f9) (.leaf
      (words [0x1a32e8cb829d0a0f, 0x8e713814ddb3470d, 0xecd33d4991262445, 0x15ef16684f093bc4,
      0x27c09ed9a6]))) (.leaf 0x17af4ecd345))) (.fork (.fork (.fork (.leaf 0x47a11e6)
      (.leaf 0x166649a911639b8a77)) (.fork (.leaf 0x5984f43) (.leaf 0x135f))) (.fork (.fork
      (.leaf 0x150529ac9eb) (.leaf 0x1505)) (.leaf 0x2655599565b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3450d123440d0e) (.leaf 0x151654315023cdcb3e)) (.fork (.leaf 0x13c339ccddd)
      (.leaf 0xa75))) (.fork (.fork (.leaf 0xd1929c49a9) (.leaf 0x4ce126134689e0))
      (.leaf 0x18fb53fd4a5))) (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748) (.leaf 0x2d48b48))
      (.fork (.leaf 0x13b549851d5) (.leaf 0x1089))) (.fork (.fork (.leaf 0x13452d34b2f)
      (.leaf 0x69312573974d0a)) (.leaf 0x52c935e32e88bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c20b06) (.leaf 0x1a66644926e4468bc7)) (.fork (.leaf 0x1a53342ccbb)
      (.leaf 0xe723978a60))) (.fork (.fork (.leaf 0x4e9c90b) (.leaf 0xe6629b0a6a))
      (.leaf 0x15ed526548f))) (.fork (.fork (.fork (.leaf 0x13c24f013be4ef13ba)
      (.leaf 0x995d7b7497910a3988a6a)) (.fork (.leaf 0x13bd445507f) (.leaf 0x13b5))) (.fork (.fork
      (.leaf 0x18ff298ca09) (.leaf 0x1a5363e8e0f32eca13)) (.leaf 0x26555ef57ad)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3cd8f34) (.leaf 0x9f2a7b689721087ed1d0c6ee191059a13c0)) (.fork
      (.leaf 0x191139c4e03) (.leaf 0x4f04ddb))) (.fork (.fork (.leaf 0x498ca6d)
      (.leaf 0x18fe63f18fa)) (.leaf 0x18ff593d5f9))) (.fork (.fork (.fork (.leaf 0x9f367cb)
      (.leaf 0x1a4d4ef53ab376cd1a2cd4a7629ac9dd)) (.leaf 0x9f5526f)) (.fork (.fork
      (.leaf 0xf353234c65) (.leaf 0x5420d1a)) (.leaf 0x5d415fc3810a03)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2848a102838a0c) (.leaf 0x1a4e63e92564408bb1)) (.fork
      (.leaf 0x17b7347cca1) (.leaf 0x18fe59395f9))) (.fork (.fork (.leaf 0x32e48bf)
      (.leaf 0x644990863f88b4)) (.leaf 0x19054ed5351))) (.fork (.fork (.fork (.leaf 0x49bd26b)
      (.leaf 0x64319023d548ae)) (.fork (.leaf 0x5ef4f4d) (.leaf 0x11d))) (.fork (.fork
      (.leaf 0x5984a6b) (.leaf 0x6960f4d3468b2e)) (.leaf 0x1a555eb575b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x397ce59) (.leaf 0x1a606959a4c3d7c8b8)) (.fork (.leaf 0x150d399cde5)
      (.leaf 0x64495104ef111a383cde5))) (.fork (.fork (.leaf 0x399ca6d) (.leaf 0x4ee13b64ed13b2))
      (.leaf 0x1a67543d4ad))) (.fork (.fork (.fork (.leaf 0x643d90d)
      (.leaf 0x57d13514ce0f4d2cd4a1028188b5)) (.fork (.leaf 0x165b497d1e7) (.leaf 0x1076))) (.fork
      (.fork (.leaf 0x5814b49) (.leaf 0x1a4c6449908594951154295084cf511a3990d1a3418cba29d4a6d))
      (.leaf 0x15104ef1268346091f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3198c64)
      (.leaf 0x49a92604958f21)) (.fork (.leaf 0x135d383cddb) (.leaf 0xf4e))) (.fork (.fork
      (.leaf 0x175b22fc8ab) (.leaf 0x4ed526b4434a7529b0a6a299c9e0)) (.leaf 0x16595425495))) (.fork
      (.fork (.fork (.leaf 0x150c54295085419504) (.leaf 0x13a7)) (.fork (.leaf 0x17b1443509f)
      (.leaf 0x1117))) (.fork (.fork (.leaf 0x1a5b29aca13) (.leaf 0x3998d1a27848a0))
      (.leaf 0x2ce8b302bf884b)))) (.fork (.fork (.fork (.fork (.leaf 0x427909c)
      (.leaf 0xa1028188aa2280841)) (.fork (.leaf 0x7ed4e71) (.leaf 0xddd))) (.fork (.fork
      (.leaf 0x13b529a49dd) (.leaf 0x52c13bc423ce713468b3f2ce8b312cb8afd)) (.leaf 0x1a4f593d607)))
      (.fork (.fork (.fork (.leaf 0x542411d) (.leaf 0x3d30f42)) (.leaf 0x164f4ead33f)) (.fork
      (.fork (.leaf 0x135b32dcc85) (.leaf 0x63ed509529ccba)) (.leaf 0x17ac5960a6b))))))

/-- A part of `db8_108`. -/
def db8_108_12 : Bank ℕ :=
  .fork db8_108_10 db8_108_11

/-- A part of `db8_108`. -/
def db8_108_13 : Bank ℕ :=
  .fork db8_108_9 db8_108_12

/-- A part of `db8_108`. -/
def db8_108_14 : Bank ℕ :=
  .fork db8_108_6 db8_108_13

/-- A part of `db8_108`. -/
def db8_108_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2108840)
      (.leaf 0x5ee966649a911639b8a73)) (.fork (.leaf 0x13bf346cc85) (.leaf 0x63ed509))) (.fork
      (.fork (.leaf 0x15ff) (.leaf 0x1a5d4ef535b446ce0e376cd1a29ac8ba)) (.leaf 0x16594ecd33d)))
      (.fork (.fork (.fork (.leaf 0x440d101) (.leaf 0x4d308b3)) (.fork (.leaf 0x8ec4e71)
      (.leaf 0xb34))) (.fork (.fork (.leaf 0x13bd29c49db) (.leaf 0x52c126b3d0ce71347cb3f2cc49e1))
      (.leaf 0x1a57596d601)))) (.fork (.fork (.fork (.fork (.leaf 0x3238c8c)
      (.leaf 0x49a92604958f23)) (.fork (.leaf 0x13ad3974ddb) (.leaf 0xe5f))) (.fork (.fork
      (.leaf 0x1901244c8b5) (.leaf 0x12604434d1a29b09e0)) (.leaf 0x166b545d495))) (.fork (.fork
      (.fork (.leaf 0x5435509) (.leaf 0x376ca6b297c9dd)) (.fork (.leaf 0x24f94435103)
      (.leaf 0x1261))) (.fork (.fork (.leaf 0x1a6729dca13) (.leaf
      (words [0xe53468cb022b88ab, 0x15094ead106380cd, 0xd41658593d517544, 0x6644990864197aa5,
      0x6999a5]))) (.leaf 0xde4376885f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca5f)
      (.leaf 0x1a4e63e92564408bb3)) (.fork (.leaf 0x17b73464ca7)
      (.leaf 0x59653be4ea934a4d010843770b5327809de))) (.fork (.fork (.leaf 0x3d348a9)
      (.leaf 0x69498fe4969106)) (.leaf 0x190f4efd351))) (.fork (.fork (.fork
      (.leaf 0x134a4d213464d11342) (.leaf 0x4f911d32cb89da)) (.fork (.leaf 0x5ef4f4f)
      (.leaf 0x11a))) (.fork (.fork (.leaf 0x5d3ca09)
      (.leaf 0x64258fb599965c59695fa57d0f452d1089c)) (.leaf 0x1a595eb575b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x399ce63) (.leaf 0xe9a3a40dcd)) (.fork (.leaf 0x151539c4de5)
      (.leaf 0x190f380cd0f32c08ae))) (.fork (.fork (.leaf 0x39c4a77) (.leaf 0x527949c5261496))
      (.leaf 0x24f954254ff))) (.fork (.fork (.fork (.leaf 0x1a526941a4e6931a4a)
      (.leaf 0x1a5c6961a524ef511b376cd1a2cd4a7629ac9dd)) (.leaf 0x166549a51e7)) (.fork (.fork
      (.leaf 0x5d3cb53) (.leaf 0x64215114ee111a3974d1a32e8a75)) (.leaf 0x8aa2280841)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2450912) (.leaf 0xe0c3808b07)) (.fork
      (.leaf 0x165d3444c99) (.leaf 0x63f4e5d))) (.fork (.fork (.leaf 0x190b)
      (.leaf 0x5ee550854093bf4ead3334400e583468d102cb8a63)) (.leaf 0x17ad4ed534b))) (.fork (.fork
      (.fork (.leaf 0x4819204) (.leaf 0x69312544400bb1)) (.fork (.leaf 0x59a4f43) (.leaf 0xa08)))
      (.fork (.fork (.leaf 0x150f29d49eb) (.leaf 0x544150653f0b38)) (.leaf 0x19035eb5751)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3454d11) (.leaf 0x599965c5948f452d1089c)) (.fork
      (.leaf 0x14a9380cde5) (.leaf 0xc9c))) (.fork (.fork (.leaf 0x376c9e1)
      (.leaf 0x4ce126434689e0)) (.leaf 0x18ff540d4a9))) (.fork (.fork (.fork
      (.leaf 0x17aa5ea17a65e917a2) (.leaf 0x69793bd39c4ddb27749be)) (.fork (.leaf 0x149147a51df)
      (.leaf 0x108a))) (.fork (.fork (.leaf 0x4d34b35)
      (.leaf 0x642175b57f54ad3468a6b2988a0922e88b4)) (.leaf 0x15024eb925a3428909))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cd4b2f) (.leaf 0x29d0a6a29809bf)) (.fork (.leaf 0x1a5d3454cbb)
      (.leaf 0x5938f4338108b5))) (.fork (.fork (.leaf 0x524c8a1) (.leaf 0x265593dc913))
      (.leaf 0x164f53fd48f))) (.fork (.fork (.fork (.leaf 0x4f0d3bd) (.leaf 0x12684979254)) (.fork
      (.leaf 0x14fd4405089) (.leaf 0x13bf))) (.fork (.fork (.leaf 0x190929aca07)
      (.leaf 0x4f093b84eb8b34)) (.leaf 0x26555ee57af)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d14f43) (.leaf 0x4238de62cf89ea)) (.fork (.leaf 0x191139c4e05)
      (.leaf 0x399ce04376c8be))) (.fork (.fork (.leaf 0x4ce49db) (.leaf 0x1a666991a60))
      (.leaf 0x18ff595d5fd))) (.fork (.fork (.fork (.leaf 0x133b)
      (.leaf 0x1a4e4ef4e733834ddb347ca6b28309dd)) (.leaf 0x14ff4ead333)) (.fork (.fork
      (.leaf 0x4444d13) (.leaf 0xd19)) (.leaf 0x5d696063838a0d))))))

/-- A part of `db8_108`. -/
def db8_108_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ac8a7) (.leaf 0x2838a0426f899f))
      (.fork (.leaf 0x160132d4c97) (.leaf 0x593d509))) (.fork (.fork (.leaf 0x17a3)
      (.leaf 0x22f88b4)) (.leaf 0x174d4d45347))) (.fork (.fork (.fork (.leaf 0x44691184459114)
      (.leaf 0x5d48a11)) (.fork (.leaf 0x593cf45) (.leaf 0x8b5))) (.fork (.fork
      (.leaf 0x14b128449eb) (.leaf 0x529cde5)) (.leaf 0x24f9596564f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x32eccb9) (.leaf 0x151054194fc3cd4b38)) (.fork (.leaf 0x13b939a4ddd) (.leaf 0x8a1)))
      (.fork (.fork (.leaf 0xcab280c9a9) (.leaf 0x3468a6c27809dd)) (.leaf 0x17b5543549f))) (.fork
      (.fork (.fork (.leaf 0x1660597965c5969658) (.leaf 0x9f027b65ef166854513c049ace71347ca76))
      (.fork (.leaf 0x134747cd1d5) (.leaf 0x1254))) (.fork (.fork (.leaf 0x3d34b53)
      (.leaf 0x15f953fd3af4cf0e0d3468cb7)) (.leaf 0x14a04d308b3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x29dca71) (.leaf 0x1a6064312684450bc5)) (.fork (.leaf 0x190d3464cab)
      (.leaf 0x18fe5938f43))) (.fork (.fork (.leaf 0x4d348b1) (.leaf 0x54213b44980d10))
      (.leaf 0x24f94ed53ab))) (.fork (.fork (.fork (.leaf 0x4ebd3ab) (.leaf 0xa7429a8a60)) (.fork
      (.leaf 0x126b445d077) (.leaf 0x1909))) (.fork (.fork (.leaf 0x5ed4a6b)
      (.leaf 0x697175b54394993d3ce663794a63284c8be)) (.leaf 0x1a675efd75b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x39cce71) (.leaf 0x17e25f611f32d388a6)) (.fork (.leaf 0x18fd3974e05)
      (.leaf 0x640d26a49a1260383ccbb))) (.fork (.fork (.leaf 0x4464a75) (.leaf 0x59a96685999664))
      (.leaf 0x17b159755ef))) (.fork (.fork (.fork (.leaf 0x1a666991a626981a5e)
      (.leaf 0x1a4c4951100)) (.leaf 0x17b949a51f1)) (.fork (.fork (.leaf 0x24f72eecbb1)
      (.leaf 0xe663468a6b)) (.leaf 0x134a4d0108437709db)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27849db) (.leaf 0x52c14a64230b39)) (.fork (.leaf 0x17ad3454ca1)
      (.leaf 0x191263f98fb595d5f93d34e05))) (.fork (.fork (.leaf 0x995c11d) (.leaf 0x5eb4a6a))
      (.leaf 0x17b74efd34b))) (.fork (.fork (.fork (.leaf 0x499525f) (.leaf 0x16585938f43)) (.fork
      (.leaf 0x5ed4f4d) (.leaf 0x1a52))) (.fork (.fork (.leaf 0x593ca5f)
      (.leaf 0x1a613d34e0e3444a1228408bf)) (.leaf 0x1a4d5e95755)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3774ddb) (.leaf 0x190e64118fa3d548b0)) (.fork (.leaf 0x15033974de5) (.leaf 0xb4f)))
      (.fork (.fork (.leaf 0x383ca11) (.leaf 0x4d0133e4cf1338)) (.leaf 0x1a53540d4b3))) (.fork
      (.fork (.fork (.leaf 0x190864199046409900) (.leaf 0x6999a5c69488be)) (.fork
      (.leaf 0x15ef47cd1e9) (.leaf 0x1330))) (.fork (.fork (.leaf 0x529cb3f) (.leaf 0x15103998d1a))
      (.leaf 0x15084ed12603440915))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d4cb4d)
      (.leaf 0x39c0e663970dbb)) (.fork (.leaf 0x13533814ddb) (.leaf 0xa63))) (.fork (.fork
      (.leaf 0x543c91d) (.leaf 0x3468a6c29a49e0)) (.leaf 0x1659542548f))) (.fork (.fork (.fork
      (.leaf 0x52cd4ad) (.leaf 0x4d290843770b4927809db)) (.fork (.leaf 0x165d4435095)
      (.leaf 0x1498))) (.fork (.fork (.leaf 0x1a5529aca0d) (.leaf 0x1a6757f550e3d0ce0334689e1))
      (.leaf 0x9e427689bc26a0841)))) (.fork (.fork (.fork (.fork (.leaf 0x421507f)
      (.leaf 0x499111039a0d1429b011b)) (.fork (.leaf 0x1a6539c4e0d) (.leaf 0x14b1))) (.fork (.fork
      (.leaf 0x135b283c9dd) (.leaf 0x4234de5)) (.leaf 0x190559655fd))) (.fork (.fork (.fork
      (.leaf 0x148d) (.leaf 0x698190c49a1114)) (.leaf 0x16034d6d33d)) (.fork (.fork
      (.leaf 0x12553414c79) (.leaf 0x5424de5)) (.leaf 0x5e9965249591023968a63))))))

/-- A part of `db8_108`. -/
def db8_108_17 : Bank ℕ :=
  .fork db8_108_15 db8_108_16

/-- A part of `db8_108`. -/
def db8_108_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489b) (.leaf 0x17d65a091323a28a8f))
      (.fork (.leaf 0x14ff341cc8f) (.leaf 0x150952c49db))) (.fork (.fork (.leaf 0x1663)
      (.leaf 0x14b0529908c2cc0b2e)) (.leaf 0x16594ed533f))) (.fork (.fork (.fork
      (.leaf 0x444110e443110a) (.leaf 0x4ef926a346891d)) (.fork (.leaf 0x593cf3f) (.leaf 0xb2f)))
      (.fork (.fork (.leaf 0x524c9eb) (.leaf 0x54193b24978d0e)) (.leaf 0x1a5b5965607)))) (.fork
      (.fork (.fork (.fork (.leaf 0x32c4cab) (.leaf 0x13c24ee13ae3cacb34)) (.fork
      (.leaf 0x13af397cddd) (.leaf 0x17ad))) (.fork (.fork (.leaf 0x2503247c90b)
      (.leaf 0x1658593d4a7399c9e0)) (.leaf 0x17a553f5499))) (.fork (.fork (.fork
      (.leaf 0x15fc57e95f857d95f4) (.leaf 0x3838e04)) (.fork (.leaf 0x27c744cd115) (.leaf 0x1269)))
      (.fork (.fork (.leaf 0xd1b2f1caff) (.leaf 0x4d2cd1a)) (.leaf 0x524133c47a0f4032608a1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a69) (.leaf 0x1a5c64212644440bbb)) (.fork
      (.leaf 0x18ff342ccb1) (.leaf 0x14a84d50e0432c0a08))) (.fork (.fork (.leaf 0x4ce48a1)
      (.leaf 0x643990463e88b0)) (.leaf 0x1a594ed535b))) (.fork (.fork (.fork (.leaf 0x4d55351)
      (.leaf 0x6a0120728388ba)) (.fork (.leaf 0x11e7424d075) (.leaf 0x1903))) (.fork (.fork
      (.leaf 0x5eb4a67) (.leaf 0x3834b2f27848ab)) (.leaf 0x1a655edd755)))) (.fork (.fork (.fork
      (.fork (.leaf 0x39a4e67) (.leaf 0x13e44f691d32cb89da)) (.fork (.leaf 0x151739ccde7)
      (.leaf 0x641526b38108b5))) (.fork (.fork (.leaf 0x4414a61) (.leaf 0x5459514544150e))
      (.leaf 0x174d57e55ef))) (.fork (.fork (.fork (.leaf 0x1a5c6969a586959a54)
      (.leaf 0x4ef4e713838ddb3464cba)) (.leaf 0x17a7495d1f3)) (.fork (.fork (.leaf 0x63dcbb1)
      (.leaf 0x1a615d5566a58053c24f013aa4cf526b47cd11a446110d4210d1a)) (.leaf 0xf4c3d089bd))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc) (.leaf 0x4d6935047510803cb0b2f))
      (.fork (.leaf 0x16613454c9d) (.leaf 0x644d8fe59395f9))) (.fork (.fork (.leaf 0x696411d)
      (.leaf 0x17bc59a15144f0111b39c4e053468d18)) (.leaf 0x17b74ef5347))) (.fork (.fork (.fork
      (.leaf 0x496d255) (.leaf 0x4ef13b23cacb2e)) (.fork (.leaf 0x5ea4f4f) (.leaf 0xcb0))) (.fork
      (.fork (.leaf 0x57d4a09) (.leaf 0x3810d1a2cb811b)) (.leaf 0x190f5edd751)))) (.fork (.fork
      (.fork (.fork (.leaf 0x347cd1b) (.leaf 0x190c64098f83d4c8ae)) (.fork (.leaf 0x14b33834de5)
      (.leaf 0x1349))) (.fork (.fork (.leaf 0x380ca09) (.leaf 0x4ec8d1a27809db))
      (.leaf 0x190154254a9))) (.fork (.fork (.fork (.leaf 0x5f657d7) (.leaf 0x14b04d70e0e28488bb))
      (.fork (.leaf 0x14fd49551dd) (.leaf 0x14fe))) (.fork (.fork (.leaf 0x13bd2f14b2f)
      (.leaf 0x693d75b594d60652b53b84d7d2563468cba32e08b8)) (.leaf 0x15064ec925e3438913))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2d20b462d10b42) (.leaf 0xd183438d04319cafc)) (.fork
      (.leaf 0x7434d1f) (.leaf 0x59388bf))) (.fork (.fork (.leaf 0x52ac8bf)
      (.leaf 0x1a5859613b5498110c27808a0)) (.leaf 0x164f53fd493))) (.fork (.fork (.fork
      (.leaf 0x14a852994a452894a0) (.leaf 0x63e98f63974e03)) (.fork (.leaf 0x1509443508b)
      (.leaf 0x13b7))) (.fork (.fork (.leaf 0x190d29c4a03) (.leaf 0x544150e39c4de5))
      (.leaf 0x26556435903)))) (.fork (.fork (.fork (.fork (.leaf 0x3d50f52)
      (.leaf 0x3838cba28488be)) (.fork (.leaf 0x1a53397ce0f) (.leaf 0x8b9))) (.fork (.fork
      (.leaf 0x4d249e1) (.leaf 0x1a4f3974d1a2cb89e0)) (.leaf 0x190959655f9))) (.fork (.fork (.fork
      (.leaf 0x13a9) (.leaf 0x6981a5669308b8)) (.leaf 0x15ef4d1d33d)) (.fork (.fork
      (.leaf 0x11e7325cc79) (.leaf 0x18fa5424de53288b2e)) (.leaf 0x5ea165449611043970a5d))))))

/-- A part of `db8_108`. -/
def db8_108_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8)
      (.leaf 0xcb632b0c7a3198afd)) (.fork (.leaf 0x164f3414c9d)
      (.leaf 0x64398fe4ef53aa3d34e713834ddb))) (.fork (.fork (.leaf 0x17e3)
      (.leaf 0x175a5818e0e2848a10)) (.leaf 0x17ab4ebd34b))) (.fork (.fork (.fork (.leaf 0x47791dc)
      (.leaf 0x5ed8a75)) (.fork (.leaf 0x597cf43) (.leaf 0xa13))) (.fork (.fork
      (.leaf 0x150529a49eb) (.leaf 0x5ea165453fce03341ccb029809e1)) (.leaf 0x2503599564f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x342cd07) (.leaf 0x151254214fe3cdcb3a)) (.fork
      (.leaf 0x13c139c4ddd) (.leaf 0xd0a))) (.fork (.fork (.leaf 0xd1129a49ab)
      (.leaf 0x49a126134689e0)) (.leaf 0x18a952b54a3))) (.fork (.fork (.fork (.leaf 0x5a3d68d)
      (.leaf 0x2848a08)) (.fork (.leaf 0x13b3497d1d3) (.leaf 0x17af))) (.fork (.fork
      (.leaf 0x13412d24b35) (.leaf 0x64215f9544150852a13b83978e0d3468a62))
      (.leaf 0x14aa4d588bd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bfcafd)
      (.leaf 0x1a62643926a4458bc7)) (.fork (.leaf 0x1a4f341ccb7) (.leaf 0x642164e4eace73376c8bf)))
      (.fork (.fork (.leaf 0x4e9c909) (.leaf 0xe6629b0a61)) (.leaf 0x27d14f953bd))) (.fork (.fork
      (.fork (.leaf 0x4ee53b5) (.leaf 0xe703998e5c)) (.fork (.leaf 0x13b94445085) (.leaf 0x135a)))
      (.fork (.fork (.leaf 0x5ef4a77) (.leaf 0x18fb52b4d1a27848a0)) (.leaf 0x26555edd7ad)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3cb0f2a) (.leaf 0x9f427c649bcbc429c091c)) (.fork
      (.leaf 0x190939a4e05) (.leaf 0x5e915024ec93454978d0e2cf8b2e))) (.fork (.fork
      (.leaf 0x498ca6b) (.leaf 0x5ef97bc5ee17b6)) (.leaf 0x18fd593d5f9))) (.fork (.fork (.fork
      (.leaf 0x995a654) (.leaf 0x69393bd4eace03376cd1a2cd4a7629ac9dd)) (.leaf 0x9f3d26f)) (.fork
      (.fork (.leaf 0xf2d3214c67) (.leaf 0x1a563468d11)) (.leaf 0x149e525108e37989e7)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2824a05) (.leaf 0x1a4c63e12544400bb1)) (.fork
      (.leaf 0x17ad3444ca7) (.leaf 0x63f964e57e4f4d))) (.fork (.fork (.leaf 0x32c48b3)
      (.leaf 0x599565d49b9261)) (.leaf 0x18ff4ebd355))) (.fork (.fork (.fork (.leaf 0x49bd269)
      (.leaf 0x64319023d4c8ae)) (.fork (.leaf 0x5edcf4b) (.leaf 0x1a5d))) (.fork (.fork
      (.leaf 0x5964a6d) (.leaf 0x24f964158ff59755fa57d0f45)) (.leaf 0x1a5d5eb5759)))) (.fork (.fork
      (.fork (.fork (.leaf 0x383ce0d) (.leaf 0x1a666971a523d748be)) (.fork (.leaf 0x150b39a4de5)
      (.leaf 0xa11))) (.fork (.fork (.leaf 0x399ca6b) (.leaf 0x13ae4eb13aa))
      (.leaf 0x1a6154454ad))) (.fork (.fork (.fork (.leaf 0x1912644190e643190a)
      (.leaf 0x12644440e683450a6c)) (.fork (.leaf 0x1653495d1e9) (.leaf 0x11de))) (.fork (.fork
      (.leaf 0x57ecb49) (.leaf 0x1a58693191254192603468d1129d48b4))
      (.leaf 0x15164f0926e347891d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f18bc4)
      (.leaf 0x49a125e4950f21)) (.fork (.leaf 0x135d3834ddb) (.leaf 0xa60))) (.fork (.fork
      (.leaf 0x175122d48ab) (.leaf 0x4ed526b4434a6c29a8a6727809db)) (.leaf 0x1659541d495))) (.fork
      (.fork (.fork (.leaf 0x540d4ff) (.leaf 0x13be49a8d1a)) (.fork (.leaf 0x17af442d09d)
      (.leaf 0x1264))) (.fork (.fork (.leaf 0x1a5529aca13) (.leaf 0xe663468a6b27848a0))
      (.leaf 0x2ce0b2e2bf084b)))) (.fork (.fork (.fork (.fork (.leaf 0x4251092)
      (.leaf 0x126e4468e723478a76)) (.fork (.leaf 0x1a6739cce0f) (.leaf 0xdda))) (.fork (.fork
      (.leaf 0x13b3299c9db) (.leaf 0x596150253f0f4d39c4d1a2bf89e1)) (.leaf 0x1a4d593d607))) (.fork
      (.fork (.fork (.leaf 0x14fb) (.leaf 0x3d0ce0432c4a0828188b5)) (.leaf 0x16534ead33d)) (.fork
      (.fork (.leaf 0x135932d4c83) (.leaf 0x5ebd7a7497d25a)) (.leaf 0x5ec165c498110c3990a69))))))

/-- A part of `db8_108`. -/
def db8_108_20 : Bank ℕ :=
  .fork db8_108_18 db8_108_19

/-- A part of `db8_108`. -/
def db8_108_21 : Bank ℕ :=
  .fork db8_108_17 db8_108_20

/-- A part of `db8_108`. -/
def db8_108_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218085e)
      (.leaf 0x5ee166449a111439b0a77)) (.fork (.leaf 0x14a532b4c8f) (.leaf 0x15094d01084))) (.fork
      (.fork (.leaf 0x596411d) (.leaf 0x13bd4d6111b3834ddb3468a6b)) (.leaf 0x16594ee533d))) (.fork
      (.fork (.fork (.leaf 0x441d103) (.leaf 0x53f12543410909)) (.fork (.leaf 0x13313cd4f2b)
      (.leaf 0x9ea))) (.fork (.fork (.leaf 0x13c129d49e1) (.leaf 0x3d34e713468b3a2bf89e1))
      (.leaf 0x1a575965607)))) (.fork (.fork (.fork (.fork (.leaf 0x3298ca43288ca0)
      (.leaf 0x13bc4ec93a83cacb2e)) (.fork (.leaf 0x13af3974ddb) (.leaf 0x1107))) (.fork (.fork
      (.leaf 0x24f9245490b) (.leaf 0x1658498110c399ca7529b09e0)) (.leaf 0x175552b5499))) (.fork
      (.fork (.fork (.leaf 0x545d511) (.leaf 0x59653be4ea90843770b5327809dd)) (.fork
      (.leaf 0x9edd11b) (.leaf 0x110a))) (.fork (.fork (.leaf 0xd112ef4aff) (.leaf 0x2cd09e0))
      (.leaf 0xde43768861))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66)
      (.leaf 0x1a56640925e4428bbb)) (.fork (.leaf 0x17b73474ca7)
      (.leaf 0x18fe596565354313aa3d0ce71380cddb))) (.fork (.fork (.leaf 0x11012424873)
      (.leaf 0x6959902497910a)) (.leaf 0x1a4f4ead35b))) (.fork (.fork (.fork (.leaf 0x4d4534d)
      (.leaf 0x5f611f32d388a6)) (.fork (.leaf 0x9f54fef) (.leaf 0x17b9))) (.fork (.fork
      (.leaf 0x5d64a13) (.leaf 0xf4d3468b2e)) (.leaf 0x1a5d5ed575b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x399ce65) (.leaf 0xfee3f90f21)) (.fork (.leaf 0x151739c4de5)
      (.leaf 0x49ace0437948b5))) (.fork (.fork (.leaf 0x420c9e1) (.leaf 0x52c94b052b14aa))
      (.leaf 0x26555445507))) (.fork (.fork (.fork (.leaf 0x694da4d)
      (.leaf 0x54513c049ad11b3d34e71347ca76)) (.leaf 0x174d47f51f3)) (.fork (.fork
      (.leaf 0x5d64b53) (.leaf 0x19083998e5d3468cba)) (.leaf 0xb522d2099f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x268099e) (.leaf 0xe0c3808b09)) (.fork
      (.leaf 0x16593444c9d) (.leaf 0x644d5fc3d34e5d))) (.fork (.fork (.leaf 0x1a4b)
      (.leaf 0x13ab3468a6b27808bf)) (.leaf 0x17b74efd345))) (.fork (.fork (.fork (.leaf 0x495d255)
      (.leaf 0x643926a4458bc5)) (.fork (.leaf 0x5ea4f4d) (.leaf 0x1606))) (.fork (.fork
      (.leaf 0x151729dc9eb) (.leaf 0x3d34e0422d411b)) (.leaf 0x19075eb5751)))) (.fork (.fork (.fork
      (.fork (.leaf 0x346cd19) (.leaf 0x5ee17ae5e90f4f2d308a4)) (.fork (.leaf 0x14b13834de5)
      (.leaf 0x8a5))) (.fork (.fork (.leaf 0x37949eb) (.leaf 0x13b24ead0853d0ce0d34689e0))
      (.leaf 0x190554254a5))) (.fork (.fork (.fork (.leaf 0x17b45ec97b05eb97ac)
      (.leaf 0x2840a0622a88a0)) (.fork (.leaf 0x14a547f51df) (.leaf 0x14fd))) (.fork (.fork
      (.leaf 0x13b32eecb2f) (.leaf
      (words [0xb829b4a6222e88b8, 0xe5e3468d0a32e8c, 0x4414ff52b511a399, 0x64218fa594d6065,
      0x1a6]))) (.leaf 0x14fe4ea9256341890b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf8b3c2ce8b38) (.leaf 0xd183438d043194afc)) (.fork (.leaf 0x1a67347ccbb)
      (.leaf 0x5938e04))) (.fork (.fork (.leaf 0x52748ab)
      (.leaf 0x99564f75eb164f4ed5268498110639cce67342ca7729a49e0)) (.leaf 0x165353fd491))) (.fork
      (.fork (.fork (.leaf 0x14945249490523948c) (.leaf 0x126e49a1261)) (.fork
      (.leaf 0x1503441d08f) (.leaf 0x1516))) (.fork (.fork (.leaf 0x190729aca09)
      (.leaf 0x1a6663e94ad380cb342bf09e122f88a0)) (.leaf 0x27c75f5d7b9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d3cf4b) (.leaf 0x3d38ca62d488aa)) (.fork (.leaf 0x1a513974e0d)
      (.leaf 0x38108be))) (.fork (.fork (.leaf 0x4ce49e1) (.leaf 0x18fa3974e03))
      (.leaf 0x190359655f9))) (.fork (.fork (.fork (.leaf 0x134f) (.leaf 0x4d30e5d380cddb))
      (.leaf 0x15094ed5333)) (.fork (.fork (.leaf 0x11d3320cc79) (.leaf 0x5eb0f4d))
      (.leaf 0x5d696063838a0f))))))

/-- A part of `db8_108`. -/
def db8_108_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d48af) (.leaf 0x2838a0426f89a1))
      (.fork (.leaf 0x160732ecc9d)
      (.leaf 0x694990e63f95074ef53af4d6d34a4d013334440e71376ccba32e0a1228409dd))) (.fork (.fork
      (.leaf 0x5ec411d) (.leaf 0x13bd376cd1a29ac9e0)) (.leaf 0x175b4d7d34b))) (.fork (.fork (.fork
      (.leaf 0x446d117) (.leaf 0x17a449511003960a63)) (.fork (.leaf 0x5964f3f) (.leaf 0xe0c)))
      (.fork (.fork (.leaf 0x1503298c9eb) (.leaf 0x175057f0e04)) (.leaf 0x24f75965653)))) (.fork
      (.fork (.fork (.fork (.leaf 0x341cd05) (.leaf 0x151654315023cd4b3e)) (.fork
      (.leaf 0x13c139ccddb) (.leaf 0x165f))) (.fork (.fork (.leaf 0xcb7283c9ab) (.leaf 0x49ad261))
      (.leaf 0x17b7544549f))) (.fork (.fork (.fork (.leaf 0x166a59a16665991662)
      (.leaf 0xa0828109be)) (.fork (.leaf 0x135948151d3) (.leaf 0x1506))) (.fork (.fork
      (.leaf 0x4234b3f) (.leaf 0x93e565a594d5f954314ff52a13b84950e0d3468cb7))
      (.leaf 0x52c135c32e08b9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a40a8e)
      (.leaf 0x1a66644926e4468bc5)) (.fork (.leaf 0x1913347ccb1)
      (.leaf 0x18fe3998de53454a6c29808b4))) (.fork (.fork (.leaf 0x4d4c8b5)
      (.leaf 0x13b33468a6c29a49e0)) (.leaf 0x26554ef53b3))) (.fork (.fork (.fork (.leaf 0x4ed53b3)
      (.leaf 0x54093ae4968d0a)) (.fork (.leaf 0x13b3442d07f) (.leaf 0x13bc))) (.fork (.fork
      (.leaf 0x5edca73) (.leaf 0x694d90d63ed4a84ea9254444108f39a0e0f3438cbb2bf0a6c284c9e1))
      (.leaf 0x25015ee57a5)))) (.fork (.fork (.fork (.fork (.leaf 0x3c60f16)
      (.leaf 0x1a8a6a0120728388ba)) (.fork (.leaf 0x1907399ce03)
      (.leaf 0x640d75054093be4d4534749a8e0f379cd0e32ecb3e2cc09eb))) (.fork (.fork (.leaf 0x4964a61)
      (.leaf 0x5d697585d51752)) (.leaf 0x18fd594d5f5))) (.fork (.fork (.fork (.leaf 0x93e24f6)
      (.leaf 0x13bd4ea8ddb3468b352cc0a7629ac9dd)) (.leaf 0x190f49ad1fd)) (.fork (.fork
      (.leaf 0x25032f1cbb3) (.leaf 0x34688b5)) (.leaf 0x134a4d0108437709dd)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5) (.leaf 0x52c14a64230b3b)) (.fork
      (.leaf 0x17ad3454ca5) (.leaf 0x695d65c594960657e5261445cf4d))) (.fork (.fork
      (.leaf 0x326c8a1) (.leaf 0x6961904498110c)) (.leaf 0x18fb4ead351))) (.fork (.fork (.fork
      (.leaf 0x4995261) (.leaf 0x17b65eb0f4d)) (.fork (.leaf 0x5eccf4f) (.leaf 0x1503))) (.fork
      (.fork (.leaf 0x5964a67) (.leaf 0xd1a2cb811d)) (.leaf 0x1a575ebd755)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3814e03) (.leaf 0x1a606959a4c3d748b8)) (.fork (.leaf 0x150539a4de5)
      (.leaf 0x1753))) (.fork (.fork (.leaf 0x3974a63) (.leaf 0x4d513524d4134c))
      (.leaf 0x1a5754154b3))) (.fork (.fork (.fork (.leaf 0x6425903)
      (.leaf 0x69653bd4ed534c446cddb3468a7629ac9dd)) (.fork (.leaf 0x1603481d1e9) (.leaf 0x11dd)))
      (.fork (.fork (.leaf 0x52c4b3f) (.leaf 0x19133978e0532c4a60))
      (.leaf 0x15104ef1268346091d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ec8bb0)
      (.leaf 0x44691104418f17)) (.fork (.leaf 0x134d380cddd) (.leaf 0xf41))) (.fork (.fork
      (.leaf 0x15fd22d48a1) (.leaf 0x265593e526849791144434e6c3988d1829dca70299ca61))
      (.leaf 0x165d5425491))) (.fork (.fork (.fork (.leaf 0x53fd4fd) (.leaf 0x699991249b911a))
      (.fork (.leaf 0x17a5440509d) (.leaf 0x1111))) (.fork (.fork (.leaf 0x1a5929a4a0f)
      (.leaf 0x59655105254de5)) (.leaf 0x9e427689bc26a0843)))) (.fork (.fork (.fork (.fork
      (.leaf 0x423908c4229088) (.leaf 0x499111039a0d1429b011d)) (.fork (.leaf 0x1a6739c4e0d)
      (.leaf 0x1754))) (.fork (.fork (.leaf 0x13ad29849e1)
      (.leaf 0x53fd3bc4ecd08f3d0ce71380cd1a2cfcb312bf49e1)) (.leaf 0x190959855fd))) (.fork (.fork
      (.fork (.leaf 0x14a1) (.leaf 0xb382cb8afc)) (.leaf 0x164f4eb533d)) (.fork (.fork
      (.leaf 0x126b346cc7b) (.leaf 0x699d8fb54254b1)) (.leaf 0x5ec965e498910e3998a67))))))

/-- A part of `db8_108`. -/
def db8_108_24 : Bank ℕ :=
  .fork db8_108_22 db8_108_23

/-- A part of `db8_108`. -/
def db8_108_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a88a822988a4) (.leaf 0x8be22d084b))
      (.fork (.leaf 0x15113464c8d) (.leaf 0x191254253ab))) (.fork (.fork (.leaf 0x1749)
      (.leaf 0x52993524d453383810cb12cd4a102820a06)) (.leaf 0x16614ee5341))) (.fork (.fork (.fork
      (.leaf 0x444510b) (.leaf 0x1344474907e37589dd)) (.fork (.leaf 0x5954f43) (.leaf 0x1501)))
      (.fork (.fork (.leaf 0x52749eb) (.leaf 0x14b05298e713468b2e)) (.leaf 0x1a815a15603)))) (.fork
      (.fork (.fork (.fork (.leaf 0x32e8cb832d8cb4) (.leaf 0x13be4ed13aa3cb4b30)) (.fork
      (.leaf 0x13b739a4ddb) (.leaf 0x17b7))) (.fork (.fork (.leaf 0xc83276c9a9)
      (.leaf 0x4980d1a29b09e0)) (.leaf 0x17af541d499))) (.fork (.fork (.fork
      (.leaf 0x1606581160258015fe) (.leaf 0x4d74ddb)) (.fork (.leaf 0x1333477d1d5) (.leaf 0xd0f)))
      (.fork (.fork (.leaf 0x3d0cb49) (.leaf 0x19093998e0532c4a09)) (.leaf 0x529935232b88af)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0x1a5864112604430bbd))
      (.fork (.leaf 0x19053444cad) (.leaf 0x5d6175252c14aa52994994230e0d27848ab))) (.fork (.fork
      (.leaf 0x4d248ab) (.leaf 0x190e49a9116)) (.leaf 0x1a614ef5359))) (.fork (.fork (.fork
      (.leaf 0x4d7d35b) (.leaf 0x3a68e90)) (.fork (.leaf 0x125f442d075) (.leaf 0xa6c))) (.fork
      (.fork (.leaf 0x5eb4a6d) (.leaf 0x265563ed2553468d0e27848ab)) (.leaf 0x1a615edd75b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x39c4e6f) (.leaf 0x168e5a111e72d1089c)) (.fork
      (.leaf 0x18fd397ce03) (.leaf 0x52653c34d2d268))) (.fork (.fork (.leaf 0x443ca6b)
      (.leaf 0x58196045809600)) (.leaf 0x17a7593d5ed))) (.fork (.fork (.fork (.leaf 0x6975a57)
      (.leaf 0x69753bd39c4ddb3464b3529ac9dd)) (.leaf 0x17b149851f3)) (.fork (.fork
      (.leaf 0x697cbc5) (.leaf 0x6420e663974d1a)) (.leaf 0xf4c3d089bf)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27809de27709da) (.leaf 0x4d713524208b31)) (.fork
      (.leaf 0x175132c4ca7) (.leaf 0x64498fe63ed5fc3d34e71))) (.fork (.fork (.leaf 0x1a8b)
      (.leaf 0x3468a6b27808bf)) (.leaf 0x17b74efd349))) (.fork (.fork (.fork
      (.leaf 0x4991262498125e) (.leaf 0x54214fe3cd4b3a)) (.fork (.leaf 0x5eb4f4b) (.leaf 0x1a4f)))
      (.fork (.fork (.leaf 0x57f4a07) (.leaf 0xe0e32eca1228408bf)) (.leaf 0x19135efd751)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3738dcc) (.leaf 0x191264218fe3d4c8b4)) (.fork
      (.leaf 0x14b13834de7) (.leaf 0x149d))) (.fork (.fork (.leaf 0x3834a11)
      (.leaf 0x39c4d1a27809db)) (.leaf 0x190d54454a3))) (.fork (.fork (.fork
      (.leaf 0x18fe63f18fa63e18f6) (.leaf 0xddb2cd09e0)) (.fork (.leaf 0x151149a51dd)
      (.leaf 0x1333))) (.fork (.fork (.leaf 0x14952d24b3f) (.leaf 0x693d90857e55104ee0e5d3468d0a))
      (.leaf 0x150c4ee12643450913))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d24b45)
      (.leaf 0x39c0e663970db9)) (.fork (.leaf 0x24f93444d07) (.leaf 0xa5d))) (.fork (.fork
      (.leaf 0x5414913) (.leaf 0x1a594ed4e73342ca6928409e0)) (.leaf 0x164f53fd495))) (.fork (.fork
      (.fork (.leaf 0x14b252c14ae52b14aa) (.leaf 0x3798ddc)) (.fork (.leaf 0x1517446d08f)
      (.leaf 0x1341))) (.fork (.fork (.leaf 0x1a4d2974a0d) (.leaf 0xe72399ca74))
      (.leaf 0x265594064f7)))) (.fork (.fork (.fork (.fork (.leaf 0x41d9074)
      (.leaf 0x125a4418e5e3428a62)) (.fork (.leaf 0x1a5d399ce0d) (.leaf 0xcb9))) (.fork (.fork
      (.leaf 0x135528249e1) (.leaf 0x529cd1a2cb89e0)) (.leaf 0x190159755fd))) (.fork (.fork (.fork
      (.leaf 0x13bb) (.leaf 0x1a604f0926e39cce0d379ccbb)) (.leaf 0x15f94d4533d)) (.fork (.fork
      (.leaf 0x120532d4c79) (.leaf 0x15093794b2e)) (.leaf 0x17a25938a61))))))

/-- A part of `db8_108`. -/
def db8_108_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb) (.leaf 0xcb432a8c783190aff))
      (.fork (.leaf 0x164f3424c9d) (.leaf 0x64398fe4ea8f4d39c4e0d))) (.fork (.fork
      (.leaf 0x640411d) (.leaf 0x1a615ef16684ef13b34cf5264498911b39c4e05376cd1a32e8cb829d0a0f))
      (.leaf 0x17b14ed5347))) (.fork (.fork (.fork (.leaf 0x47c91f0) (.leaf 0x5f591323a28a8f))
      (.fork (.leaf 0x5964f45) (.leaf 0x15f8))) (.fork (.fork (.leaf 0x150b29ac9eb)
      (.leaf 0x5421506399cde5)) (.leaf 0x18fb5e9d74d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3444d0f) (.leaf 0x59896585938f43)) (.fork (.leaf 0x14a7380cde5) (.leaf 0x8aa)))
      (.fork (.fork (.leaf 0xd1b29cc9ab) (.leaf 0x54313b84990d14)) (.leaf 0x18fd54054a7))) (.fork
      (.fork (.fork (.leaf 0x175a5d617565d51752) (.leaf 0x69793bd39c4ddb28249dd26f89a1)) (.fork
      (.leaf 0x13bf49ad1d5) (.leaf 0x1205))) (.fork (.fork (.leaf 0x134b2d4cb35)
      (.leaf 0x190857e551052a13b83974d1a)) (.leaf 0x14fc4ea12543410909))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2cd0b322cc0b2e) (.leaf 0x29d0a6a29809bd)) (.fork (.leaf 0x1a57343ccb5)
      (.leaf 0x164e376c8bf))) (.fork (.fork (.leaf 0x4ec4913) (.leaf 0x22a88a0))
      (.leaf 0x15f95295491))) (.fork (.fork (.fork (.leaf 0x4efd3bd) (.leaf 0x27a89e0)) (.fork
      (.leaf 0x13bf445d081) (.leaf 0x150d))) (.fork (.fork (.leaf 0x1903299ca03)
      (.leaf 0x39a0d1429b0a6b)) (.leaf 0x26555efd7ad)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d10f423d00f3e) (.leaf 0x9f527c08ec225c8421e607431a645ef1514)) (.fork
      (.leaf 0x191139cce03) (.leaf 0x640d5024f093c04ef934549a8e0f3438cbb2cf8b2e))) (.fork (.fork
      (.leaf 0x4994a6b) (.leaf 0x6449910643990c)) (.leaf 0x18fb593d5fd))) (.fork (.fork (.fork
      (.leaf 0x27d69f527d29f427ce) (.leaf 0x4ef4ddb3468b352cc0a7629ac9dd)) (.leaf 0x14914cf5333))
      (.fork (.fork (.leaf 0x441cd09) (.leaf 0x5970d1a)) (.leaf 0x5d415fc3810a05)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x284ca0f) (.leaf 0x1a5263f925a4418bb1)) (.fork
      (.leaf 0x17b7347cca3) (.leaf 0x18fd594d5f839a0e663274a10))) (.fork (.fork (.leaf 0x32ec8bd)
      (.leaf 0x4eccd1a29b0a6927808a1)) (.leaf 0x19074edd353))) (.fork (.fork (.fork
      (.leaf 0x4cc9330) (.leaf 0x6961a4e3d748ba)) (.fork (.leaf 0x5efcf4d) (.leaf 0x1659))) (.fork
      (.fork (.leaf 0x59a4a75) (.leaf 0x69398fa4954e5e3428a62)) (.leaf 0x1a555ebd75b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x397ce5b) (.leaf 0x1a626961a4e3d7c8ba)) (.fork
      (.leaf 0x150b399cde7) (.leaf 0x191249b911a383ca13))) (.fork (.fork (.leaf 0x39a4a6b)
      (.leaf 0x4f093c04ef93bc)) (.leaf 0x1a61543d4b3))) (.fork (.fork (.fork (.leaf 0x644d90d)
      (.leaf 0x13bd446ce71380cddb3468cb02cd4a7628189dd)) (.fork (.leaf 0x1659497d1e9) (.leaf 0x0)))
      (.fork (.fork (.leaf 0x165d2ef4b45)
      (.leaf 0x693d9126421652544550a53fd33d4468e643468cba29d4a6d)) (.leaf 0x15124ef926a346891f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31e8c78) (.leaf 0x49b92644968f21)) (.fork
      (.leaf 0x135f3834ddb) (.leaf 0xf42))) (.fork (.fork (.leaf 0x17a524248a5)
      (.leaf 0x13b54434d1a29b09e0)) (.leaf 0x16615435495))) (.fork (.fork (.fork (.leaf 0x5425507)
      (.leaf 0x13aa3974ddb)) (.fork (.leaf 0x18a942c50a7) (.leaf 0x108f))) (.fork (.fork
      (.leaf 0x1a5d29b4a13) (.leaf 0x54455084ed0e673794d042bf08ab)) (.leaf 0x2ce0b2e2bf084d))))
      (.fork (.fork (.fork (.fork (.leaf 0x42a10a6) (.leaf 0xa1028188aa2280843)) (.fork
      (.leaf 0x8424e71) (.leaf 0x9e1))) (.fork (.fork (.leaf 0x13b729ac9e1)
      (.leaf 0x17585d494b052a94993834b3127848ab)) (.leaf 0x1a51593d607))) (.fork (.fork (.fork
      (.leaf 0x1513) (.leaf 0x698190d4ef53383998e03376cd1c3468b35)) (.leaf 0x164f4ead341)) (.fork
      (.fork (.leaf 0x13ab341cc85) (.leaf 0x18fb5424cba)) (.leaf 0x5eb965a497910a3988a6d))))))

/-- A part of `db8_108`. -/
def db8_108_27 : Bank ℕ :=
  .fork db8_108_25 db8_108_26

/-- A part of `db8_108`. -/
def db8_108_28 : Bank ℕ :=
  .fork db8_108_24 db8_108_27

/-- A part of `db8_108`. -/
def db8_108_29 : Bank ℕ :=
  .fork db8_108_21 db8_108_28

/-- A part of `db8_108`. -/
def db8_108_30 : Bank ℕ :=
  .fork db8_108_14 db8_108_29

/-- The clauses of the refutation of the board 8_108. -/
def db8_108 : Bank ℕ :=
  db8_108_30

end RACatalog.S4N0.RA2997
