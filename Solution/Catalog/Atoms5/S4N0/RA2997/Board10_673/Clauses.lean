/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_673 of $2997_{3013}$

The board of the chart 673 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db10_673.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_673. -/
def board10_673 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x4430886110c28421, 0x8822088220882218, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x31906418c6306d6b,
        0xef7bdef7bdef2108, 0xd0f7bde31bde31bd, 0xc6418c609ad6b5a, 0x7bdef790847bde32,
        0xf78c6f7bde31bdef, 0x8318c131ad6b5ad0, 0xc8423def7bde3190, 0xbde318c6f7bdef7b,
        0x182631ad6b5ad0f7, 0xf7bdef7bde320c83, 0x6f78c6f7bde4211e, 0xc631ad6b5ad0f78c,
        0xbdef7bde42106304, 0x1bdef7908f7bdef7, 0x422d6b5ad0318c63, 0x6318c6418c6098c6,
        0xde423def7bdef78c, 0xad6b5ad031bdef7b, 0x7bde418c13190831, 0xf7bde318c631bdef,
        0x6b5ad031bdef7908, 0xc631826320c8322d, 0x8c6f7bc631bdef18, 0x5ad0f7bde423def7,
        0x304c63210641ad6b, 0x6318def78c637bde, 0xd0f7908f7bdef78c, 0x8c8420c631ad6b5a,
        0x7bdef7bdef7bde09, 0x423def78c6318c6f, 0xe37bdef23def7bc2, 0xffffffff98c1f78d,
        0xffffffffffffffff, 0x7bdef23def7bc6ff, 0xffffff9826f78de3, 0xffffffffffffffff,
        0xdef23def7bc4ffff, 0xffff84c6f78de37b, 0xffffffffffffffff, 0x47bdef7bc2ffffff,
        0x60fffff1bde37bde, 0xffffffffffffffcc, 0xbdef7bc6ffffffff, 0x7ffff1bde37bde47,
        0xffffffffffffcc13, 0xef7bc4ffffffffff, 0xfff1bde37bde47bd, 0xffffffffffc2637f,
        0x7bc2ffffffffffff, 0xf78c6f7bc8f7bdef, 0xffffe6307fffffff, 0xc6ffffffffffffff,
        0x8c6f7bc8f7bdef7b, 0xffe609bffffffff7, 0xffffffffffffffff, 0x6f7bc8f7bdef7bc4,
        0xe131bffffffff78c, 0xffffffffffffffff, 0x791ef7bdef7bc2ff, 0xfffffffffff1bc6f,
        0xfffffffffff3183f, 0x1ef7bdef7bc6ffff, 0xfffffffff1bc6f79, 0xfffffffff304dfff,
        0xf7bdef7bc4ffffff, 0xfffffff1bc6f791e, 0xfffffff098dfffff, 0xbdef7bc2ffffffff,
        0xffff318def23def7, 0xffcc1fffffffffff, 0xef7bc4ffffffffff, 0xff318def23def7bd,
        0xc26fffffffffffff, 0x7bc2ffffffffffff, 0x37bde47bde31bdef, 0xffffffffffffffff,
        0xc4ffffffffff307f, 0xbde47bde31bdef7b, 0xffffffffffffff37, 0xffffffffff09bfff,
        0x8f78c6f7bdef7bc2, 0xffffffffffff37bc, 0xfffffcc1ffffffff, 0x78c6f7bdef7bc4ff,
        0xffffffffff37bc8f, 0xfffc26ffffffffff, 0xc6f1bdef7bc2ffff, 0xfffffffff791ef1b,
        0x7ffffffffffffff, 0xf1bdef7bc4fffff3, 0xfffffff791ef1bc6, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23def18de37, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23def18de37bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bc631bdef7bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbc631bdef7bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x728000000000000, 0x0, 0x0, 0x4800000000000000, 0x38, 0x0,
        0x0, 0x1c030, 0x0, 0x0, 0xe005000, 0x0, 0x0, 0x3000e00000, 0x0, 0x0, 0xc00080c00000, 0x0,
        0x0, 0x300008300000000, 0x0, 0x0, 0x54000000000, 0xc, 0x0, 0x6800000000000, 0x3000, 0x0,
        0x1c00000000000000, 0xc00000])⟩

/-- A part of `db10_673`. -/
def db10_673_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26a89a8)
      (.leaf 0x5cc95a24a090f23108ab2)) (.leaf 0x5094f75)) (.fork (.fork (.leaf 0xe70f9c1)
      (.leaf 0x5cf1347)) (.leaf 0xda2573d))) (.fork (.fork (.fork (.leaf 0x4459114)
      (.leaf 0x112b4075013)) (.leaf 0xc78d2a5)) (.fork (.fork (.leaf 0x101b2dacb57)
      (.leaf 0xe0755bb)) (.leaf 0xf763db0e95)))) (.fork (.fork (.fork (.fork (.leaf 0x33cccf1)
      (.leaf 0x36945cdd0f63d98c46)) (.leaf 0x31dd44350db)) (.fork (.fork (.leaf 0x111f2b7c9c7)
      (.leaf 0x33635c95275)) (.leaf 0x13fe4fd11ab))) (.fork (.fork (.fork (.leaf 0x57795dc57695d8)
      (.leaf 0xf3afb5f4454f44)) (.leaf 0x31dd50b53fb)) (.fork (.fork (.leaf 0x101333ccce9)
      (.leaf 0x1733)) (.leaf 0x12aa4a811c1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b6cad9) (.leaf 0x31c8562d0da36e8a9a)) (.leaf 0x128743dd011)) (.fork (.fork
      (.leaf 0x3819) (.leaf 0xf6c)) (.leaf 0x382fc7bf1d1))) (.fork (.fork (.fork
      (.leaf 0x4ff93fc4fe93f8) (.leaf 0x36f8db4)) (.leaf 0x158b4fed347)) (.fork (.fork
      (.leaf 0x15c7319cb77) (.leaf 0x56f4c41)) (.leaf 0xe06b68a56ed10a37a8aca)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d50f52) (.leaf 0x18e157294e1)) (.leaf 0x14e147051b7)) (.fork (.fork
      (.leaf 0x18c72adc9f9) (.leaf 0xd3c33605084de0)) (.leaf 0x10ec438901b39d8ce6))) (.fork (.fork
      (.fork (.leaf 0xc7271c7) (.leaf 0xda5d435)) (.leaf 0x170f55fd4df)) (.fork
      (.leaf 0x1743378cd11) (.leaf 0xda5368a5cf50f63d98c46)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ac4aad) (.leaf 0xc7892a9)) (.leaf 0x303b3dacf43)) (.fork (.fork
      (.leaf 0x31d3) (.leaf 0x15bf)) (.leaf 0x31d1c107019))) (.fork (.fork (.fork (.leaf 0x4a5d293)
      (.leaf 0x5d1d4174a250f7436901d36f49dd)) (.leaf 0x34fd4a7527f)) (.fork (.fork
      (.leaf 0x13452dd4b6b) (.leaf 0x142d4a7510d)) (.leaf 0x18d663314eb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37e4df5) (.leaf 0x3b50639d4364a99116)) (.leaf 0x134546d51ab)) (.fork (.fork
      (.leaf 0x14192ae49dd) (.leaf 0x34ecd3a34e6)) (.leaf 0xc76b04a636929d3168aca))) (.fork (.fork
      (.fork (.leaf 0x635d8d3) (.leaf 0x13fa4fe0dbd)) (.leaf 0xd3bd427)) (.fork (.fork
      (.leaf 0x50bcdef) (.leaf 0xacf)) (.leaf 0x31e2c76171d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x312cc47) (.leaf 0xe0895c9)) (.leaf 0x1421440501b)) (.fork (.fork
      (.leaf 0xc2b2a6c9ab) (.leaf 0x1597)) (.leaf 0x39b7da5f68d))) (.fork (.fork (.fork
      (.leaf 0x50ed437) (.leaf 0x4ff93f4)) (.leaf 0x635d425)) (.fork (.fork (.leaf 0x3369316cc39)
      (.leaf 0x101a)) (.leaf 0xe093694572d11437d0ad4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x404d011) (.leaf 0x36965729116)) (.leaf 0x17434a4d1c1)) (.fork (.fork
      (.leaf 0x35092b64ab1) (.leaf 0x3824e069100)) (.leaf 0xd3cb36263494213dc8de2))) (.fork (.fork
      (.fork (.leaf 0xda0b680) (.leaf 0x173c46ad0f9)) (.leaf 0x34fd56f559f)) (.fork
      (.leaf 0x110b3dece77) (.leaf 0xe0eb83063454224a49102))))))

/-- A part of `db10_673`. -/
def db10_673_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27c09ee) (.leaf 0xc0d128b))
      (.leaf 0x15c53e14e95)) (.fork (.fork (.leaf 0x3023) (.leaf 0x5cf1279)) (.leaf 0xda8d8cd)))
      (.fork (.fork (.fork (.leaf 0x49e5275) (.leaf 0x36f0db2)) (.leaf 0x33714a85279)) (.fork
      (.fork (.leaf 0x49dcc37) (.leaf 0xe07559950acf85)) (.leaf 0x1422506134540709dc)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3738dcc) (.leaf 0xe6f1763)) (.leaf 0x36a144850f9)) (.fork
      (.fork (.leaf 0x4aa4ad9) (.leaf 0x15c056f15ba)) (.leaf 0x31b0c081277))) (.fork (.fork (.fork
      (.leaf 0x5cf173a5ce1736) (.leaf 0xc7953fb46d51ab3e1ce8137e4dbd)) (.leaf 0xcda542b)) (.fork
      (.fork (.leaf 0x12753714cf3) (.leaf 0x10f2)) (.leaf 0xc15304a5c3d0ce3cf8c1e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3080c1e) (.leaf 0xd3b95a1)) (.leaf 0x12af447d011))
      (.fork (.fork (.leaf 0xb57271c9a9) (.leaf 0x18d3)) (.leaf 0x381bcda7363))) (.fork (.fork
      (.fork (.leaf 0x509d421) (.leaf 0x3824da5d7475cdd71857054df44550d82ae49c6))
      (.leaf 0x171b4fed351)) (.fork (.fork (.leaf 0x301930a4c1f) (.leaf 0x572901d))
      (.leaf 0xe07368c570510c37b0acc)))) (.fork (.fork (.fork (.fork (.leaf 0x3ddcf71)
      (.leaf 0x39c2e707824da318d65d1d5ca4a48c50)) (.leaf 0x15c74a9d1b7)) (.fork (.fork
      (.leaf 0x33712b3caa7) (.leaf 0x5d094df34409f0)) (.leaf 0x15a25661345))) (.fork (.fork (.fork
      (.leaf 0xcd8f361) (.leaf 0x5cf15ca50650f8)) (.leaf 0xc73d58f)) (.fork (.leaf 0x31eb37e4dbd)
      (.leaf 0x3822e061745)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b44acb)
      (.leaf 0x34fa636942d3de8dea)) (.leaf 0x34fb3decf5d)) (.fork (.fork (.leaf 0x34e5)
      (.leaf 0xf71)) (.leaf 0x381dc137043))) (.fork (.fork (.fork (.leaf 0x4aad2a7)
      (.leaf 0x3d30f42)) (.leaf 0x381b4a6d291)) (.fork (.fork (.leaf 0x1437319cb6d)
      (.leaf 0xe7833789be)) (.leaf 0xcd83356564d0e23708aa2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a0ce81) (.leaf 0x382ada695ca)) (.leaf 0x142b4a6d1ab)) (.fork (.fork
      (.leaf 0x5704acf) (.leaf 0xd3dcc41)) (.leaf 0x2ab0aa227e09dd26f09b2))) (.fork (.fork (.fork
      (.leaf 0x303cc0eb038c0db034) (.leaf 0x1423440cac3)) (.leaf 0x369550d5417)) (.fork (.fork
      (.leaf 0x56fcdef) (.leaf 0x143b)) (.leaf 0xd41b4fc5ccd0ee3d78c3e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x315cc53) (.leaf 0x31dc5c6d0da3d28c2a)) (.leaf 0x144944a501b)) (.fork
      (.fork (.leaf 0xe77271c9bd) (.leaf 0xe07543050b910b440501b)) (.leaf 0xdbe36d0cf3))) (.fork
      (.fork (.fork (.leaf 0x5615581) (.leaf 0x3b5c639543850d92a84a99116)) (.leaf 0x3047509d3f5))
      (.fork (.fork (.leaf 0xe7933a4cdf) (.leaf 0x4a09278)) (.leaf 0xdfa37c0d0f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43cd0ed) (.leaf 0x3cebed63b4e5d195ca)) (.leaf 0xc0ed28d)) (.fork
      (.fork (.leaf 0xe772d5cb4d) (.leaf 0x381d56ed291)) (.leaf 0xd41b37663994373e18df6))) (.fork
      (.fork (.fork (.leaf 0xe08781b) (.leaf 0x63815cb)) (.leaf 0x31d75d1d71f)) (.fork
      (.leaf 0x129b3dece81) (.leaf 0x3b5ced498e550e12a8))))))

/-- A part of `db10_673`. -/
def db10_673_2 : Bank ℕ :=
  .fork db10_673_0 db10_673_1

/-- A part of `db10_673`. -/
def db10_673_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6)
      (.leaf 0x63a95ca50e92aa37e8ada)) (.leaf 0x159d3d74e95)) (.fork (.fork
      (.leaf 0x3b5eed73b5aed63b56) (.leaf 0x173c4fd13ee)) (.leaf 0xe70d765))) (.fork (.fork (.fork
      (.leaf 0x46b11aa) (.leaf 0x39c8572910a)) (.leaf 0x335d4a35279)) (.fork (.fork
      (.leaf 0x110d3174b59) (.leaf 0x15bd3df4c5d)) (.leaf 0x44090f833a09c8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x36f4dbb) (.leaf 0x381c5d051023dc8c52)) (.leaf 0x34fb442d0ed)) (.fork (.fork
      (.leaf 0x4a04ab1) (.leaf 0x4a49290)) (.leaf 0x158e56111b5))) (.fork (.fork (.fork
      (.leaf 0x5c7d719) (.leaf 0xf3afb5f5728f44)) (.leaf 0xcd55417)) (.fork (.fork
      (.leaf 0x1103378cce9) (.leaf 0xaa7)) (.leaf 0x15ca57014df))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d60b56) (.leaf 0x336056550e23708aa2)) (.leaf 0x129b442d011)) (.fork (.fork
      (.leaf 0x3b4d) (.leaf 0x1287)) (.leaf 0x3505cdd734d))) (.fork (.fork (.fork (.leaf 0x5065417)
      (.leaf 0x174757051ab44550f74074a9a)) (.leaf 0x15c750dd347)) (.fork (.fork (.leaf 0x5cecc4b)
      (.leaf 0x5c9529349cd1ad4388cf330c8aa7)) (.leaf 0xe07368c56f510c37b0acc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3dacf69) (.leaf 0x2b68ad0)) (.leaf 0x159f49fd1b7)) (.fork (.fork
      (.leaf 0x31d12b04a99) (.leaf 0x3a5ce7833789be)) (.leaf 0x127e49d11ab3a08cf2))) (.fork (.fork
      (.fork (.leaf 0x31eac7a31e6c7931e2) (.leaf 0x1435)) (.leaf 0xc0d5585)) (.fork
      (.leaf 0x31df37bcdbd) (.leaf 0x382ae0817413dd8c56)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ae0ab6) (.leaf 0x34e6631941d3d98dd6)) (.leaf 0x31d73ddcf4f)) (.fork (.fork
      (.leaf 0x3357) (.leaf 0x1295)) (.leaf 0x3683c10f039))) (.fork (.fork (.fork (.leaf 0x4a8529f)
      (.leaf 0x5639584)) (.leaf 0x368d4a75289)) (.fork (.fork (.leaf 0x13fb30acb6d)
      (.leaf 0x381b50ad29b)) (.leaf 0xc74b1c856250da36e8a9a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf9) (.leaf 0x3dd0f6a)) (.leaf 0x14174a1d1ab)) (.fork (.fork
      (.leaf 0x144b2bac9dd) (.leaf 0xcd74c39)) (.leaf 0x31eec1792b131b8ade))) (.fork (.fork (.fork
      (.leaf 0x63a98e863998e4) (.leaf 0x4fbcc1f2db4a8f)) (.leaf 0xd40d43b)) (.fork (.fork
      (.leaf 0x560cdb3) (.leaf 0xdf8)) (.leaf 0xd41b4fc5cb50ee3d78c3e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3134c4b) (.leaf 0x30545c450ce3cf8c1e)) (.leaf 0x1435445501b)) (.fork
      (.fork (.leaf 0xdd72adc9b3) (.leaf 0x564d2a549f127849d8e97)) (.leaf 0x39c9e0e781b))) (.fork
      (.fork (.fork (.leaf 0x53814de) (.leaf 0x505d0f74074ab7)) (.leaf 0xc09d3f5)) (.fork (.fork
      (.leaf 0x34f73154c41) (.leaf 0x4a4d1c1)) (.leaf 0xada2b409ef)))) (.fork (.fork (.fork (.fork
      (.leaf 0x436d0d9) (.leaf 0xf3afb58ed3b82563ad43a50e142650912964a51117440cad9))
      (.leaf 0x63ad2a9)) (.fork (.fork (.leaf 0x36832b0cab9) (.leaf 0xe07510a))
      (.leaf 0xd3f336c637142b3df0dec))) (.fork (.fork (.fork (.leaf 0xda6f695) (.leaf 0x5cf11ab))
      (.leaf 0xe0f55df)) (.fork (.leaf 0x11b53a54e81) (.leaf 0x39cce7098db50b929e))))))

/-- A part of `db10_673`. -/
def db10_673_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a9caa3) (.leaf 0x304263492973148ac2))
      (.leaf 0x5c7cf4d)) (.fork (.fork (.leaf 0x3053) (.leaf 0xf6b)) (.leaf 0xed7d8e9))) (.fork
      (.fork (.fork (.leaf 0x4a3128a4a21286) (.leaf 0x57292a546d4e81)) (.leaf 0x34ed4a35283))
      (.fork (.fork (.leaf 0x4a2cc4b) (.leaf 0xe074f7d)) (.leaf 0x17425ce14df34409f0)))) (.fork
      (.fork (.fork (.fork (.leaf 0x37c4deb) (.leaf 0x3830634d4224a49102)) (.leaf 0x39bd448510b))
      (.fork (.fork (.leaf 0x13ef2a3c9db) (.leaf 0xcd73358)) (.leaf 0xc74b04263492913148ac2)))
      (.fork (.fork (.fork (.leaf 0x628189e) (.leaf 0xda5f1e557295c750d53fb4fd51ab))
      (.leaf 0xcde543b)) (.fork (.fork (.leaf 0x4fccdb3) (.leaf 0x572d011))
      (.leaf 0x3052c121713))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x30e4c37)
      (.leaf 0xda215bf)) (.leaf 0x13f1434501d)) (.fork (.fork (.leaf 0xb8b27ec9ab) (.leaf 0x1419))
      (.leaf 0x3695d4174e7))) (.fork (.fork (.fork (.leaf 0x50c542d)
      (.leaf 0xed43824da5d8eb63997475cdd5c1537d116)) (.leaf 0x1743508d351)) (.fork (.fork
      (.leaf 0x335d3134c39) (.leaf 0x50b5291)) (.leaf 0xe093694571d11437d0ad4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3df0f7a) (.leaf 0xe09381ce0697413dc8f703148c50))
      (.leaf 0x172f49fd1c1)) (.fork (.fork (.leaf 0x337b2b6caa9) (.leaf 0xe0ab820))
      (.leaf 0x17325ca1351))) (.fork (.fork (.fork (.leaf 0x34ecd3ab4e8d39b4e4)
      (.leaf 0xc77171e5c710da3d28c2a)) (.leaf 0x33715705599)) (.fork (.leaf 0x36813784dd7)
      (.leaf 0x176e5d91679)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b64ad5)
      (.leaf 0x304055fd0ce36b8a8e)) (.leaf 0x11ab406d011)) (.fork (.fork (.leaf 0x368b)
      (.leaf 0x1427)) (.leaf 0x368dc7771c9))) (.fork (.fork (.fork (.leaf 0x4d4134e)
      (.leaf 0x3b50639974757294e144590f7)) (.leaf 0x3ce94ae52af)) (.fork (.fork
      (.leaf 0x158930a4b75) (.leaf 0x56f4ce7316cc39)) (.leaf 0xcd8335656650e23708aa2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d0cf41) (.leaf 0x369ada4173a537cc4b)) (.leaf 0x143f4abd1ab))
      (.fork (.fork (.leaf 0x17112a449f1) (.leaf 0xe0858e1)) (.leaf 0xc4030d8b6b))) (.fork (.fork
      (.fork (.leaf 0x305ac163056c153052) (.leaf 0x30435d19435)) (.leaf 0x382550d5421)) (.fork
      (.fork (.leaf 0x1723370cd0f) (.leaf 0x3503)) (.leaf 0xda5368a5ce50f63d98c46))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3378cdc) (.leaf 0xcda1727)) (.leaf 0x303543e50d5))
      (.fork (.fork (.leaf 0x10f72adc9c7) (.leaf 0x4a4d1034044de3)) (.leaf 0xf4e3d10e83))) (.fork
      (.fork (.fork (.leaf 0x568d59d) (.leaf 0xed718e74aa1116)) (.leaf 0x31c7505d3f9)) (.fork
      (.fork (.leaf 0xf553714cdf) (.leaf 0xc40)) (.leaf 0x12a64a711bf4048e82)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4409100) (.leaf 0xda5543a50e141c506911743e501d)) (.leaf 0xc13d2a1))
      (.fork (.fork (.leaf 0xf7b316cb4d) (.leaf 0x5689598)) (.leaf 0xc543128b77))) (.fork (.fork
      (.fork (.leaf 0xe0af825) (.leaf 0x39b55cf144b442cb6d)) (.leaf 0x33615d05723)) (.fork
      (.leaf 0x4ff4f4d) (.leaf 0xed6bb5063ad4364a99116))))))

/-- A part of `db10_673`. -/
def db10_673_5 : Bank ℕ :=
  .fork db10_673_3 db10_673_4

/-- A part of `db10_673`. -/
def db10_673_6 : Bank ℕ :=
  .fork db10_673_2 db10_673_5

/-- A part of `db10_673`. -/
def db10_673_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc)
      (.leaf 0x635974650992963dd8c56)) (.leaf 0x15933d4ce95)) (.fork (.fork (.leaf 0xed4fb4f)
      (.leaf 0x173c49e127646d49dd)) (.leaf 0xe0a5747))) (.fork (.fork (.fork (.leaf 0x448111e)
      (.leaf 0x1747570511544090f740749db)) (.leaf 0xc78d2ab)) (.fork (.fork (.leaf 0x10db30acb59)
      (.leaf 0x381d50b4aa7)) (.leaf 0xf743da8e97)))) (.fork (.fork (.fork (.fork (.leaf 0x36ccdaf)
      (.leaf 0xda2173b)) (.leaf 0x34e943e50ef)) (.fork (.fork (.leaf 0x49dcaa7)
      (.leaf 0x5ca1722570142e4a9929c4a6d1bf4388e973a08de33438cdc30e0c342b289dd))
      (.leaf 0x13fe4fd11ad))) (.fork (.fork (.fork (.leaf 0x5c517125c4170e)
      (.leaf 0x3cebed7f69a5728f44)) (.leaf 0x31e550d53f9)) (.fork (.fork (.leaf 0x10f7375cce7)
      (.leaf 0x34f5)) (.leaf 0x143450a93514068b6a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2d14b43) (.leaf 0x31c8563d0da36e8a9a)) (.leaf 0x12914405011)) (.fork (.fork
      (.leaf 0x383b) (.leaf 0xc47)) (.leaf 0x34f1cd8734d))) (.fork (.fork (.fork (.leaf 0x4ffd3fb)
      (.leaf 0xc72158e56310da36e8a9a)) (.leaf 0x15bd50b5347)) (.fork (.fork (.leaf 0x5ca4c37)
      (.leaf 0x12a446b4df9)) (.leaf 0x3820da415bb37c0ad0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3dacf67) (.leaf 0x63855ca)) (.leaf 0x159549d51b7)) (.fork (.fork
      (.leaf 0x301b2a6ca91) (.leaf 0x2dd4b562d089a8)) (.leaf 0x10ec438901d39d8ce6))) (.fork (.fork
      (.fork (.leaf 0x31e0c77b1dcc76b1d8) (.leaf 0x50d4f75)) (.leaf 0x1723564d4df)) (.fork
      (.leaf 0x305937e4db3) (.leaf 0xe09381a5d051003dc0c50)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2accaaf) (.leaf 0xc1a92b931e8aea)) (.leaf 0x31cb3dacf4d)) (.fork (.fork
      (.leaf 0x31e7) (.leaf 0xc53)) (.leaf 0x31e5c157019))) (.fork (.fork (.fork (.leaf 0x4a8529b)
      (.leaf 0x3b50639974757294e146ad11643dcdbd)) (.leaf 0x35054a9527d)) (.fork (.fork
      (.leaf 0x13ef307cb6b) (.leaf 0x15bd50b4ce9337cb4f)) (.leaf 0xc10303656050ce36b8a8e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x37e4df7) (.leaf 0x57295c0)) (.leaf 0x134f46fd1ab)) (.fork
      (.fork (.leaf 0x14232b0c9dd) (.leaf 0xd4034fed3f34fa)) (.leaf 0xc79b05663992a73198ad6)))
      (.fork (.fork (.fork (.leaf 0x63858db) (.leaf 0xda5d43536ccc4b)) (.leaf 0xd3fd431)) (.fork
      (.fork (.leaf 0x50e4df9) (.leaf 0x18ea)) (.leaf 0xcdd336a5c950e23d48c32))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x312cc49) (.leaf 0xe0d95dd)) (.leaf 0x142b442d01b)) (.fork
      (.fork (.leaf 0xce7271c9b3) (.leaf 0x15934a9527c49e12763a5ce80)) (.leaf 0x39b5e09781b)))
      (.fork (.fork (.fork (.leaf 0x510143e) (.leaf 0x174750ecf43)) (.leaf 0x638542f)) (.fork
      (.fork (.leaf 0x34ed312cc41) (.leaf 0x129146fcc37)) (.leaf 0x3836da995dd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43550cf) (.leaf 0x50d5117406cb6b)) (.leaf 0x633528b)) (.fork (.fork
      (.leaf 0x350b2b6cab3) (.leaf 0x381bcda129149d4aa7)) (.leaf 0xd3cb36263494233dc8de2))) (.fork
      (.fork (.fork (.leaf 0xda4768d) (.leaf 0x5cf13fb46acb6b)) (.leaf 0xda3d5c1)) (.fork
      (.leaf 0x11153e14e77) (.leaf 0xe0eb830634d4224a49102))))))

/-- A part of `db10_673`. -/
def db10_673_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a40a8e) (.leaf 0x304263492933148ac2))
      (.leaf 0x5c4cf43)) (.fork (.fork (.leaf 0x303f) (.leaf 0x1739)) (.leaf 0x382163858d7)))
      (.fork (.fork (.fork (.leaf 0x4a0d27d)
      (.leaf 0x3697c78973756314e150652a44a6928740690103dacdf9)) (.leaf 0x33774a9d275)) (.fork
      (.fork (.leaf 0x4a04c41) (.leaf 0x381d3dec9db)) (.leaf 0x1420505934740689da)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3788de0) (.leaf 0xc1a18a14fb90ce)) (.leaf 0x39b5445510b)) (.fork
      (.fork (.leaf 0x134f27bc9db) (.leaf 0xc0f3038)) (.leaf 0xc71b03663192893118ab6))) (.fork
      (.fork (.fork (.leaf 0x5d197445d09740) (.leaf 0xc7953fb4a9d1b546acf8737e4dbd))
      (.leaf 0xcda5431)) (.fork (.fork (.leaf 0x1287375ccf1) (.leaf 0x34f0))
      (.leaf 0xc15304a5c450ce3cf8c1e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x30dcc33)
      (.leaf 0x381a56ed10a37a8aca)) (.leaf 0x12b944a5011)) (.fork (.fork (.leaf 0xb6b276c9a9)
      (.leaf 0xf69)) (.leaf 0x39b7cddf36d))) (.fork (.fork (.fork (.leaf 0x50c142e50b142a)
      (.leaf 0x31e2c71d718507141a46ad01a37e4dbd2ae4a9b)) (.leaf 0x17395065351)) (.fork (.fork
      (.leaf 0x335b312cc37) (.leaf 0x572d01d)) (.leaf 0xe09b696571511637d8ad6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ddcf73) (.leaf 0x5db9764)) (.leaf 0x172349cd1bf)) (.fork (.fork
      (.leaf 0x33792b64aa7) (.leaf 0xda510f6)) (.leaf 0x15a25661347))) (.fork (.fork (.fork
      (.leaf 0x337acde3376cdd3372) (.leaf 0x368dc7831dec72542b5064dbd)) (.leaf 0x31e55715589))
      (.fork (.leaf 0x33593764dc5) (.leaf 0xe09b81c5d1d1023dc8c52)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b44acd) (.leaf 0x337663994353e18df6)) (.leaf 0x39b53e14f7b)) (.fork
      (.fork (.leaf 0x34f9) (.leaf 0xf77)) (.leaf 0x39b7c15f04d))) (.fork (.fork (.fork
      (.leaf 0x4ae92b8) (.leaf 0xe0931e0c74704d5d1d70f57055814d4511543dd0ce4074dae307ca9b))
      (.leaf 0x38254a95291)) (.fork (.fork (.leaf 0x144b31ecb6d) (.leaf 0x3108c38))
      (.leaf 0xcd8335656550e23708aa2)))) (.fork (.fork (.fork (.fork (.leaf 0x3d0cf3f)
      (.leaf 0xda6b6905cf173a3db0c4c)) (.leaf 0x14354a951ab)) (.fork (.fork (.leaf 0x167927e49ef)
      (.leaf 0xd3b5283)) (.leaf 0xab22aa09dd))) (.fork (.fork (.fork (.leaf 0xc10f041)
      (.leaf 0x14354fc0db32db4a8f)) (.leaf 0x381b50ad421)) (.fork (.fork (.leaf 0x5724df9)
      (.leaf 0x1436)) (.leaf 0xda5b68c5cdd0f83da0c48))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3170c5a) (.leaf 0x33745c8d0e23d48c32)) (.leaf 0x568d0f1)) (.fork (.fork
      (.leaf 0x101d27749c9) (.leaf 0x33745c8d4e14a912783a5ce8230dcaa7)) (.leaf 0xf4e3d10e81)))
      (.fork (.fork (.fork (.leaf 0x56615965651592) (.leaf 0x1439)) (.leaf 0x305550d53ef)) (.fork
      (.fork (.leaf 0xe8333cccdf) (.leaf 0x46acc37)) (.leaf 0xdf837b8d11)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43e10f6) (.leaf 0xe0936945729114)) (.leaf 0xc12529d)) (.fork (.fork
      (.leaf 0xe952dd4b4d) (.leaf 0x2ac0aa6)) (.leaf 0xc543128b75))) (.fork (.fork (.fork
      (.leaf 0x382ae0a3826e093822) (.leaf 0x30684fb90ce)) (.leaf 0xc78d71f)) (.fork
      (.leaf 0x12a73e1ce83) (.leaf 0x3b5ced498e750e12a8))))))

/-- A part of `db10_673`. -/
def db10_673_9 : Bank ℕ :=
  .fork db10_673_7 db10_673_8

/-- A part of `db10_673`. -/
def db10_673_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27709da) (.leaf 0x31c663192873118ab6))
      (.leaf 0x15bb3dece95)) (.fork (.fork (.leaf 0xed7fb5d) (.leaf 0xe6dd117442cf87))
      (.leaf 0x369b63ad8cd))) (.fork (.fork (.fork (.leaf 0x47011be) (.leaf 0x3100c36))
      (.leaf 0x33634a4d275)) (.fork (.fork (.leaf 0x1117319cb59) (.leaf 0xf5f3d54cdf))
      (.leaf 0x12904a191b74040cf0)))) (.fork (.fork (.fork (.fork (.leaf 0x36fcdbd)
      (.leaf 0xe089745)) (.leaf 0x368144050f7)) (.fork (.fork (.leaf 0x4a7cacf) (.leaf 0x50e9436))
      (.leaf 0x171e5c511bf))) (.fork (.fork (.fork (.leaf 0x5cc97305cb972c) (.leaf 0x382a5d18def))
      (.leaf 0xcd5541d)) (.fork (.fork (.leaf 0x11c13444cf3) (.leaf 0xab3))
      (.leaf 0x18ea6381679))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2db4b6b)
      (.leaf 0x336056650e23708aa2)) (.leaf 0x12a54455011)) (.fork (.fork (.leaf 0xb4326cc9a9)
      (.leaf 0x303b)) (.leaf 0x3691cdc735d))) (.fork (.fork (.fork (.leaf 0x5075419)
      (.leaf 0x3b50da5d8eb5cdd71c5c6141a4a6928c4a2911643dd0103dacdf92adca9b))
      (.leaf 0x170f4fbd34f)) (.fork (.fork (.leaf 0x5d14c55) (.leaf 0x5c9529349cd1ad33ccc37))
      (.leaf 0x3818da215bf)))) (.fork (.fork (.fork (.fork (.leaf 0x3db4f6b) (.leaf 0x37e8df0))
      (.leaf 0x15bd4a751b7)) (.fork (.fork (.leaf 0x31e32b64a9b) (.leaf 0x508934540709dc))
      (.leaf 0x127c49c91ad3a00cf0))) (.fork (.fork (.fork (.leaf 0x335ccd6b358cd5b354)
      (.leaf 0xda5573c4a1d1ad)) (.leaf 0x3055571557f)) (.fork (.leaf 0x31e137c4dbf)
      (.leaf 0xe09b81c5d0d1023dc8c52)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b08ac0) (.leaf 0x336263494233dc8de2)) (.leaf 0x336d3df4f55)) (.fork (.fork
      (.leaf 0x336b) (.leaf 0x1745)) (.leaf 0x3691c14703d))) (.fork (.fork (.fork (.leaf 0x4a9d2a5)
      (.leaf 0x18e6571d58456094374fd13f24d152a52ddcad6)) (.leaf 0x36954a95287)) (.fork (.fork
      (.leaf 0x142d3174b6d) (.leaf 0x336856f542b)) (.leaf 0x31cec71158d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x39e4e77) (.leaf 0x37e0dee)) (.leaf 0x14214a451ab)) (.fork (.fork
      (.leaf 0x5684ab1) (.leaf 0xcd9cc37)) (.leaf 0xab02a989db))) (.fork (.fork (.fork
      (.leaf 0xc06b018) (.leaf 0x31e550d4c4b)) (.leaf 0x368d50b5419)) (.fork (.fork
      (.leaf 0x5634dbd) (.leaf 0x350b)) (.leaf 0x3508d3f972f43c0c40))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x315cc51) (.leaf 0x30545c550ce3cf8c1e)) (.leaf 0x143f447d01b)) (.fork
      (.fork (.leaf 0xde12b049b3) (.leaf 0x12a64a90ad9)) (.leaf 0xdbe36d0cf1))) (.fork (.fork
      (.fork (.leaf 0x53ad4e9) (.leaf 0x36975d1d1bf4454f44)) (.leaf 0x303d50753f5)) (.fork (.fork
      (.leaf 0x39b7319cc5d) (.leaf 0x34f0cd80de0)) (.leaf 0xada2b409f1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43a50e3) (.leaf 0x3cebed63b4e5d195ca3dd4c55)) (.leaf 0xc0d5289)) (.fork
      (.fork (.leaf 0xcdf2d3cb45) (.leaf 0xe07529149d0aa7)) (.leaf 0x34f8cda142f))) (.fork (.fork
      (.fork (.leaf 0x36a4da8b6a0da7b69c) (.leaf 0xe0955c056f91174428dea)) (.leaf 0x303d5cf5715))
      (.fork (.leaf 0x12733d4ce81) (.leaf 0x39cce7098dd50b929e))))))

/-- A part of `db10_673`. -/
def db10_673_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a9caa5) (.leaf 0x305663992a53198ad6))
      (.leaf 0x5d14f75)) (.fork (.fork (.leaf 0x31b1) (.leaf 0xc54)) (.leaf 0xed758eb))) (.fork
      (.fork (.fork (.leaf 0x4a592944a49290) (.leaf 0x433cc212d649ab)) (.leaf 0x34f74a5d283))
      (.fork (.fork (.leaf 0x4a54c55) (.leaf 0x1102)) (.leaf 0x17465cf14e1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37c4ded) (.leaf 0x39c8637542a4a6910a)) (.leaf 0x3ce944a511f)) (.fork (.fork
      (.leaf 0x13fb2a6c9dd) (.leaf 0xcdc336ecdb3368)) (.leaf 0x31cec0f9295))) (.fork (.fork (.fork
      (.leaf 0x63598d463498d0) (.leaf 0xc13703ac0d17155704c55)) (.leaf 0xd3bd421)) (.fork (.fork
      (.leaf 0x4ff4dbd) (.leaf 0x15c0)) (.leaf 0xc79b1dc5c650da3d28c2a))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x310cc3f) (.leaf 0x3696571511637d8ad6)) (.leaf 0x141743dd01b)) (.fork
      (.fork (.leaf 0xc212a449ab) (.leaf 0x335b)) (.leaf 0x3825d4174f1))) (.fork (.fork (.fork
      (.leaf 0x50e943850d9434) (.leaf 0x3d38f44)) (.leaf 0x633541b)) (.fork (.fork
      (.leaf 0x33673154c37) (.leaf 0x33684a4527849d501b)) (.leaf 0x382ada695c737e8ada)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3e18f84) (.leaf 0x57294374d1cb6d)) (.leaf 0x17394a251c1))
      (.fork (.fork (.leaf 0x35012b3cab1) (.leaf 0x3825445d103404cad9))
      (.leaf 0xd39b356631941d3d98dd6))) (.fork (.fork (.fork (.leaf 0x3500d3fb4fcd3eb4f8)
      (.leaf 0x5cf1419)) (.leaf 0x337b572d599)) (.fork (.leaf 0x10e33d4ce77)
      (.leaf 0x3068c17989f4fb90ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b64ad7)
      (.leaf 0xc0d1583)) (.leaf 0x1273438d011)) (.fork (.fork (.leaf 0x369f) (.leaf 0x128c))
      (.leaf 0x381bc76f1d1))) (.fork (.fork (.fork (.leaf 0x4fd53ef)
      (.leaf 0x3056c1317145c490d03d00c20)) (.leaf 0x157f4fbd345)) (.fork (.fork
      (.leaf 0x15bd3174b77) (.leaf 0x142d4434c5d)) (.leaf 0x34eed3915a1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d34f4b) (.leaf 0x3158c4c)) (.leaf 0x14494ae51ab)) (.fork (.fork
      (.leaf 0x17372adc9ef) (.leaf 0x30424a44ac2)) (.leaf 0xc4030d8b6d))) (.fork (.fork (.fork
      (.leaf 0xc1af069) (.leaf 0xc78cad9)) (.leaf 0x3b515105437)) (.fork (.fork
      (.leaf 0x17393764d11) (.leaf 0x3504)) (.leaf 0x369ada417393db0c4c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x33a4ce7) (.leaf 0xd409731)) (.leaf 0x305544550cf)) (.fork (.fork
      (.leaf 0x11012b049c7) (.leaf 0x33745c8d5934a9127830dcaa7)) (.leaf 0x10da43410132d609c8)))
      (.fork (.fork (.fork (.leaf 0x57055bd) (.leaf 0x3cebed7d5cb4458f43)) (.leaf 0x31d7509d3ff))
      (.fork (.fork (.leaf 0xf5f373ccdf) (.leaf 0x1281)) (.leaf 0x12a44a691c14040e80)))) (.fork
      (.fork (.fork (.fork (.leaf 0x443110a) (.leaf 0xf3af824da3173c572941c506928c4a291173da0c48))
      (.leaf 0xc755297)) (.fork (.fork (.leaf 0xf853194b4d)
      (.leaf 0x3374cd85726508529349f11b733c4c372a9c9dd)) (.leaf 0x3dc8f683a54e7833789be))) (.fork
      (.fork (.fork (.leaf 0xe6db9b4) (.leaf 0x13f44fc13ee)) (.leaf 0xcda5723)) (.fork
      (.leaf 0x506cf6b) (.leaf 0x5c7958e4ff90de3d38dbe))))))

/-- A part of `db10_673`. -/
def db10_673_12 : Bank ℕ :=
  .fork db10_673_10 db10_673_11

/-- A part of `db10_673`. -/
def db10_673_13 : Bank ℕ :=
  .fork db10_673_9 db10_673_12

/-- A part of `db10_673`. -/
def db10_673_14 : Bank ℕ :=
  .fork db10_673_6 db10_673_13

/-- A part of `db10_673`. -/
def db10_673_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d09b2)
      (.leaf 0x633173c507128c3db0c4c)) (.leaf 0x509cf75)) (.fork (.fork (.leaf 0xe7379c9)
      (.leaf 0xe70573c)) (.leaf 0xe08d747))) (.fork (.fork (.fork (.leaf 0x445d115)
      (.leaf 0x1115442cb57)) (.leaf 0xc78d2a7)) (.fork (.fork (.leaf 0x101d2db4b59)
      (.leaf 0x381d50b51ad)) (.leaf 0x3dc8f683a5ce7833789be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3440d0e) (.leaf 0x36945ce50f63d98c46)) (.leaf 0x337544550e3)) (.fork (.fork
      (.leaf 0x112b2bac9c9) (.leaf 0x570142e4a6d29149d51bf3d4ce97378caca))
      (.leaf 0x13f84fb91ad2da89da))) (.fork (.fork (.fork (.leaf 0x59e9678) (.leaf 0x36975729114))
      (.leaf 0x31e150c53ff)) (.fork (.fork (.leaf 0x10ef373cce9) (.leaf 0x34f7))
      (.leaf 0x143a50c134f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d10b42)
      (.leaf 0xc73958d)) (.leaf 0x128943e5013)) (.fork (.fork (.leaf 0x3827) (.leaf 0x141c))
      (.leaf 0x34e9cd6734f))) (.fork (.fork (.fork (.leaf 0x4ffd3f9)
      (.leaf 0x31d15d1d5c144550f74074a99)) (.leaf 0x15bb50ad345)) (.fork (.fork (.leaf 0x5c9cc37)
      (.leaf 0x15bd)) (.leaf 0xe07368c56ed10c37b0acc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d78f5c) (.leaf 0x63ad8e1537cc55)) (.leaf 0x159349cd1b5)) (.fork (.fork
      (.leaf 0x30192a64a8f) (.leaf 0xd3c3360508cde0)) (.leaf 0x10ee439101b39e0ce8))) (.fork (.fork
      (.fork (.leaf 0x31d6c7531d2c7431ce) (.leaf 0xc0d141a50593f13dacf43)) (.leaf 0x171b562d4e1))
      (.fork (.leaf 0x304f37bcdb3) (.leaf 0xda5b68c5cf50f83da0c48)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ac4aaf) (.leaf 0xc7b92b131b8ade)) (.leaf 0x303d3dacf43)) (.fork
      (.fork (.leaf 0x31d9) (.leaf 0xc51)) (.leaf 0x31ddc13701b))) (.fork (.fork (.fork
      (.leaf 0x4a8129e4a7129a) (.leaf 0xc7971c857295894368dba319c9ab)) (.leaf 0x35014a85283))
      (.fork (.fork (.leaf 0x13472ddcb6d) (.leaf 0x56f542d33a4cdf2d3cab1))
      (.leaf 0xc10303655fd0ce36b8a8e)))) (.fork (.fork (.fork (.fork (.leaf 0x37ecdf5)
      (.leaf 0x3b5063ad4364a99116)) (.leaf 0x134746dd1ad)) (.fork (.fork (.leaf 0x14212b049db)
      (.leaf 0xd3db4f4d3c34ee)) (.leaf 0xc79b05663992a53198ad6))) (.fork (.fork (.fork
      (.leaf 0x63818de63718da) (.leaf 0xc15171236ccc1e)) (.leaf 0xd3d5427)) (.fork (.fork
      (.leaf 0x50c4def) (.leaf 0xdef)) (.leaf 0xcdd336a5c8d0e23d48c32))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3134c47) (.leaf 0x3696572d11637d8ad6)) (.leaf 0x1423440d01d)) (.fork
      (.fork (.leaf 0xcdf26fc9b5) (.leaf 0xcdd17285c990e23d48c32)) (.leaf 0x39c5da97691))) (.fork
      (.fork (.fork (.leaf 0x50ed439) (.leaf 0x36975d1d43a50e12a846b5115)) (.leaf 0x637d431))
      (.fork (.fork (.leaf 0x34eb312cc41) (.leaf 0xcda4c37)) (.leaf 0xe09b696572d11637d8ad6))))
      (.fork (.fork (.fork (.fork (.leaf 0x407101a)
      (.leaf 0xf3afb58ed3b82563ad43a50e14344a59294445d103)) (.leaf 0x175f4abd1bf)) (.fork (.fork
      (.leaf 0x350b2b64ab1) (.leaf 0xe0a8def)) (.leaf 0xd3c336063414233dc0de0))) (.fork (.fork
      (.fork (.leaf 0x3690da3b68cda2b688) (.leaf 0x173c572d1ab)) (.leaf 0xda255c1)) (.fork
      (.leaf 0x110d3df4e79) (.leaf 0xe0e382e634d4204a41100))))))

/-- A part of `db10_673`. -/
def db10_673_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27e89f8) (.leaf 0x304263492913148ac2))
      (.leaf 0x15c73e1ce97)) (.fork (.fork (.leaf 0x3037) (.leaf 0x173c)) (.leaf 0x381d63758d3)))
      (.fork (.fork (.fork (.leaf 0x4a0928049f927c) (.leaf 0xda5f03450651ab3dace8137e4db3))
      (.leaf 0x33754a95273)) (.fork (.fork (.leaf 0x49e4c37) (.leaf 0x381d3e149db))
      (.leaf 0x14265071345)))) (.fork (.fork (.fork (.fork (.leaf 0x3760dd6)
      (.leaf 0xc1a189f4fb90ce)) (.leaf 0x383744ad101)) (.fork (.fork (.leaf 0x4aacad9)
      (.leaf 0x5d09740)) (.leaf 0xc71b03663192873118ab6))) (.fork (.fork (.fork (.leaf 0x5cf5739)
      (.leaf 0x31e557154354fecdbd)) (.leaf 0xcda542d)) (.fork (.fork (.leaf 0x127f373ccf3)
      (.leaf 0x34ef)) (.leaf 0xc15b04c5c3d0d03d00c20))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30a8c28) (.leaf 0x34e8568d0ee3738aae)) (.leaf 0x12b14485013)) (.fork (.fork
      (.leaf 0xb5927249ab) (.leaf 0xf67)) (.leaf 0x381dcdb7363))) (.fork (.fork (.fork
      (.leaf 0x509d423) (.leaf 0x31e55c6d42a4ff93fc46ad01a27bc9db)) (.leaf 0x1737505d34f)) (.fork
      (.fork (.leaf 0x304d3174c21) (.leaf 0x49cd1bf33ccc37)) (.leaf 0xe093694571511437d0ad4))))
      (.fork (.fork (.fork (.fork (.leaf 0x3dd4f73) (.leaf 0x63598cc)) (.leaf 0x15db4aed1b7))
      (.fork (.fork (.leaf 0x33712b44aa9) (.leaf 0x50a93514068b6a)) (.leaf 0x159c56494e84d1ce94)))
      (.fork (.fork (.fork (.leaf 0x3370cdbb36ccdab368) (.leaf 0x173c50651ad)) (.leaf 0xc75558f))
      (.fork (.leaf 0x334d3734dc3) (.leaf 0xe09381a5d1d1003dc0c50)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b3cacd) (.leaf 0xcda142f)) (.leaf 0x35053e14f5d)) (.fork (.fork
      (.leaf 0x34f3) (.leaf 0xf73)) (.leaf 0x3839c1a7041))) (.fork (.fork (.fork (.leaf 0x4ac12ae)
      (.leaf 0x3824c7831d1c13701b5d1d70f570535144550f74074a9b)) (.leaf 0x381d4a75293)) (.fork
      (.fork (.leaf 0x143f31bcb6b) (.leaf 0x56f4ce92d3cab1)) (.leaf 0xcd8b358564d0e43710aa4))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf 0x3150c4a)) (.leaf 0x142d4a751ad))
      (.fork (.fork (.leaf 0x572cad9) (.leaf 0xcd75279)) (.leaf 0xab02a989dd))) (.fork (.fork
      (.fork (.leaf 0x3046c113042c10303e) (.leaf 0xc795435)) (.leaf 0x369750dd419)) (.fork (.fork
      (.leaf 0x5704def) (.leaf 0x3820)) (.leaf 0xda5368a5cdd0f63d98c46))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x315cc55) (.leaf 0xc78971d)) (.leaf 0x144b44ad01d)) (.fork (.fork
      (.leaf 0x101b276c9c7) (.leaf 0xcdb572357014e14a992a04a7929c3a5ce8230dcaca))
      (.leaf 0xf4c3d08e81))) (.fork (.fork (.fork (.leaf 0x563958c5629588)
      (.leaf 0x3cebed7f69a5d194384aa1116)) (.leaf 0x305150c53f5)) (.fork (.fork
      (.leaf 0xe8133c4cdd) (.leaf 0x15ca4a91013)) (.leaf 0x37d0dea3444ce63370b42)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43cd0ef) (.leaf 0x3ceb406d011)) (.leaf 0xc115297)) (.fork (.fork
      (.leaf 0xe792d64b4f) (.leaf 0x129b442cf7b)) (.leaf 0x3140c462dd4b562d089a8))) (.fork (.fork
      (.fork (.leaf 0xe08781d) (.leaf 0x5cf111f)) (.leaf 0xc77d71f)) (.fork (.leaf 0x12a53e14e81)
      (.leaf 0xed6bb50639d4364a99116))))))

/-- A part of `db10_673`. -/
def db10_673_17 : Bank ℕ :=
  .fork db10_673_15 db10_673_16

/-- A part of `db10_673`. -/
def db10_673_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27249c7) (.leaf 0xc081277))
      (.leaf 0x159f3d7ce97)) (.fork (.fork (.leaf 0xed7fb59) (.leaf 0x173c512510b))
      (.leaf 0x369163858cd))) (.fork (.fork (.fork (.leaf 0x46d91b4) (.leaf 0x111539dcb57))
      (.leaf 0x33614a45273)) (.fork (.fork (.leaf 0x11153194b57) (.leaf 0xd3f55bd4a74ab1))
      (.leaf 0x12964a311b5)))) (.fork (.fork (.fork (.fork (.leaf 0x36fcdbb)
      (.leaf 0x381c5d0d1023dc8c52)) (.leaf 0x34fd44350ef)) (.fork (.fork (.leaf 0x4a0cab1)
      (.leaf 0x5089420)) (.leaf 0x158e56111b7))) (.fork (.fork (.fork (.leaf 0x5ca17265c91722)
      (.leaf 0x3824e0697465d11100)) (.leaf 0xcd55419)) (.fork (.fork (.leaf 0x11bf343ccf1)
      (.leaf 0xab0)) (.leaf 0x15ca57014e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2db0b6a)
      (.leaf 0xcd51597)) (.leaf 0x129d4435013)) (.fork (.fork (.leaf 0x3b5b) (.leaf 0x3035))
      (.leaf 0x3683cd8f359))) (.fork (.fork (.fork (.leaf 0x5075417)
      (.leaf 0xed43697c78b1c663ad7475cdd29a44590f74040df9)) (.leaf 0x15d95125345)) (.fork (.fork
      (.leaf 0x5cf4c4b) (.leaf 0x4a4527346fcc37)) (.leaf 0x3820da415bd37c0ad0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3db4f69) (.leaf 0xe707824e0758dd63597474a48c50))
      (.leaf 0x15bb4a6d1b5)) (.fork (.fork (.leaf 0x31e32b64a99) (.leaf 0x4a411b74040cf0))
      (.leaf 0x128249e11ab))) (.fork (.fork (.fork (.leaf 0xcd3b34c) (.leaf 0x382b5d1d2a84a911ad))
      (.leaf 0xc0ed585)) (.fork (.leaf 0x31e137bcdbd) (.leaf 0xe09381a5d0d1003dc0c50)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ae4ab7) (.leaf 0x336263494213dc8de2))
      (.leaf 0x334f3d7cf55)) (.fork (.fork (.leaf 0x335f) (.leaf 0x1297)) (.leaf 0x368dc137039)))
      (.fork (.fork (.fork (.leaf 0x4aa92a84a992a4) (.leaf 0x15ca50dd2a546d51ab))
      (.leaf 0x36914a8528d)) (.fork (.fork (.leaf 0x142b316cb6b) (.leaf 0xcda15bd4a74aa7))
      (.leaf 0xc74b1c8562d0da36e8a9a)))) (.fork (.fork (.fork (.fork (.leaf 0x39e0e76)
      (.leaf 0x509941c)) (.leaf 0x14194a251ad)) (.fork (.fork (.leaf 0x5664aa7) (.leaf 0xcd94c37))
      (.leaf 0x31fac1a92b931e8aea))) (.fork (.fork (.fork (.leaf 0x63ad8e7)
      (.leaf 0xc0e573c5ce97112adca91)) (.leaf 0xd42543b)) (.fork (.fork (.leaf 0x5614db3)
      (.leaf 0x382b)) (.leaf 0x3508d3f972d43c0c40))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3154c51) (.leaf 0xc121713)) (.leaf 0x1437445d01d)) (.fork (.fork
      (.leaf 0xdd92ae49b5) (.leaf 0xcdd12a749d4aa7)) (.leaf 0xdbc36c8cf1))) (.fork (.fork (.fork
      (.leaf 0x53a94e8) (.leaf 0xda5d7475cdd4374454f442dac9c6)) (.leaf 0x303950653f1)) (.fork
      (.fork (.leaf 0x39b53194c5b) (.leaf 0x336056610e23708aa2)) (.leaf 0xad82b389f1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x437d0db) (.leaf 0x6331747)) (.leaf 0xc0d5287)) (.fork (.fork
      (.leaf 0xcdd2d34b43) (.leaf 0xcda129d49d51ab2b3c9db)) (.leaf 0xd3eb36a636942d3de8dea)))
      (.fork (.fork (.fork (.leaf 0xda6f697) (.leaf 0x173c4074df9)) (.leaf 0x30395ce5711)) (.fork
      (.leaf 0x11b73a5ce83) (.leaf 0xe7239be637542a4a6910a))))))

/-- A part of `db10_673`. -/
def db10_673_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa3) (.leaf 0x31da636929d3168aca))
      (.leaf 0x5cf4f6b)) (.fork (.fork (.leaf 0x305f) (.leaf 0x3689)) (.leaf 0xed5d8eb))) (.fork
      (.fork (.fork (.leaf 0x4a35287) (.leaf 0xc1358e64a951153198ad6)) (.leaf 0x34f14a4527d))
      (.fork (.fork (.leaf 0x4a34c4b) (.leaf 0x381d)) (.leaf 0x17465cf14df)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37bcded) (.leaf 0x39c8636d42a4a6910a)) (.leaf 0x3b5944a5115)) (.fork (.fork
      (.leaf 0x13f92a649db) (.leaf 0xcd9b364cd8b360)) (.leaf 0xc74b04263492933148ac2))) (.fork
      (.fork (.fork (.leaf 0x63358c7) (.leaf 0x3697c7955ca571d4354fed3f5)) (.leaf 0xd3ad41d))
      (.fork (.fork (.leaf 0x4fd4db3) (.leaf 0x15cb)) (.leaf 0xc15304a5c550ce3cf8c1e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3104c3f) (.leaf 0x381a570510a37a8aca))
      (.leaf 0x13fb436d01d)) (.fork (.fork (.leaf 0xc1f2a3c9a9) (.leaf 0x3355))
      (.leaf 0x381bd3ef4f1))) (.fork (.fork (.fork (.leaf 0x50c542f)
      (.leaf 0x31e25d1d7395c6171246ad0f74068df92ae4a9b)) (.leaf 0x17615105351)) (.fork (.fork
      (.leaf 0x33653154c37) (.leaf 0xcda143050b127849d501b)) (.leaf 0xe09b696571d11637d8ad6))))
      (.fork (.fork (.fork (.fork (.leaf 0x3df4f7b) (.leaf 0x3824e07381a5d197443dc8f703148c50))
      (.leaf 0x17374a1d1bf)) (.fork (.fork (.leaf 0x34ff2b3cab1) (.leaf 0x3824e07381a))
      (.leaf 0xd39b35663194173d98dd6))) (.fork (.fork (.fork (.leaf 0x34f6d3d34f2d3c34ee)
      (.leaf 0x173c572d419)) (.leaf 0x3377571d595)) (.fork (.leaf 0x10133a0ce79)
      (.leaf 0x176e5d9167b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b6cad5)
      (.leaf 0x304056050ce36b8a8e)) (.leaf 0x11ad4075013)) (.fork (.fork (.leaf 0x3693)
      (.leaf 0xc4c)) (.leaf 0x3695c7971c7))) (.fork (.fork (.fork (.leaf 0x4fd13f24fc13ee)
      (.leaf 0xda5173c5ce90f63d98c46)) (.leaf 0x14e14d45347)) (.fork (.fork (.leaf 0x158b30acb77)
      (.leaf 0x15bd3decc5b)) (.leaf 0xd3cb4e856750ee3738aae)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d14f43) (.leaf 0x3dd8f6c)) (.leaf 0x14414ac51ad)) (.fork (.fork
      (.leaf 0x171b2a6c9f1) (.leaf 0xe0ad8eb)) (.leaf 0xc4230e0b6b))) (.fork (.fork (.fork
      (.leaf 0xc15f055) (.leaf 0x304350d4db3)) (.leaf 0x382b50ed427)) (.fork (.fork
      (.leaf 0x17253714d11) (.leaf 0x3824)) (.leaf 0xda5b68c5ce50f83da0c48))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x33a0ce6) (.leaf 0x34fc5cb50ee3d78c3e)) (.leaf 0x304144050cf))
      (.fork (.fork (.leaf 0x10f92ae49c9) (.leaf 0xcd88de2)) (.leaf 0x10d843390132d589c6))) (.fork
      (.fork (.fork (.leaf 0x57015be56f15ba) (.leaf 0xed7d8ea4aa1116)) (.leaf 0x31c950653fb))
      (.fork (.fork (.leaf 0xf5d3734cdd) (.leaf 0xc43)) (.leaf 0x12aa4a811bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x440d101) (.leaf 0xf3af69550e9438507141a4aa92a84a3128a445d0f9))
      (.leaf 0xc73d297)) (.fork (.fork (.leaf 0xf7d3174b4f) (.leaf 0x17285c9927346fccf1))
      (.leaf 0xc563130b77))) (.fork (.fork (.fork (.leaf 0x383ee0f383ae0e3836)
      (.leaf 0xc1517124fbcb6b)) (.leaf 0x33635d0d725)) (.fork (.leaf 0x4ffcf4d)
      (.leaf 0x5c515844fd10d43d10db4))))))

/-- A part of `db10_673`. -/
def db10_673_20 : Bank ℕ :=
  .fork db10_673_18 db10_673_19

/-- A part of `db10_673`. -/
def db10_673_21 : Bank ℕ :=
  .fork db10_673_17 db10_673_20

/-- A part of `db10_673`. -/
def db10_673_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd)
      (.leaf 0x63815c050c12a037c0ad0)) (.leaf 0x15953d54e97)) (.fork (.fork (.leaf 0xed4fb51)
      (.leaf 0x5cf14494fd510b)) (.leaf 0x383f5dbd747))) (.fork (.fork (.fork (.leaf 0x44a9128)
      (.leaf 0x110d39e4b59)) (.leaf 0x33594a25275)) (.fork (.fork (.leaf 0x110b316cb57)
      (.leaf 0xe07542d3e149db)) (.leaf 0xf763db0e97)))) (.fork (.fork (.fork (.fork
      (.leaf 0x36d4db3) (.leaf 0x36945cf50f63d98c46)) (.leaf 0x34ef440d0f3)) (.fork (.fork
      (.leaf 0x49e4aa7) (.leaf 0x3374564d27c49e0c372a9c9dd)) (.leaf 0x158a56014ea46d4b76))) (.fork
      (.fork (.fork (.leaf 0x5c7971c5c69718) (.leaf 0xe0717465d11102)) (.leaf 0x31eb50ed3ff))
      (.fork (.fork (.leaf 0x10f93764ce9) (.leaf 0x1278)) (.leaf 0x143a50c1351))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2d38b4c) (.leaf 0x3360564d0e23708aa2)) (.leaf 0x1293440d013))
      (.fork (.fork (.leaf 0x39bf) (.leaf 0xc49)) (.leaf 0x34fdcdb734f))) (.fork (.fork (.fork
      (.leaf 0x507141a5061416) (.leaf 0x31c65d1cab6)) (.leaf 0x15c550d5345)) (.fork (.fork
      (.leaf 0x5cccc41) (.leaf 0x5c9529349cd1ad4388f5230c8aa7)) (.leaf 0xe06b68a56f510a37a8aca))))
      (.fork (.fork (.fork (.fork (.leaf 0x3db4f67) (.leaf 0x4a5928c)) (.leaf 0x159d49f51b5))
      (.fork (.fork (.leaf 0x30392ae4a91) (.leaf 0x3a54e7833789be)) (.leaf 0x10ee439101d39e0ce8)))
      (.fork (.fork (.fork (.leaf 0xc7771db) (.leaf 0x50d5351)) (.leaf 0x30295665585)) (.fork
      (.leaf 0x305b37e4db3) (.leaf 0xe09b81c5d051023dc8c52)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2accab1) (.leaf 0x34e663194173d98dd6)) (.leaf 0x31cd3dacf4d)) (.fork (.fork
      (.leaf 0x31fb) (.leaf 0xc57)) (.leaf 0x336dc137025))) (.fork (.fork (.fork (.leaf 0x4a8529d)
      (.leaf 0xda5d2aa4aa128c4a2911543dd011)) (.leaf 0x350b4aad283)) (.fork (.fork
      (.leaf 0x13f930a4b6b) (.leaf 0x56f4ce9337cb4f)) (.leaf 0x303ec0d1583)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37ecdf7) (.leaf 0x50e9430)) (.leaf 0x135147051ad)) (.fork (.fork
      (.leaf 0x143f2b7c9db) (.leaf 0xd42b508d413502)) (.leaf 0x31e2c1492a9))) (.fork (.fork (.fork
      (.leaf 0x63858dd) (.leaf 0x3695572928c4a2911743e5013)) (.leaf 0xd40d437)) (.fork (.fork
      (.leaf 0x50ecdf9) (.leaf 0xad8)) (.leaf 0x3372cda1727))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3134c49) (.leaf 0x30545c3d0ce3cf8c1e)) (.leaf 0x142d443501d)) (.fork (.fork
      (.leaf 0xce927249b5) (.leaf 0x4a9929c4048e82)) (.leaf 0x39c1e0c781d))) (.fork (.fork (.fork
      (.leaf 0x5129448) (.leaf 0x5d1d7394d451ab43dd01a3d0ca9b)) (.leaf 0xc0853f5)) (.fork (.fork
      (.leaf 0x34f53154c41) (.leaf 0x46fcc37)) (.leaf 0xad82b389ef)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43550d1) (.leaf 0x38254a59294445d103404cad9)) (.leaf 0x638529f)) (.fork (.fork
      (.leaf 0x36812b04ab7) (.leaf 0xe07529b4a451ab)) (.leaf 0xd3eb36a636942b3de8dea))) (.fork
      (.fork (.fork (.leaf 0xda5f695) (.leaf 0x46ad1214075013)) (.leaf 0xe08d5cb)) (.fork
      (.leaf 0x11173e1ce79) (.leaf 0xe7239be636d42a4a6910a))))))

/-- A part of `db10_673`. -/
def db10_673_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a68a98) (.leaf 0xc739295))
      (.leaf 0x5c54f43)) (.fork (.fork (.leaf 0x304b) (.leaf 0xc4b)) (.leaf 0x382b63ad8d7))) (.fork
      (.fork (.fork (.leaf 0x4a0d27f) (.leaf 0xed418e65d1d5ca538541944590f7))
      (.leaf 0x34e94a2527f)) (.fork (.fork (.leaf 0x4a0cc41) (.leaf 0xe0749db))
      (.leaf 0x14265071347)))) (.fork (.fork (.fork (.fork (.leaf 0x37bcdeb)
      (.leaf 0x383063454224a49102)) (.leaf 0x39b7445d10d)) (.fork (.fork (.leaf 0x135127c49dd)
      (.leaf 0xc14304ec133048)) (.leaf 0x31c4c0d128b))) (.fork (.fork (.fork
      (.leaf 0x5d917625d8175e) (.leaf 0x369757294354a291ab4434f86)) (.leaf 0xcdbd431)) (.fork
      (.fork (.leaf 0x1293378ccf3) (.leaf 0x15cb50ad1ad)) (.leaf 0xc15b04c5c450d03d00c20)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x30dcc35) (.leaf 0x381a56f510a37a8aca))
      (.leaf 0x12bb44ad013)) (.fork (.fork (.leaf 0xb6d27749ab) (.leaf 0x1417))
      (.leaf 0x3681d3c74e7))) (.fork (.fork (.fork (.leaf 0x50c542b) (.leaf 0xac1271c9b3))
      (.leaf 0x1741508534f)) (.fork (.fork (.leaf 0x335d312cc37)
      (.leaf 0x381bcda142b4a8129e49e1275443501b)) (.leaf 0x382ada695c537e8ada)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ddcf75) (.leaf 0xe0ab8205d197443dd8c56)) (.leaf 0x172549d51c1))
      (.fork (.fork (.leaf 0x337b2b64aa7) (.leaf 0x3696da310f8)) (.leaf 0x172c5c896784d44d0e)))
      (.fork (.fork (.fork (.leaf 0xcddf375) (.leaf 0x142b442cc5b)) (.leaf 0x336d56f5595)) (.fork
      (.leaf 0x34f13784dcd) (.leaf 0x3b4ce6f1763)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b44acf) (.leaf 0x337663994373e18df6)) (.leaf 0x39b73e1cf7d)) (.fork (.fork
      (.leaf 0x3507) (.leaf 0x1425)) (.leaf 0x3681c7471c7))) (.fork (.fork (.fork (.leaf 0x4d19344)
      (.leaf 0xc74701956050ce36b8a99)) (.leaf 0x382b4aad297)) (.fork (.fork (.leaf 0x15813084b77)
      (.leaf 0x15bd33a4b4f)) (.leaf 0x335ecd51597)))) (.fork (.fork (.fork (.fork (.leaf 0x3d14f3f)
      (.leaf 0x4aa92a0)) (.leaf 0x14374a9d1ad)) (.fork (.fork (.leaf 0x170f2a3c9ef)
      (.leaf 0xc0f53f5)) (.leaf 0x30f8c342e28b6b2d38b44))) (.fork (.fork (.fork
      (.leaf 0x3050c13b04cc12b048) (.leaf 0x31e250d4dbd)) (.leaf 0x381d50b5423)) (.fork (.fork
      (.leaf 0x572cdf9) (.leaf 0x381b)) (.leaf 0x369ada417373db0c4c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3198c64) (.leaf 0x33745c950e23d48c32)) (.leaf 0x303543dd0d5)) (.fork
      (.fork (.leaf 0x10cf2a3c9c7) (.leaf 0x4a6d10b3dece83)) (.leaf 0xf4c3d08e83))) (.fork (.fork
      (.fork (.leaf 0x56895a0567959c) (.leaf 0x63a98e0)) (.leaf 0x305750dd3f1)) (.fork (.fork
      (.leaf 0xf53370ccdd) (.leaf 0xc37)) (.leaf 0xdfa37c0d11)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43e50f7) (.leaf 0x3696da3173c5ce90f83da0c48)) (.leaf 0xc1252a1)) (.fork (.fork
      (.leaf 0xe972ddcb4f) (.leaf 0x568159c4a0927c46dd1ab)) (.leaf 0xc563130b75))) (.fork (.fork
      (.fork (.leaf 0xe097823) (.leaf 0xe0770685cf13f5)) (.leaf 0xc7a571f)) (.fork
      (.leaf 0x4fd4f43) (.leaf 0xed63b4e63ad4344a91114))))))

/-- A part of `db10_673`. -/
def db10_673_24 : Bank ℕ :=
  .fork db10_673_22 db10_673_23

/-- A part of `db10_673`. -/
def db10_673_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27749db) (.leaf 0x31c663192893118ab6))
      (.leaf 0x15bd3df4e97)) (.fork (.fork (.leaf 0xf3abce8) (.leaf 0x5cf110b)) (.leaf 0xda758cd)))
      (.fork (.fork (.fork (.leaf 0x49e127649d1272)
      (.leaf 0x3697da4736ecda335463994354a851ab3e18f7b37d8c4b)) (.leaf 0x336d4a75275)) (.fork
      (.fork (.leaf 0x112b31ecb59) (.leaf 0x4404de3339c9c7)) (.leaf 0x12964a311b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3710dc2) (.leaf 0x381c5d1d1023dc8c52)) (.leaf 0x3683440d0f9)) (.fork
      (.fork (.leaf 0x4a84acf) (.leaf 0x15985651592)) (.leaf 0x171e5c511c1))) (.fork (.fork (.fork
      (.leaf 0x5ccd72d) (.leaf 0xda5f691cdbb368cd518e650d52a146ad1154434f8637d8c4b))
      (.leaf 0xcd6d41d)) (.fork (.fork (.leaf 0x1273370ccf1) (.leaf 0x15a3))
      (.leaf 0x18ea638167b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2dd8b74)
      (.leaf 0x34e856750ee3738aae)) (.leaf 0x12a7445d013)) (.fork (.fork (.leaf 0xb4f26fc9ab)
      (.leaf 0x18d1)) (.leaf 0x3697cddf359))) (.fork (.fork (.fork (.leaf 0x50994245089420)
      (.leaf 0x3824da5d7475cdd5c1537d1154360db32ae49c6)) (.leaf 0x17114fc5351)) (.fork (.fork
      (.leaf 0x5d1cc55) (.leaf 0x49ccf53370ccf3)) (.leaf 0xe06b68a570510a37a8aca)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3dd4f71) (.leaf 0xe70b9c1e09368c63758d65d1d5c14a48c50))
      (.leaf 0x15c54a951b5)) (.fork (.fork (.leaf 0x336f2b3caa7) (.leaf 0x508134740689da))
      (.leaf 0x128249e11ad))) (.fork (.fork (.fork (.leaf 0x3366cd93362cd8335e)
      (.leaf 0x173c572d5be50651ad)) (.leaf 0x3057571d581)) (.fork (.leaf 0x31e937e4dbd)
      (.leaf 0x382ae0817433dd8c56)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b3cacb)
      (.leaf 0x34fa636942b3de8dea)) (.leaf 0x33753e14f53)) (.fork (.fork (.leaf 0x3373)
      (.leaf 0x1747)) (.leaf 0x3697c15f039))) (.fork (.fork (.fork (.leaf 0x4aad2a5)
      (.leaf 0x158456093ef4d14b6b)) (.leaf 0x36974a9d289)) (.fork (.fork (.leaf 0x14353194b6b)
      (.leaf 0x631cdd92d3cb432ab0aa227749bf)) (.leaf 0xc74b1c8563d0da36e8a9a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a08e80) (.leaf 0x2b60ace)) (.leaf 0x14234a4d1ad)) (.fork (.fork
      (.leaf 0x568cab1) (.leaf 0xd3d4c41)) (.leaf 0xab22aa09db))) (.fork (.fork (.fork
      (.leaf 0x3028c09b024c08b020) (.leaf 0x304036cca8e)) (.leaf 0x369150c541d)) (.fork (.fork
      (.leaf 0x563cdbd) (.leaf 0x3509)) (.leaf 0x3502d3e1731))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3154c53) (.leaf 0x31dc5c650da3d28c2a)) (.leaf 0x1441448501d)) (.fork (.fork
      (.leaf 0xde32b0c9b5) (.leaf 0xe09129b440d013)) (.leaf 0xdbc36c8cf3))) (.fork (.fork (.fork
      (.leaf 0x5611582560157e) (.leaf 0x3cebed7f69a5d195ca50e12a8)) (.leaf 0x3043508d3f1)) (.fork
      (.fork (.leaf 0xe77339ccdd) (.leaf 0xdc230dcaa7)) (.leaf 0xdf837b8d0f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43a50e5) (.leaf 0x5d1973c)) (.leaf 0xc0d528d)) (.fork (.fork
      (.leaf 0xce92d64b45) (.leaf 0xd3f1732572d59f4a6927f47050ee4040c3e))
      (.leaf 0xd41b37663994353e18df6))) (.fork (.fork (.fork (.leaf 0xe07781b) (.leaf 0x5cf101d))
      (.leaf 0x31c75cdd719)) (.fork (.leaf 0x127f3d7ce83) (.leaf 0xed6bb5063954364a99116))))))

/-- A part of `db10_673`. -/
def db10_673_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa7) (.leaf 0x305663992a73198ad6))
      (.leaf 0x5d1cf75)) (.fork (.fork (.leaf 0x31c5) (.leaf 0xf74)) (.leaf 0x31c9c0e701b))) (.fork
      (.fork (.fork (.leaf 0x4a5d291) (.leaf 0x572958c53852a546ad1154068e8136f4c67))
      (.leaf 0x34fb4a6d27d)) (.fork (.fork (.leaf 0x4a5cc55) (.leaf 0x1101))
      (.leaf 0x18d663314e9)))) (.fork (.fork (.fork (.fork (.leaf 0x37c4def)
      (.leaf 0x3b5063954364a99116)) (.leaf 0x3ceb44ad121)) (.fork (.fork (.leaf 0x14172adc9db)
      (.leaf 0xcdeb378cddb374)) (.leaf 0xc74b04263492973148ac2))) (.fork (.fork (.fork
      (.leaf 0x635d8d1) (.leaf 0x31e550d53fb)) (.leaf 0xd3bd423)) (.fork (.fork (.leaf 0x4ffcdbd)
      (.leaf 0x18e1)) (.leaf 0xc79b1dc5c6d0da3d28c2a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x310cc41) (.leaf 0x3696571d11637d8ad6)) (.leaf 0x141943e501d)) (.fork (.fork
      (.leaf 0xc292a649a9) (.leaf 0x34eb)) (.leaf 0x39b5d4174fb))) (.fork (.fork (.fork
      (.leaf 0x50ed435) (.leaf 0x5c79714)) (.leaf 0x6355427)) (.fork (.fork (.leaf 0x3369316cc37)
      (.leaf 0x101d)) (.leaf 0x3822da495c9)))) (.fork (.fork (.fork (.fork (.leaf 0x4049010)
      (.leaf 0x1129406d011)) (.leaf 0x17414a451bf)) (.fork (.fork (.leaf 0x34ff2b3cab3)
      (.leaf 0xe071102)) (.leaf 0xd3c336063414213dc0de0))) (.fork (.fork (.fork
      (.leaf 0x350ad423506d413502) (.leaf 0x36955d1d5ca43e501d)) (.leaf 0x34fb56ed59d)) (.fork
      (.leaf 0x10ef3d7ce79) (.leaf 0x3068c1798a14fb90ce)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b6cad7) (.leaf 0x31c856250da36e8a9a)) (.leaf 0x127f43bd013)) (.fork (.fork
      (.leaf 0x36a7) (.leaf 0x18d6)) (.leaf 0x3825c7971d1))) (.fork (.fork (.fork (.leaf 0x4fd53f1)
      (.leaf 0x1747570511544050f74074ac3)) (.leaf 0x15814fc5347)) (.fork (.fork
      (.leaf 0x15c53194b75) (.leaf 0x56f542b)) (.leaf 0xd3cb4e8568d0ee3738aae)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d3cf4d) (.leaf 0x63855ca5384c4c)) (.leaf 0x144b4aed1ad)) (.fork
      (.fork (.leaf 0x17392ae49f1) (.leaf 0x34e66318dd6)) (.leaf 0xc4230e0b6d))) (.fork (.fork
      (.fork (.leaf 0x31ccc72b1c8c71b1c4) (.leaf 0x14354fc0a8f)) (.leaf 0x3ce9512543f)) (.fork
      (.fork (.leaf 0x17413784d0f) (.leaf 0x0)) (.leaf 0x3692da2173b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x33c8cf0) (.leaf 0x34fc5ccd0ee3d78c3e)) (.leaf 0x31c743dd0d9)) (.fork
      (.fork (.leaf 0x11032b0c9c9) (.leaf 0x159349ccf53)) (.leaf 0x13fa4fc11ab2db09dc))) (.fork
      (.fork (.fork (.leaf 0x57295c857195c4)
      (.leaf 0x3697c0d141a4aa92a44a3128a47051ab4040f6b3d0cdf9)) (.leaf 0x31db50ad3f9)) (.fork
      (.fork (.leaf 0x101133c4ce7) (.leaf 0x1283)) (.leaf 0x12a64a711c14048e82)))) (.fork (.fork
      (.fork (.fork (.leaf 0x443510b) (.leaf 0xda5d43a50e141c506911543dd01b)) (.leaf 0xc77d2a1))
      (.fork (.fork (.leaf 0xf87319cb4f) (.leaf 0x381d56ed1c1)) (.leaf 0xf743da8e95))) (.fork
      (.fork (.fork (.leaf 0x39c4e70b9c0e6fb9bc) (.leaf 0xe6d573c512d10b)) (.leaf 0xcda5725))
      (.fork (.leaf 0x5074f6b) (.leaf 0x5ca159849e10e830e0aa8))))))

/-- A part of `db10_673`. -/
def db10_673_27 : Bank ℕ :=
  .fork db10_673_25 db10_673_26

/-- A part of `db10_673`. -/
def db10_673_28 : Bank ℕ :=
  .fork db10_673_24 db10_673_27

/-- A part of `db10_673`. -/
def db10_673_29 : Bank ℕ :=
  .fork db10_673_21 db10_673_28

/-- A part of `db10_673`. -/
def db10_673_30 : Bank ℕ :=
  .fork db10_673_14 db10_673_29

/-- The clauses of the refutation of the board 10_673. -/
def db10_673 : Bank ℕ :=
  db10_673_30

end RACatalog.S4N0.RA2997
