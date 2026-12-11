/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_907 of $2997_{3013}$

The board of the chart 907 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db10_907.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_907. -/
def board10_907 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4430882208828421, 0x822088220882218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1906320c6306d6b5, 0x318def7bdef79084,
        0x6b40c6f78c6f7bde, 0x63210631826b5ad, 0xbdef7bdef7908f79, 0x5ad031bdef78c631,
        0x420c6418c131ad6b, 0x6f7bdef7908f7bde, 0xd6b40c631bdef78c, 0x8c6420c6098c6b5a,
        0x7bdef2108f7bdef7, 0xb5ad0f7bde318c6f, 0x6320c6304c6322d6, 0xde4211ef7bdef78c,
        0xad6b43de31bdef7b, 0x78c64182632106b5, 0x423def7bde318c6f, 0x6b5ad0f7bde31bde,
        0xde320c13190641ad, 0x3def7bc631bde31b, 0x5ad6b43de31bde42, 0x318c609906418c8b,
        0xe31bdef18c6f7bde, 0xd6b5ad0f7bde423d, 0xbde304c8320c831a, 0x1bde318def78c6f7,
        0xb5ad6b43de423de3, 0x631826318c632108, 0xdef7bdef7bde318c, 0x3def7bc2423def7b,
        0xfcc1378def1bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff098de37bc6f7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307ff37bc637bde4, 0xffffffffffffffff,
        0x1ef7bdef13ffffff, 0xc26ffcdef18def79, 0xffffffffffffffff, 0xf7bdef7bc2ffffff,
        0x1fffff31bde37bc8, 0xffffffffffffffcc, 0x3def7bdef13fffff, 0x9bffffcc6f78def2,
        0xfffffffffffffff0, 0xef7bdef7bc2fffff, 0xffffffff78c6f791, 0xfffffffffffe6307,
        0x7bdef7bdef1bffff, 0xffffffffde31bde4, 0xffffffffffff9826, 0x1ef7bdef7bc4ffff,
        0xbffffffff78c6f79, 0xffffffffffffe131, 0xf7bc6f7bdef0bfff, 0xfffffffffc6f7bc8,
        0xfffffffffcc60fff, 0x3def1bdef7bc6fff, 0xffffffffff1bdef2, 0xffffffffff304dff,
        0x8f7bc6f7bdef13ff, 0xffffffffffc6f7bc, 0xffffffffffc2637f, 0x7bc637bdef7bc2ff,
        0xfffffffffff78de4, 0xffffffffcc1fffff, 0x1ef18def7bdef13f, 0xfffffffffffde379,
        0xfffffffff09bffff, 0xf78de37bdef7bc2f, 0xffffffffffff1bc8, 0xfffffff307ffffff,
        0x3de378def7bdef13, 0xffffffffffffc6f2, 0xfffffffc26ffffff, 0xe378def1bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x78de37bc6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xc6f1bc6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf1bc6f1bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbdef7bc631bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef7bdef18c6f7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xe9000000000000, 0x0, 0x0, 0xc9800000000000, 0x0, 0x0,
        0xc3200000000000, 0x0, 0x0, 0x1c0300000000000, 0x0, 0x0, 0x380101000000000, 0x0, 0x0,
        0x300021800000000, 0x0, 0x0, 0x300010a00000000, 0x0, 0x0, 0x300000a40000000, 0x0, 0x0,
        0x300000540000000, 0x0, 0x0, 0x30000001c000000])⟩

/-- A part of `db10_907`. -/
def db10_907_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2590962) (.leaf 0x1a8064117884070a2d))
      (.fork (.leaf 0x69cca27) (.leaf 0x64b560f))) (.fork (.fork (.leaf 0x63c58ed)
      (.leaf 0x3274c9a979334c0bb4)) (.fork (.leaf 0xc9bd4c7) (.leaf 0x30f9)))) (.fork (.fork (.fork
      (.leaf 0x414d04d) (.leaf 0x161a58413db)) (.fork (.leaf 0x19094c65279) (.leaf 0x161b))) (.fork
      (.fork (.leaf 0x1ab3) (.leaf 0x2890a1a)) (.leaf 0x2f796ac5a75)))) (.fork (.fork (.fork (.fork
      (.leaf 0x34ccd2f) (.leaf 0xd1e3450c5d)) (.fork (.leaf 0x583d021) (.leaf 0x17934f6d053)))
      (.fork (.fork (.leaf 0x2f56bd52f52bd42f4e) (.leaf 0x69c9281)) (.leaf 0x2dd7643d8f1))) (.fork
      (.fork (.fork (.leaf 0x52cd4b1) (.leaf 0xc3830d658453124068d22)) (.fork (.leaf 0x32774d2d323)
      (.leaf 0x30e0))) (.fork (.fork (.leaf 0x3273) (.leaf 0x2f5c4048d1a))
      (.leaf 0x325bc3870cf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2978a5c)
      (.leaf 0x1ab264d94c24138a5d)) (.fork (.leaf 0x586cd31) (.leaf 0x3275bd45ab16a35053))) (.fork
      (.fork (.leaf 0x6aa5aa7) (.leaf 0x69f97864068a2d)) (.leaf 0x2f575e5d783))) (.fork (.fork
      (.fork (.leaf 0x4c8d31f) (.leaf 0x14b252a13db)) (.fork (.leaf 0xb7c5341) (.leaf 0xd23)))
      (.fork (.fork (.leaf 0x2f67) (.leaf 0x30cdbd1d3e54068a1b)) (.leaf 0x30edb7d6dcd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x405d011) (.leaf 0x1a7269a1281)) (.fork (.leaf 0x2df9412500d)
      (.leaf 0x2dd569cd02b))) (.fork (.fork (.leaf 0xdb9b6e4) (.leaf 0x30e058453124068d22))
      (.leaf 0x2dd56a25a6b))) (.fork (.fork (.fork (.leaf 0x586d619) (.leaf 0x10524120f73)) (.fork
      (.leaf 0x2f7f531d48b) (.leaf 0x1a72))) (.fork (.fork (.leaf 0x63b4a19)
      (.leaf 0x30f8c3b9904407101a3498baa)) (.leaf 0x69d98fa5df94864048a21)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x289ca25) (.leaf 0x1aa864b14b84110a53)) (.fork
      (.leaf 0x4c8cbb5) (.leaf 0x2de84018d0e))) (.fork (.fork (.leaf 0x64dd935)
      (.leaf 0x18fa5df94864048a23)) (.fork (.leaf 0x2dd15e35779) (.leaf 0x1905)))) (.fork (.fork
      (.fork (.leaf 0x49e5277) (.leaf 0x17965e313e7)) (.fork (.leaf 0x1a8f4c8d283) (.leaf 0x1610)))
      (.fork (.fork (.leaf 0x2df3) (.leaf 0x2898a1c)) (.leaf 0x32756adda8d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3dc8f70) (.leaf 0x148a5201257)) (.fork (.leaf 0x1aaf414cf85)
      (.leaf 0x63b53db))) (.fork (.fork (.leaf 0xc38f0e1) (.leaf 0xb7a15f94018d0e))
      (.leaf 0x30ef64bd907))) (.fork (.fork (.fork (.leaf 0x531d4c3)
      (.leaf 0xc97b254586d31e4098d2e)) (.fork (.leaf 0x2e03531d481) (.leaf 0x30cc))) (.fork (.fork
      (.leaf 0x522ca25) (.leaf 0x1936530904e)) (.leaf 0x128249e0965))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x347cd1b) (.leaf 0xa262870963)) (.fork (.leaf 0x4d04ecb)
      (.leaf 0x4a01276))) (.fork (.fork (.leaf 0x2ddab762dd6b752dd2) (.leaf 0x6a994b64108a55))
      (.leaf 0xc9bd797))) (.fork (.fork (.fork (.leaf 0x520547d) (.leaf 0x2de8b7795f94018d0e))
      (.fork (.leaf 0xbd55323) (.leaf 0xbab))) (.fork (.fork (.leaf 0x30df) (.leaf 0x3b50eca))
      (.leaf 0x3271bde6f51)))) (.fork (.fork (.fork (.fork (.leaf 0x40ad025) (.leaf 0x102a4080f5f))
      (.fork (.leaf 0x3277414d02b) (.leaf 0x101b))) (.fork (.fork (.leaf 0x192b) (.leaf 0x52c94a8))
      (.leaf 0x2f516a3da73))) (.fork (.fork (.fork (.leaf 0x5e0d77f) (.leaf 0x14c652f13e7)) (.fork
      (.leaf 0xc3e54c7) (.leaf 0x14c6))) (.fork (.fork (.leaf 0x64a4a53) (.leaf 0xbd454c7522d323))
      (.leaf 0x69d98fa5df94864048a27))))))

/-- A part of `db10_907`. -/
def db10_907_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2874a1b) (.leaf 0x1a8a64397924098a37))
      (.fork (.leaf 0x6a1ca37) (.leaf 0x5e5978c))) (.fork (.fork (.leaf 0x190864199046409900)
      (.leaf 0x1a6a5dc947a4018a1d)) (.fork (.leaf 0xc355611) (.leaf 0x192d)))) (.fork (.fork (.fork
      (.leaf 0x4959254) (.leaf 0x161a58413dd)) (.fork (.leaf 0x1a874c8d281) (.leaf 0x1323))) (.fork
      (.fork (.leaf 0x2dd3) (.leaf 0x405900c)) (.leaf 0x326f6ac5a8d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d50f52) (.leaf 0x10164030f55)) (.fork (.leaf 0x1a8740acf85) (.leaf 0x4f6d053)))
      (.fork (.fork (.leaf 0x2f7ebdf2f7abde2f76) (.leaf 0xc9694b1)) (.leaf 0x2dff64dd8f1))) (.fork
      (.fork (.fork (.leaf 0x52f54b9) (.leaf 0x325ac941619)) (.fork (.leaf 0xb73d481)
      (.leaf 0x30cf))) (.fork (.fork (.leaf 0x405ca25) (.leaf 0xc3670cdbd2adceb72102134a4a1b))
      (.leaf 0x128249e0963))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3198c64)
      (.leaf 0x1ab264d94c24138a5f)) (.fork (.leaf 0x2dd134a4d15) (.leaf 0x6a39a884c8d281))) (.fork
      (.fork (.leaf 0xb70adc0) (.leaf 0x64397924098a37)) (.leaf 0xbddd783))) (.fork (.fork (.fork
      (.leaf 0x4f993e4) (.leaf 0x14b252a13dd)) (.fork (.leaf 0xbd2d319) (.leaf 0x1313))) (.fork
      (.fork (.leaf 0x2f7b) (.leaf 0x1901)) (.leaf 0x30cdbd46f47)))) (.fork (.fork (.fork (.fork
      (.leaf 0x408501b) (.leaf 0xd3234a0c67)) (.fork (.leaf 0x2f5740ad017) (.leaf 0x102b))) (.fork
      (.fork (.leaf 0x18f7) (.leaf 0x3254586d31e4098d2e)) (.leaf 0x2f4769fda75))) (.fork (.fork
      (.fork (.leaf 0x5de5775) (.leaf 0x134a4d0126b)) (.fork (.leaf 0xc3a54bd) (.leaf 0x100c)))
      (.fork (.fork (.leaf 0x6404a2b) (.leaf 0x64b58f1)) (.leaf 0x1a7263d8a25)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28d8a34) (.leaf 0x1aa864b14b84110a55)) (.fork
      (.leaf 0x5844d27) (.leaf 0x6aa192c52e1044))) (.fork (.fork (.leaf 0x6a05a7f)
      (.leaf 0x18fa5df94864048a27)) (.fork (.leaf 0xb7dd779) (.leaf 0x30ee)))) (.fork (.fork (.fork
      (.leaf 0x4c65315) (.leaf 0x325ac3794b1)) (.fork (.leaf 0xb73d319) (.leaf 0x1318))) (.fork
      (.fork (.leaf 0x2f45) (.leaf 0x40a9020)) (.leaf 0x2f51b756dc1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4035007) (.leaf 0x17825de126b)) (.fork (.leaf 0x2dd1408500d) (.leaf 0x13db))) (.fork
      (.fork (.leaf 0xc957253) (.leaf 0xbd716034048d1a)) (.leaf 0x36e764dd92d))) (.fork (.fork
      (.fork (.leaf 0x5809600) (.leaf 0xed43b28df7)) (.fork (.leaf 0xbd5548b) (.leaf 0xa24)))
      (.fork (.fork (.leaf 0x5e0ca25) (.leaf 0x6ac1934530104c)) (.leaf 0x69a98ee5dc947a4018a1d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a4d25) (.leaf 0xa262870965)) (.fork
      (.leaf 0x52f4ecb) (.leaf 0x190e5e49026))) (.fork (.fork (.leaf 0x2e02b802dfeb7f2dfa)
      (.leaf 0x64d94c24138a5f)) (.leaf 0x2dc163ed8ed))) (.fork (.fork (.fork (.leaf 0x522d487)
      (.leaf 0x2f66bd716034048d1a)) (.fork (.leaf 0xbdf534b) (.leaf 0x2dcf))) (.fork (.fork
      (.leaf 0x3251) (.leaf 0x161952f4a25)) (.leaf 0x36e5bde6f6f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4125043) (.leaf 0x13224c61257)) (.fork (.leaf 0x5865323) (.leaf 0x160f))) (.fork
      (.fork (.leaf 0x1a77) (.leaf 0x5229480)) (.leaf 0x2f516a25a75))) (.fork (.fork (.fork
      (.leaf 0x5e597945e49790) (.leaf 0x30f8c3b97893498baa)) (.fork (.leaf 0xc9ad4bd)
      (.leaf 0x18f0))) (.fork (.fork (.leaf 0x69cca21) (.leaf 0x32756ac1a8e6a2105340acf87))
      (.leaf 0x1a8064117884070a2b))))))

/-- A part of `db10_907`. -/
def db10_907_2 : Bank ℕ :=
  .fork db10_907_0 db10_907_1

/-- A part of `db10_907`. -/
def db10_907_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2870a1a2860a16)
      (.leaf 0x1a8a64397924098a35)) (.fork (.leaf 0x6a1ca35) (.leaf 0x1a8963b560f))) (.fork (.fork
      (.leaf 0x63ed8f9) (.leaf 0x63b0a1b)) (.fork (.leaf 0xc9d54c7) (.leaf 0x2dcc)))) (.fork (.fork
      (.fork (.leaf 0x414d04f) (.leaf 0x161858393dd)) (.fork (.leaf 0x69cd283) (.leaf 0xd33)))
      (.fork (.fork (.leaf 0x2dcb) (.leaf 0x4c89318)) (.leaf 0x32756ac5a87)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37d8df4) (.leaf 0x10164030f53)) (.fork (.leaf 0x586502b)
      (.leaf 0x18ed4f6d053))) (.fork (.fork (.leaf 0x2f74bdcaf70bdbaf6c) (.leaf 0xc3514a7))
      (.leaf 0x2df564b58f1))) (.fork (.fork (.fork (.leaf 0x52f54b7)
      (.leaf 0xc38b0d858453144070d24)) (.fork (.leaf 0xb725481) (.leaf 0x30e3))) (.fork (.fork
      (.leaf 0x4034a1b) (.leaf 0xc366f49b73adc834a4a1b)) (.leaf 0x128049d8963))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3170c5a) (.leaf 0x1ab064d14c04130a5f)) (.fork (.leaf 0x5e54d33)
      (.leaf 0xc9d53db))) (.fork (.fork (.leaf 0x1ab66ad1ab26ac1aae) (.leaf 0x64397924098a35))
      (.leaf 0xbdcd783))) (.fork (.fork (.fork (.leaf 0x4f713da) (.leaf 0x14b052993dd)) (.fork
      (.leaf 0xb7dd341) (.leaf 0xd25))) (.fork (.fork (.leaf 0x2f6d) (.leaf 0x4a09278))
      (.leaf 0x325db7a6dd5)))) (.fork (.fork (.fork (.fork (.leaf 0x405d013) (.leaf 0xd3234a0c65))
      (.fork (.leaf 0x2f4d4085017) (.leaf 0x69cd02b))) (.fork (.fork (.leaf 0x18ef)
      (.leaf 0xc969619)) (.leaf 0x2dfd6ac5a6b))) (.fork (.fork (.fork (.leaf 0x5de5773)
      (.leaf 0x134a4d01269)) (.fork (.leaf 0xc3554a9) (.leaf 0x14bd))) (.fork (.fork
      (.leaf 0x63b4a1d) (.leaf 0x52a53db)) (.leaf 0x69d98fa5df94864048a23)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28b0a2a) (.leaf 0x1aa664a94b64108a55)) (.fork
      (.leaf 0x583cd29) (.leaf 0x1a8f5e353db))) (.fork (.fork (.leaf 0x69b5a6b) (.leaf 0x69c8a25))
      (.fork (.leaf 0xb7c5779) (.leaf 0x1906)))) (.fork (.fork (.fork (.leaf 0x4c65313)
      (.leaf 0x3250c3514a7)) (.fork (.leaf 0xb725319) (.leaf 0xd28))) (.fork (.fork (.leaf 0x2dfb)
      (.leaf 0x34c8d28)) (.leaf 0x2f49b736dc3)))) (.fork (.fork (.fork (.fork (.leaf 0x3e18f84)
      (.leaf 0x17825de1269)) (.fork (.leaf 0x1aaf414cf87) (.leaf 0x58613db))) (.fork (.fork
      (.leaf 0x30f0c3bb0ecc3ab0e8) (.leaf 0xbd716014048d1a)) (.leaf 0x30ef64c5907))) (.fork (.fork
      (.fork (.leaf 0x57e15f6) (.leaf 0xed43b28df5)) (.fork (.leaf 0xbd3d48b) (.leaf 0xa1b)))
      (.fork (.fork (.leaf 0x5de4a1b) (.leaf 0x1929)) (.leaf 0x1a6863b0a1b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x34a4d23) (.leaf 0xa242868965)) (.fork (.leaf 0x4d2ced5)
      (.leaf 0x1ab16a39a884f6d053))) (.fork (.fork (.leaf 0x2df8b7dadf4b7cadf0)
      (.leaf 0x64d94c24138a5d)) (.leaf 0xc9d5797))) (.fork (.fork (.fork (.leaf 0x522d485)
      (.leaf 0x2f66bd716014048d1a)) (.fork (.leaf 0xbddd34b) (.leaf 0x2dc9))) (.fork (.fork
      (.leaf 0x30eb) (.leaf 0x4149048)) (.leaf 0x3275bddef51)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40ad027) (.leaf 0x13224c61255)) (.fork (.leaf 0x583d319) (.leaf 0x101d))) (.fork
      (.fork (.leaf 0x1a69) (.leaf 0x53194bc)) (.leaf 0x2f576a35a73))) (.fork (.fork (.fork
      (.leaf 0x5e35787) (.leaf 0x30f8c3b97873498baa)) (.fork (.leaf 0xc96d4b3) (.leaf 0x2dd1)))
      (.fork (.fork (.leaf 0x64a4a55) (.leaf 0x1aa652d9042)) (.leaf 0x1a7e64097864068a2b))))))

/-- A part of `db10_907`. -/
def db10_907_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2898a242888a20)
      (.leaf 0x1aa664a94b64108a53)) (.fork (.leaf 0x4c64bab) (.leaf 0x1a895e353db))) (.fork (.fork
      (.leaf 0x193064b992c64a9928) (.leaf 0x18fa5df94864048a21)) (.fork (.leaf 0xc96d61b)
      (.leaf 0x1909)))) (.fork (.fork (.fork (.leaf 0x49a9268) (.leaf 0x17965e313e5)) (.fork
      (.leaf 0x1a8d4c8d281) (.leaf 0x325a))) (.fork (.fork (.leaf 0x2ddf) (.leaf 0x63e9783))
      (.leaf 0x32756ad5a8d)))) (.fork (.fork (.fork (.fork (.leaf 0x3d78f5c) (.leaf 0x148a5201255))
      (.fork (.leaf 0x1a8740acf87) (.leaf 0x190f4f6d281))) (.fork (.fork (.leaf 0xc33b0cc)
      (.leaf 0xb7a15f74018d0e)) (.leaf 0x2f7164b58fb))) (.fork (.fork (.fork (.leaf 0x531d4c1)
      (.leaf 0xc973252586d31c4090d2c)) (.fork (.leaf 0x2df952f5481) (.leaf 0x30d8))) (.fork (.fork
      (.leaf 0x5204a1b) (.leaf 0x6a019045e2101c)) (.leaf 0x128049d8965))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3454d0f) (.leaf 0xa242868963)) (.fork (.leaf 0x2f5734ccd1f)
      (.leaf 0x1a87))) (.fork (.fork (.leaf 0x2dd0b73adccb72adc8) (.leaf 0x6a994b64108a53))
      (.leaf 0xbdf5783))) (.fork (.fork (.fork (.leaf 0x520547b) (.leaf 0x2de8b7795f74018d0e))
      (.fork (.leaf 0xbd3d323) (.leaf 0x1315))) (.fork (.fork (.leaf 0x30d7) (.leaf 0x4d29340))
      (.leaf 0x30d9bd76f49)))) (.fork (.fork (.fork (.fork (.leaf 0x408501d) (.leaf 0x102a4080f5d))
      (.fork (.leaf 0x2f7f414d017) (.leaf 0x1020))) (.fork (.fork (.leaf 0x1903) (.leaf 0x52c14a6))
      (.leaf 0x2f516a35a73))) (.fork (.fork (.fork (.leaf 0x5e0d77d) (.leaf 0x14c652f13e5)) (.fork
      (.leaf 0xc3bd4bd) (.leaf 0x1283))) (.fork (.fork (.leaf 0x6404a2d) (.leaf 0x63c100d))
      (.leaf 0x69d18f85df14844040a27)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2950a52) (.leaf 0x1ab064d14c04130a5d)) (.fork (.leaf 0x5864d33)
      (.leaf 0x192c52f5049))) (.fork (.fork (.leaf 0x1a8e6a31a8a6a21a86) (.leaf 0x69f97864068a2b))
      (.fork (.leaf 0xb805779) (.leaf 0x0)))) (.fork (.fork (.fork (.leaf 0x4c8d31d)
      (.leaf 0x14b052993db)) (.fork (.leaf 0xb765323) (.leaf 0xd27))) (.fork (.fork (.leaf 0x2f53)
      (.leaf 0x1a7e5e1901a)) (.leaf 0x30cfb75edcd)))) (.fork (.fork (.fork (.fork (.leaf 0x4035009)
      (.leaf 0x18f663b1277)) (.fork (.leaf 0x2ddb40ad00d) (.leaf 0x13dc))) (.fork (.fork
      (.leaf 0x3276c9d3272c9c326e) (.leaf 0xc35160f)) (.leaf 0x2dc369cda6b))) (.fork (.fork (.fork
      (.leaf 0x584560f) (.leaf 0x10524120f71)) (.fork (.leaf 0x2f7552f548b) (.leaf 0x1017))) (.fork
      (.fork (.leaf 0x63b4a17) (.leaf 0x30ef64b1907)) (.leaf 0x69b18f05dd147c4020a1d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34ccd2d) (.leaf 0xd1e3450c5b)) (.fork (.leaf 0x531ced5)
      (.leaf 0x6a3d3db))) (.fork (.fork (.leaf 0x2f4cbd2af48bd1af44) (.leaf 0x63b1277))
      (.leaf 0x2dcd64158f1))) (.fork (.fork (.fork (.leaf 0x52a54a7) (.leaf 0x30dec35160f)) (.fork
      (.leaf 0x30f14d05319) (.leaf 0x2f4b))) (.fork (.fork (.leaf 0x325f) (.leaf 0x3478d14))
      (.leaf 0x3255c3570cd)))) (.fork (.fork (.fork (.fork (.leaf 0x4125045) (.leaf 0x161858393db))
      (.fork (.leaf 0x63b5279) (.leaf 0x1618))) (.fork (.fork (.leaf 0x1a8b) (.leaf 0x5e09778))
      (.leaf 0x2f6f6a9da75))) (.fork (.fork (.fork (.leaf 0x5e5d793) (.leaf 0x3274c9a979134c0bb4))
      (.fork (.leaf 0xc9bd4c3) (.leaf 0x1278))) (.fork (.fork (.leaf 0x69cca23)
      (.leaf 0xc9d5ab06a39a88414d02b)) (.leaf 0x1a7e64097864068a2d))))))

/-- A part of `db10_907`. -/
def db10_907_5 : Bank ℕ :=
  .fork db10_907_3 db10_907_4

/-- A part of `db10_907`. -/
def db10_907_6 : Bank ℕ :=
  .fork db10_907_2 db10_907_5

/-- The clauses of the refutation of the board 10_907. -/
def db10_907 : Bank ℕ :=
  db10_907_6

end RACatalog.S4N0.RA2997
