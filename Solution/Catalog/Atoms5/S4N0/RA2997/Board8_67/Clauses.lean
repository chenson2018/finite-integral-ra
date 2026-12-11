/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_67 of $2997_{3013}$

The board of the chart 67 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_67.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_67. -/
def board8_67 : Board :=
  ⟨36,
    (words [0x842108410842101, 0x44318443088220a1, 0x8282088221844318, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0x108320c6306d6b5a, 0x18def7bdef7bde42, 0xb5ad0318c6f7bc63,
        0x8f7908418c609ad6, 0xdef7bdef7bdef790, 0xad6b5ad0318c6318, 0x23def7906418c131,
        0x318def7bdef7bc84, 0x631ad6b5ad031bde, 0x1ef7bdef78c83182, 0x8c6f7bdef7bc8421,
        0x4c6322d6b5ad0f7, 0xf7bdef7bde318c63, 0xf7bdef7bc84211e, 0xc6098c841ad6b5ad,
        0xbdef7bc6318c6f78, 0x5ad0f7bde4211ef7, 0x318c131906422d6b, 0xef7bc6318def78c6,
        0xd6b5ad0f7908f7bd, 0x8c631826318c8422, 0x7bdef7bdef7bc631, 0xf23def7bc2423def,
        0xffffff304c6f1bde, 0xffffffffffffffff, 0xbdef23def7bc4fff, 0xfffffffff098c6f1,
        0xffffffffffffffff, 0x637bde47bdef7bc2, 0xfffffffffcc1ffcc, 0xbc4fffffffffffff,
        0xfcc637bde47bdef7, 0xffffffffffffc26f, 0xef7bc2ffffffffff, 0xffffcde37bc8f7bd,
        0xfffffffffffe6307, 0x7bdef7bc6fffffff, 0x9bffffcde37bc8f, 0xffffffffffffffe6,
        0xc8f7bdef7bc4ffff, 0xfe131bffffcde37b, 0xffffffffffffffff, 0xf791ef7bdef7bc2f,
        0x63183fffffffffc6, 0xc6fffffffffffffe, 0xfc6f791ef7bdef7b, 0xffe6304dffffffff,
        0xf7bc6fffffffffff, 0xffffc6f791ef7bde, 0xfffffe6098dfffff, 0xbdef7bc4ffffffff,
        0xfffffffc6f791ef7, 0xffffffffe1318dff, 0xef1bdef7bc2fffff, 0xffffffffffdef23d,
        0xffffffe63183ffff, 0x23def1bdef7bc6ff, 0xfffffffffffffdef, 0x6ffffffffe6304df,
        0xdef23def1bdef7bc, 0x8dffffffffffffff, 0x7bc4ffffffffe609, 0xfffdef23def1bdef,
        0x1318dfffffffffff, 0xdef7bc2ffffffffe, 0xffffffde47bc637b, 0x183fffffffffffff,
        0x37bdef7bc6fffff3, 0xfffffffffde47bc6, 0xff304dffffffffff, 0xbc637bdef7bc4fff,
        0xffffffffffffde47, 0xfffff098dfffffff, 0x8f78de31bdef7bc2, 0xfffffffffffffffc,
        0xbc4ffcc1ffffffff, 0xffc8f78de31bdef7, 0xffffffffffffffff, 0xef7bc2ffc26fffff,
        0xffffd1ef7bc631bd, 0xffffffffffffffff, 0x1bdef7bc4307ffff, 0xfffffffd1ef7bc63,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xf400000000000, 0x0, 0x0, 0x33800000000, 0x0, 0x0, 0x1c2800000, 0x0, 0x0,
        0x1e01000, 0x0, 0x400000000000000, 0x1e000, 0x0, 0x1800000000000, 0xe0, 0x0,
        0x3000002c00000000, 0x0, 0x0, 0xc000001c00000])⟩

/-- A part of `db8_67`. -/
def db8_67_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x5f311833528912))
      (.leaf 0x193b3d8cec3)) (.fork (.fork (.leaf 0x487c9ad)
      (.leaf 0x2fcfbf0593f4e28f672eecb39271c8b9)) (.leaf 0x2b8364ed91d))) (.fork (.fork (.fork
      (.leaf 0x1462518145e517145a) (.leaf
      (words [0xae26a099823088b8, 0x4c842c98b1c27449, 0xd38f4c3834de4324, 0xc59014d84dc0f6d3,
      0xceab372b94ae3aa2, 0x2fcfb98e]))) (.leaf 0x190d4db52f5)) (.fork (.fork (.leaf 0x5194bcf)
      (.leaf 0x19495188919)) (.leaf 0xb3d2b8ca8910cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x37b0dea) (.leaf 0x3133bf3ee63b962cdbadd6a2e437cf6d3a54e0d3244bda2eec131))
      (.leaf 0xaded0cb)) (.fork (.fork (.leaf 0x14dd2c24a67) (.leaf 0xb3fd0d44054f4c380c998))
      (.leaf 0x167854412403dc09d1))) (.fork (.fork (.fork (.leaf 0x2fcebf32fcabf22fc6)
      (.leaf 0x59bd3944e28bbc2c6ca3727449b5230c8bb)) (.leaf 0x17bf593d5bb)) (.fork (.fork
      (.leaf 0x1645376cd47) (.leaf 0x139b)) (.leaf 0xa8a2a1e4db4c642bf0994))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e78b9c) (.leaf 0xc4cee61b9648b9)) (.leaf 0x534d007)) (.fork
      (.fork (.leaf 0x2b7d26f499f) (.leaf 0xb9757d85f3d7c95e9d4f75164f59380cd4d29a8913))
      (.leaf 0xbda2f40bbc2ea08c3))) (.fork (.fork (.fork (.leaf 0x64b592b)
      (.leaf 0xb972e5ab962e54)) (.leaf 0x193553f545d)) (.fork (.fork (.leaf 0xe813464d0f)
      (.leaf 0x646165b5188f432cecb1c29cca2b26d48b9)) (.leaf 0xbefae5648dcdfe2cb89c6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43050bd) (.leaf
      (words [0x2b27489c723088b8, 0x4c91319cbba2c6ca, 0x4252063dcce95383, 0x4ae3aa2ca83566f5,
      0xbf12b9]))) (.leaf 0x1c1d491d1a5)) (.fork (.fork (.leaf 0x2b7d2c94b07)
      (.leaf 0x17aa5ea17a6)) (.leaf 0x193e5f592364338b31))) (.fork (.fork (.fork
      (.leaf 0xafd26548b9) (.leaf 0xb3f2b94a8b17db572d3844bdd2ed4b850254054bee2fb0998))
      (.leaf 0x2cf159bd64f)) (.fork (.leaf 0x2b973834ddb)
      (.leaf 0x164a538937a4848f4226849662570952252093e24d092a2480916)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x26d09b2) (.leaf 0x2fc04e54c8e2c989be)) (.leaf 0x2b8b3db4f43))
      (.fork (.fork (.leaf 0x17ab266c919) (.leaf
      (words [0x6a28d09bf244c8b8, 0x8bd42f48b3b2c94a, 0xadce03356cd4d2f8, 0x4516539b4364f773,
      0xa1864d57cf57014f, 0x12b80adeaa22a872, 0xb3cace8b38ab8aae, 0x2fc4])))
      (.leaf 0x2fcfa8bea1b))) (.fork (.fork (.fork (.leaf 0x5cb972c) (.leaf 0x192c355891e))
      (.leaf 0x15c55175449)) (.fork (.fork (.leaf 0x5d14be9)
      (.leaf 0xb976cff59390d13280b382744996)) (.leaf 0x1664596917b3500a70)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d14f3f) (.leaf 0xc4cefcfadd4f763a54c912ef0b1b29c08bb))
      (.leaf 0x12e345ed167)) (.fork (.fork (.leaf 0x5e8cafd) (.leaf 0x5f997dc2fa0918))
      (.leaf 0x57195bc4b8917a4048a71))) (.fork (.fork (.fork (.leaf 0x17d7) (.leaf
      (words [0x9d2c9ca2b2660996, 0x4bee2fb0bdb2ea4b, 0x5950153db4e95324, 0x54dc136d4bd518f4,
      0x2a2c572d39]))) (.leaf 0x2a15599563d)) (.fork (.leaf 0x191f3794d5b)
      (.leaf 0xbf2afc04e5cc8e2c989be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3288ca0)
      (.leaf 0x3133bf3ecea542500b3dd8e0d32449d12680131)) (.leaf 0x165f4305015)) (.fork (.fork
      (.leaf 0xc7b2c4ca2d) (.leaf
      (words [0xa2265891323808cc, 0xbd22c44b09299c9, 0x80cdd03230c872f5, 0xa48490cb3db0f6a3,
      0xb99ab69a8b17b]))) (.leaf 0x58f94d64db92063cd8995))) (.fork (.fork (.fork (.leaf 0xae2eb89)
      (.leaf 0x1948490924043690d8)) (.leaf 0x2b7553dd4dd)) (.fork (.fork (.leaf 0x12f7355cd2f)
      (.leaf 0xd3c)) (.leaf 0x43610ce3ff48e0)))) (.fork (.fork (.fork (.fork (.leaf 0x48e5237)
      (.leaf 0x3a5cd2d3464d0f)) (.leaf 0x31314905237)) (.fork (.fork (.leaf 0xf37319cba9)
      (.leaf 0x2e5c5188e03)) (.leaf 0x53a14de535100d2f38a66))) (.fork (.fork (.fork
      (.leaf 0xd4b244c8cd) (.leaf 0xbf39512490d0df3ddce0e)) (.leaf 0x2b8b5f6d7b3)) (.fork
      (.leaf 0x16453d0ceab) (.leaf 0x5ee93824868b11))))))

/-- A part of `db8_67`. -/
def db8_67_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26689982658994)
      (.leaf 0x54412d72f38a66)) (.leaf 0x2a0d3d54f37)) (.fork (.fork (.leaf 0x53c49b3) (.leaf
      (words [0xaf26a09a423148b9, 0xcbba2cc4a3528b49, 0xd28f48380cde0350, 0x84820fff3d98f593,
      0x4dc5151376486921, 0x117c0594151053dd, 0xae12b6ba8a17d85f, 0x2e5dae32b8a])))
      (.leaf 0x2a116a45a79))) (.fork (.fork (.fork (.leaf 0x15c056f95bc56e95b8)
      (.leaf 0x2fc1b976e4fa88aa1ca85d4fd53dd171402ce03)) (.leaf 0xae2d37d)) (.fork (.fork
      (.leaf 0x15c52fb4bd9) (.leaf 0xbefae615188be82ef49c6238c8b9)) (.leaf 0xc903218bbd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf
      (words [0x1b27449c723088b8, 0xd6624dc0f6d3244b, 0xe4ab8eadfaa2c59b, 0xfbefecfcb3dab94a,
      0x2fc]))) (.leaf 0xb3dd0d9)) (.fork (.fork (.leaf 0x570ca77) (.leaf 0x534d2143768d3d))
      (.leaf 0x2fb8be42ef0a2d))) (.fork (.fork (.fork (.leaf 0x15b9)
      (.leaf 0x190e64315cb40950152fb8bec)) (.leaf 0x192159455c5)) (.fork (.fork
      (.leaf 0x17b3376cd51) (.leaf 0x1665)) (.leaf 0xb3f2cf24e0c9ac))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2fccbed) (.leaf 0x10d843388e0)) (.leaf 0x1501432d00b)) (.fork (.fork
      (.leaf 0x2fbf271c9bd) (.leaf
      (words [0x729a891323808cc, 0x8c8c2f90be22f50b, 0xdb0f6a380cd5b323, 0xf5f254f753714593,
      0xb99ae5d5f8d7c]))) (.leaf 0x15b85140917))) (.fork (.fork (.fork (.leaf 0xa88ea21)
      (.leaf 0xb3c94dd51652ed4b5d01d3ff4e0f352cd3d346cbe42f88b9c28d09ac)) (.leaf 0x2a0953dd4d7))
      (.fork (.fork (.leaf 0x10bb37acd19) (.leaf 0x5975462)) (.leaf 0xbf32e64490ce0c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x463918c) (.leaf 0xa86aa104829208374899a))
      (.leaf 0x2b97491d215)) (.fork (.fork (.leaf 0x2e632cecb1d) (.leaf 0x1462402cd51))
      (.leaf 0x3788dd83738d192e78a36))) (.fork (.fork (.fork (.leaf 0xbe3244c8c3) (.leaf
      (words [0xe22eecb2426d4919, 0x4e0537b4d1b2f94b, 0x3d12e148f50d1430, 0xd5f1566f59a55c05,
      0xbf3d7e15f6d7c]))) (.leaf 0x19175ebd72d)) (.fork (.leaf 0x11653a54e8b)
      (.leaf 0x59389ad)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29cca71)
      (.leaf 0x3133bf12e674304f76)) (.leaf 0x2e673ddcf59)) (.fork (.fork (.leaf 0x1919268491f)
      (.leaf 0x2cf2b3a2ce2a8b139b4364f773ce0e033794b2f27249bd26b08bb)) (.leaf 0x2e5db3d6ce1)))
      (.fork (.fork (.fork (.leaf 0x17dc5f697d85f597d4) (.leaf 0x5ef97bc5ee97b8))
      (.leaf 0x17bf53bd459)) (.fork (.fork (.leaf 0x2a0131e4c65) (.leaf 0x17d95188deb))
      (.leaf 0xa85aa0c482cdce2bf8996)))) (.fork (.fork (.fork (.fork (.leaf 0x3ddcf71)
      (.leaf 0x3133bf3ee66adcd243437cf6d3a54e0d3244bbb)) (.leaf 0x163d4815179)) (.fork (.fork
      (.leaf 0x29f92c24aff) (.leaf 0x2e5d572ce033790912)) (.leaf 0x19265ef93864878b13))) (.fork
      (.fork (.fork (.leaf 0xadfc131)
      (.leaf 0x2e5c5f697d45f0151153d14f05159450490d0cb3adcbd529a0a66)) (.leaf 0x2b7d5995647))
      (.fork (.leaf 0x86f4e0f) (.leaf 0x3ae0d502fa0918))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x356cd55) (.leaf 0xc4cefcfb98ee5db36eb7549190df3dd8c912f6cbbb29c8131))
      (.leaf 0xa8250bb)) (.fork (.fork (.leaf 0xf672cbca3f) (.leaf 0x139637dcb2729b0a6a2998a35))
      (.leaf 0x59514ec4e1121c3d309ab))) (.fork (.fork (.fork (.leaf 0xb93ae4c)
      (.leaf 0x2c94b1b26d48b9)) (.leaf 0x2ce553f54e9)) (.fork (.fork (.leaf 0x14d33744d3d)
      (.leaf 0x17db)) (.leaf 0x151254212d92f40a68)))) (.fork (.fork (.fork (.fork (.leaf 0x4df5379)
      (.leaf
      (words [0xbc2ce4b1d29cc9c7, 0x4e973828e053244b, 0x71124343690d83db, 0x4bf0ae66b98966f5,
      0xc4cefc]))) (.leaf 0x163d4db52e1)) (.fork (.fork (.leaf 0x12053194bbb)
      (.leaf 0x2cfcb3caa235f6d5cb56ed45f5125171406ce053768bee2fa0a71))
      (.leaf 0x19266471912409cbf2))) (.fork (.fork (.fork (.leaf 0x3d0c9a5)
      (.leaf 0xbf112424338c872f60ba62c9ca6729048b9)) (.leaf 0x2fc15f657cf)) (.fork
      (.leaf 0x17d33d8ceb9) (.leaf 0x5ee17ae4074be2))))))

/-- A part of `db8_67`. -/
def db8_67_2 : Bank ℕ :=
  .fork db8_67_0 db8_67_1

/-- A part of `db8_67`. -/
def db8_67_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912)
      (.leaf 0x2fbe48dcdfe2cb89c6)) (.leaf 0x96e4f39)) (.fork (.fork (.leaf 0x515c919)
      (.leaf 0xbf3ee5d5f114f748dd0bb34b8c872ce4b1a28d49c926cc9662570952238c8b9))
      (.leaf 0x2e4d64d592b))) (.fork (.fork (.fork (.leaf 0x150254014fe53f14fa)
      (.leaf 0xbefd3964e5123643390c64310b25)) (.leaf 0x2a174e5d36f)) (.fork (.fork
      (.leaf 0x14f7321cbd3) (.leaf 0x2e5d3dc4b2729049bd26c88b9)) (.leaf 0xb3dab8ea8990dd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3834e09) (.leaf 0x124248e0bbc)) (.leaf 0xae3d0df)) (.fork
      (.fork (.leaf 0x14fd2c94a67) (.leaf 0xa6b)) (.leaf 0x92224608b9))) (.fork (.fork (.fork
      (.leaf 0x14d5) (.leaf 0x2fcf65219463834d543244b2728fc91f233c8b9)) (.leaf 0x17dd59d55c1))
      (.fork (.fork (.leaf 0x5d8cd4f) (.leaf 0xf76)) (.leaf 0xae42b864ddcc6e2c1899e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f54bd1) (.leaf 0x3133b984b3b2c749c7))
      (.leaf 0x537500d)) (.fork (.fork (.leaf 0x2ce526f49a9) (.leaf
      (words [0xfd268891323808cc, 0xcbd42f48b132c24a, 0x80cdf53740d5b321, 0x9544d4fc43390c03,
      0x5f49231935644967, 0xcab70a8b28c49d72, 0xb3cab8aae12b7ead, 0xbf12e5d])))
      (.leaf 0x40490083ff8ff43a088e1))) (.fork (.fork (.fork (.leaf 0xa80aa00)
      (.leaf 0x2fc92c949bd)) (.leaf 0x2a0353a54d3)) (.fork (.fork (.leaf 0xf5537b4d11)
      (.leaf 0x2e6359754624344b3b2c249d126d491f)) (.leaf 0xbefae5648f4dfe2cb89c6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43790dc43690d8) (.leaf
      (words [0xd327209a42688996, 0xce003244b392c749, 0x93d5094dc923d437, 0x8a882a1759bd65b5,
      0xc4cee58ae5ab7]))) (.leaf 0x2b6b486d211)) (.fork (.fork (.leaf 0x2ce52c94b11)
      (.leaf 0x2a235f6d7a6)) (.leaf 0x26a099e26508e123088b8))) (.fork (.fork (.fork
      (.leaf 0xb2526f48b9) (.leaf 0x17a3)) (.leaf 0x2e4d599565b)) (.fork (.leaf 0x2cff3834de5)
      (.leaf 0x519092b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28dca35)
      (.leaf 0xb36eb73)) (.leaf 0x2ceb3d8cf4f)) (.fork (.fork (.leaf 0x17cd26f4913)
      (.leaf 0xbf110ce380cc872f60b2729c8a6728dc8cc)) (.leaf 0x2e5dae16b73))) (.fork (.fork (.fork
      (.leaf 0x5eed7b9) (.leaf 0x54595145449510)) (.leaf 0x16795445449)) (.fork (.fork
      (.leaf 0x190d3194bed) (.leaf 0xb976a2264317d948710d13d08bee2cec9d3268099623848ba))
      (.leaf 0xa85aa0c4814dce2bf8996)))) (.fork (.fork (.fork (.fork (.leaf 0x3d64f53)
      (.leaf 0x2cfcb3dab94ae392084818e0d3284c6f2eecb3928b4131)) (.leaf 0x14d3482d171)) (.fork
      (.fork (.leaf 0x6454b09) (.leaf 0x2fc1ae2ab84540d4d3432ce033790d3d3238b26271c9a823088b8))
      (.leaf 0x190e5e9936e4818aff))) (.fork (.fork (.fork (.leaf 0xa7dc12f)
      (.leaf 0x599165a3500a70)) (.leaf 0x2b79596d645)) (.fork (.leaf 0x7ac4dd1)
      (.leaf 0x2e64ae52a2c9d725f492321bc8151eec7071ab45f91514))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3518d443508d40) (.leaf 0x2f78bd4)) (.leaf 0x5e8d01d)) (.fork (.fork
      (.leaf 0xded2c74a37) (.leaf 0xb9757d85f3d7c45f014f75151450380c913))
      (.leaf 0x59214e04de12103d0099f))) (.fork (.fork (.fork (.leaf 0xb386cdd)
      (.leaf 0xc4cd390490ca7328dc8b9)) (.leaf 0x2b7f53fd4e1)) (.fork (.fork (.leaf 0x145d3554d37)
      (.leaf 0xd5b)) (.leaf 0x124648f1165)))) (.fork (.fork (.fork (.fork (.leaf 0x4b892e0) (.leaf
      (words [0xc726cc91c233c8b8, 0x4df72ee8b3928d49, 0x3690ca4320f6d381, 0xab9517d85f1566f4,
      0xc4cefc4bf0ae5]))) (.leaf 0x14dd4de52d7)) (.fork (.fork (.leaf 0x42fcc87)
      (.leaf 0xf763dd0b3928fca2b)) (.leaf 0x17b85eb97a44074be2))) (.fork (.fork (.fork
      (.leaf 0x3adc917) (.leaf 0x17d8436cbe4244c8e1)) (.leaf 0x2cf35f6d7bf)) (.fork
      (.leaf 0x17b33d0ceb7) (.leaf 0x5f892424368b39))))))

/-- A part of `db8_67`. -/
def db8_67_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x269499f) (.leaf 0x2a284db4c642bf0994))
      (.leaf 0x2a2d3ddcf39)) (.fork (.fork (.leaf 0x59149a1) (.leaf 0x17d5))
      (.leaf 0x2b87a8769f9))) (.fork (.fork (.fork (.leaf 0x1660597965c5969658)
      (.leaf 0xba929c8a6828b48c5)) (.leaf 0xb95538d)) (.fork (.fork (.leaf 0x164931c4bdb)
      (.leaf 0x431cdf726fc8e1)) (.leaf 0x4e5938c459cd2e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b0cec1) (.leaf 0x1663)) (.leaf 0x2e67437d0c1)) (.fork (.fork (.leaf 0x164f2c4ca71)
      (.leaf 0x17c1)) (.leaf 0xec23ae0a3f))) (.fork (.fork (.fork (.leaf 0x1659)
      (.leaf 0x2fc4bf08c912c9c9c723808b9)) (.leaf 0x193b59ad5cb)) (.fork (.leaf 0x6304d5b)
      (.leaf 0xb99ae5c4e34c88))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c85)
      (.leaf 0x10da43408e2)) (.leaf 0x592d015)) (.fork (.fork (.leaf 0xba92904a2d) (.leaf
      (words [0xdd5360ec03558c87, 0x18ca63017a857214, 0x4418fc63c98e8635, 0x87ac194264659136,
      0x72096e2450860201, 0xa88aa11a83a]))) (.leaf 0x15cc519092b))) (.fork (.fork (.fork
      (.leaf 0xadd6b73) (.leaf 0x3133bf12fc2b97565b4e5939443410ce43190c43d64d2d2c6ca7228dc8cc))
      (.leaf 0x2a29545d4d3)) (.fork (.fork (.leaf 0x48ece03) (.leaf 0x2fc8be8))
      (.leaf 0xe0e3810d2d)))) (.fork (.fork (.fork (.fork (.leaf 0x484520f)
      (.leaf 0x3133bf3ee66a8b10df3db4e953244c822ee8b1a)) (.leaf 0xb97523b)) (.fork (.fork
      (.leaf 0xd572fbcb9f) (.leaf 0x15ca5188ec1)) (.leaf 0x48792144828ff3))) (.fork (.fork (.fork
      (.leaf 0xc7926a48c3) (.leaf 0x19186438bee)) (.leaf 0x2a235f6d7ab)) (.fork
      (.leaf 0x12d93a84e97) (.leaf 0x54492423dc89d1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c70b1a) (.leaf 0xb964b1d271c9b5)) (.leaf 0x118f409cff5)) (.fork (.fork
      (.leaf 0x1947274c923) (.leaf 0x13964e30d2e)) (.leaf 0x3131bf26fbf))) (.fork (.fork (.fork
      (.leaf 0x191c64699186459914) (.leaf 0xa842a0ea832a08)) (.leaf 0x17e3544d455)) (.fork (.fork
      (.leaf 0x2b893264c71) (.leaf 0x190f59714624344b1d23108b9)) (.leaf 0xadf2b724854dd62c1899e))))
      (.fork (.fork (.fork (.fork (.leaf 0x4055011)
      (.leaf 0xc4cefcfa8baa0d490d2123dd8e0d3244bbb2ce8b1b28fc9a8)) (.leaf 0x1917483d18d)) (.fork
      (.fork (.leaf 0x2a292ce4afd) (.leaf 0xb974e03)) (.leaf 0x19365f393964318b25))) (.fork (.fork
      (.fork (.leaf 0x2e57) (.leaf 0x3b08eb8)) (.leaf 0x2cdb597564f)) (.fork (.leaf 0x2a2f3834dd1)
      (.leaf 0x138a42e8f5237a8c822c689b2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x376cdd7)
      (.leaf 0xa8750df)) (.leaf 0xa88d0d5)) (.fork (.fork (.leaf 0x5144a67) (.leaf
      (words [0xd42f48a6a24548e1, 0xe03356cc872f90b, 0x3d14d35164f6a3b0, 0xd63f18f263a17cf5,
      0x2e5]))) (.leaf 0x166453f13943d709bd))) (.fork (.fork (.fork (.leaf 0xb99ee63)
      (.leaf 0x138d4e28b1b28dc9b5)) (.leaf 0x2fc954454fd)) (.fork (.fork (.leaf 0x15bd3534d43)
      (.leaf 0x2fcd)) (.leaf 0x17e65f712eb2fa0918)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538d)
      (.leaf 0xc4cefcfbefcf763244b3928fca2b)) (.leaf 0x164f4e052e3)) (.fork (.fork
      (.leaf 0x1243328cbbd) (.leaf 0x2e5c5f6d7c551892434344c912f94b31))
      (.leaf 0xb392b7ca8510c53230b24))) (.fork (.fork (.fork (.leaf 0x10c526f48e1)
      (.leaf 0xbf22e604918e082ce09d0)) (.leaf 0x1be1644d8ad)) (.fork (.leaf 0x19133cecec3)
      (.leaf 0x2b7ea8590cb3238b26))))))

/-- A part of `db8_67`. -/
def db8_67_5 : Bank ℕ :=
  .fork db8_67_3 db8_67_4

/-- A part of `db8_67`. -/
def db8_67_6 : Bank ℕ :=
  .fork db8_67_2 db8_67_5

/-- A part of `db8_67`. -/
def db8_67_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23388cc) (.leaf 0xa821209))
      (.leaf 0x194f3ddcec3)) (.fork (.fork (.leaf 0x4e1c9ad) (.leaf 0x2cfcb3c93864e109ac))
      (.leaf 0x2ceb64ed927))) (.fork (.fork (.fork (.leaf 0x14ee53b14ea53a14e6)
      (.leaf 0x3133bf3cf76)) (.leaf 0x192d4e352f7)) (.fork (.fork (.leaf 0x14e131c4bd1)
      (.leaf 0x2e5d3dc4ca32f6ca2d26c88b9)) (.leaf 0xb3f2b94a8b10d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x380ce01) (.leaf 0x29d8a6c)) (.leaf 0xae150d5)) (.fork (.fork (.leaf 0x14e92c44a67)
      (.leaf 0xb9757d85f117c053dd4545140e03)) (.leaf 0x167a54492423dc89d3))) (.fork (.fork (.fork
      (.leaf 0x1453) (.leaf 0x9c7230c8b9)) (.leaf 0x17c559755bd)) (.fork (.fork
      (.leaf 0x166537d4d41) (.leaf 0x1390)) (.leaf 0xa8b2a224dbc998))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ef0bba) (.leaf 0x2fc8bef93973230b1b26f09b5)) (.leaf 0x534d00d))
      (.fork (.fork (.leaf 0x2b91274499f) (.leaf
      (words [0xd42f48b11244c8cc, 0xe0337d4d5b321cb, 0x3f14dc4de90ce430, 0x4923193559e55135,
      0xb7ea7de8c49d725f, 0xbf12cf2ae2a]))) (.leaf 0xbde2f508c5))) (.fork (.fork (.fork
      (.leaf 0x193a64e193664d1932) (.leaf
      (words [0x4124708e023348bb, 0x4e033530d3d2ceca, 0x3dd45049090ce3d6, 0xd5f617d45f117c05,
      0x2e5]))) (.leaf 0x29f753854d3)) (.fork (.fork (.leaf 0xe9f34dcd0f) (.leaf 0x2bf4a2b265c8b9))
      (.leaf 0xbefae5648e4dfe2cb89c6)))) (.fork (.fork (.fork (.fork (.leaf 0x43510d243410ce)
      (.leaf 0xc4cefcfa8b0f763a54e0d3244b1b)) (.leaf 0x2a2548f520b)) (.fork (.fork
      (.leaf 0x2b912ce4b07) (.leaf 0x19266491920)) (.leaf 0x194a5f892424368b39))) (.fork (.fork
      (.fork (.leaf 0xb1126a48b9) (.leaf 0x2fcf59a564f54454fd512d00d3244bce2c90a66))
      (.leaf 0x2cef59bd651)) (.fork (.leaf 0x2cf3380cde5) (.leaf 0x5140917)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27489d0) (.leaf 0x43790d4)) (.leaf 0x2b973ddcf45))
      (.fork (.fork (.leaf 0x17b926a4913) (.leaf
      (words [0xd42f48a6a244c8cd, 0x4c8e321cbe42f88b, 0xddceb7380cd5b353, 0x53d145943390cb3,
      0xb84a88aa1c5f3d5c, 0x2fc4b99acf2ae2a]))) (.leaf 0x2ce5adf6b69))) (.fork (.fork (.fork
      (.leaf 0x5ec57af) (.leaf 0x53b94ec53a94e8)) (.leaf 0x1645537d44b)) (.fork (.fork
      (.leaf 0x17c93224be9) (.leaf 0xb976b78647191a64509b5268491f)) (.leaf 0x193464a918d355091c))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d3cf49) (.leaf 0x3133bf3eb753dd8e953244bbc))
      (.leaf 0x136d4815165)) (.fork (.fork (.leaf 0x5f04b1b) (.leaf 0x2e5d64c4e03))
      (.leaf 0x15c256e0a75))) (.fork (.fork (.fork (.leaf 0x1929)
      (.leaf 0x2fc4b9859485f5138a2c6ca3726d48e023148b9)) (.leaf 0x2b6b5945645)) (.fork
      (.leaf 0x1943380cd5b) (.leaf 0xbf2afc04e6cc8e2c989be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34bcd2d) (.leaf 0x59bd015325cb2f)) (.leaf 0x167f437d017)) (.fork (.fork
      (.leaf 0xca32ceca2d) (.leaf 0xae52a2c9d725f4923194d64b58a35f91514380cc87))
      (.leaf 0x163a5348999))) (.fork (.fork (.fork (.leaf 0x2ce0b37acdcb36acd8)
      (.leaf 0x13904904d36)) (.leaf 0x2b7553d54e1)) (.fork (.fork (.leaf 0x13813784d2d)
      (.leaf 0xa73)) (.leaf 0x43690d03ffc8e2)))) (.fork (.fork (.fork (.fork (.leaf 0x490d241)
      (.leaf 0xc4cefcfb9990df3db4c912ee8b1b)) (.leaf 0x145d4bd52d7)) (.fork (.fork
      (.leaf 0x402cbd3) (.leaf 0xbf12fc2b972e594328ded2cbca37)) (.leaf 0x594964858f90172f68a72)))
      (.fork (.fork (.fork (.leaf 0xdeb26cc8cd) (.leaf 0x3748999)) (.leaf 0x2cdd5f157bb)) (.fork
      (.leaf 0x5e04eb7) (.leaf 0x5f393964318b25))))))

/-- A part of `db8_67`. -/
def db8_67_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x266c999) (.leaf 0x5f812eb2f88912))
      (.leaf 0x2a1b3d8cf3b)) (.fork (.fork (.leaf 0x570c923) (.leaf 0x4e3538a2c6c8b9))
      (.leaf 0x2b75a8369f9))) (.fork (.fork (.fork (.leaf 0x58fd63d)
      (.leaf 0x2a10a8314d2402cdd02c74a69)) (.leaf 0x2ce14e45387)) (.fork (.fork
      (.leaf 0x163d3194bd9) (.leaf 0xb986e5db3a937a3d38f432c749b526888b9))
      (.leaf 0x4e5138a4594d2c)))) (.fork (.fork (.fork (.fork (.leaf 0x3ae4eb3)
      (.leaf 0xb376b75596d015)) (.leaf 0x2e5943450bd)) (.fork (.fork (.leaf 0x16452c24a71)
      (.leaf 0x2e5d5f657c653dd45951593903b00e03244c8e3)) (.leaf 0xd5a3540a35))) (.fork (.fork
      (.fork (.leaf 0x163b) (.leaf 0x2fceb999243)) (.leaf 0x192b596d5c5)) (.fork (.fork
      (.leaf 0x17db380cd4f) (.leaf 0x193a)) (.leaf 0xb992e5a4e2cc86))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31e8c78) (.leaf 0x534d00a)) (.leaf 0x1517437d00d)) (.fork (.fork
      (.leaf 0x3133274c9c9) (.leaf 0x649991c6448bf2)) (.leaf 0x57294623b0891d))) (.fork (.fork
      (.fork (.leaf 0xa8bea2b) (.leaf
      (words [0x3727449bd24708b8, 0xcd2d2ef4a7028f8a, 0xe3524243410ce380, 0x85f117c053dd4f44,
      0x133b976cf2ae297d, 0x3]))) (.leaf 0x2a1753fd4d7)) (.fork (.fork (.leaf 0x482cdd1)
      (.leaf 0x17e02f88912)) (.leaf 0xbf2ae62491ce0a2ce89d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x481d205) (.leaf 0x121e485120a)) (.leaf 0x2cf94905219)) (.fork (.fork
      (.leaf 0x31312ce4b2f) (.leaf 0x54495082f40a68)) (.leaf 0x3d30f423ce0e81))) (.fork (.fork
      (.fork (.leaf 0xc6526548c3) (.leaf
      (words [0x7328ac99624648b9, 0x50c13814be52c90a, 0x9a550a4b8d23d434, 0x25f6d7cd5e9966f5,
      0xa1ca2ea75297aa48, 0x2e59a8b2]))) (.leaf 0x2a0d5f157a7)) (.fork (.leaf 0x11793aa4e8b)
      (.leaf 0x53f93963d789bd)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bfcafd)
      (.leaf 0xc4cee61b9649c9)) (.leaf 0x31313dc4f67)) (.fork (.fork (.leaf 0x192b26cc91d)
      (.leaf 0xbf053963db0f6a2c9ca6c29a8a66)) (.leaf 0x2fc1b966e4f))) (.fork (.fork (.fork
      (.leaf 0x1912644190e643190a) (.leaf 0x6499924648191e)) (.leaf 0x17c753dd459)) (.fork (.fork
      (.leaf 0x2a2b328cc67) (.leaf 0x646565d5188b1a)) (.leaf 0xadf2b724844dd62c1899e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x403100a4021006)
      (.leaf 0x3133bf3ee66a83564f490d0df3db4f533834c912eecb1b)) (.leaf 0x167148e517b)) (.fork
      (.fork (.leaf 0x2a0d2c74aff) (.leaf 0x14f1)) (.leaf 0x192a5f0938a42e8b1d))) (.fork (.fork
      (.fork (.leaf 0x2cd9) (.leaf 0x19402fb891e)) (.leaf 0x2b8d59bd645)) (.fork
      (.leaf 0x2a233814dd1) (.leaf 0x4de12103d00dd831c0b08268012f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3744dcf)
      (.leaf 0x3133b98ee58b36eb94ae3ab754054f6d3a54e0d3244b3b29c09942308131)) (.leaf 0xa8650cb))
      (.fork (.fork (.leaf 0x402ca6b) (.leaf
      (words [0xab268099e23848ba, 0xc872f50a6726f49, 0x338f483cf8e03378, 0xc4de921b48550db4,
      0xb7e64a938b4e0137, 0x12e58b3bece5b36a, 0xbf]))) (.leaf 0x165a53c938a3d489b3))) (.fork (.fork
      (.fork (.leaf 0xb976e5b) (.leaf 0x3131325c9c7)) (.leaf 0x2e5d54354f9)) (.fork (.fork
      (.leaf 0x14dd376cd3d) (.leaf 0x1512)) (.leaf 0x167a59c12e32f68a72)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e1d383) (.leaf 0x17cc3528912)) (.leaf 0x16454df52e3)) (.fork (.fork
      (.leaf 0x121b31ecbbd) (.leaf 0xae52b8e593d44b4db92e13ff4e0534dcd1b2e70a34))
      (.leaf 0xb372b74a8310bd3210b1c))) (.fork (.fork (.fork (.leaf 0x3d3c9ad)
      (.leaf 0xca1325ca2b)) (.leaf 0x31335f8d7d9)) (.fork (.leaf 0x17e53ddceb7)
      (.leaf 0x2cdaadc90bd3208b1a))))))

/-- A part of `db8_67`. -/
def db8_67_9 : Bank ℕ :=
  .fork db8_67_7 db8_67_8

/-- A part of `db8_67`. -/
def db8_67_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c)
      (.leaf 0x2e624904e0a2ce89d2)) (.leaf 0x9d4cf6d)) (.fork (.fork (.leaf 0x534c99b)
      (.leaf 0x2e5dae42b86ada57d85f117c054414f753754544ddcf663d64c792cc48b9))
      (.leaf 0x2fbf64fd935))) (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x17ce4e590c6)) (.leaf 0x2b794e4537d)) (.fork (.fork (.leaf 0x1513328cbd1)
      (.leaf 0x28b48cd230c8b9)) (.leaf 0xc903218bbb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x383ce0d) (.leaf 0x15bc4b890123a54bdb2eeca71)) (.leaf 0xb38d0c7)) (.fork (.fork
      (.leaf 0x15132ceca69) (.leaf 0x2e585f254f73b04e03)) (.leaf 0x2fb0be22ee8a2b))) (.fork (.fork
      (.fork (.leaf 0x14f3) (.leaf 0x4bd518f4594ffd)) (.leaf 0x191759155cb)) (.fork (.fork
      (.leaf 0x17a93744d51) (.leaf 0x17d9)) (.leaf 0x2b8eae1137b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2fa0be62f90be2) (.leaf 0x2b75a834b1d)) (.leaf 0x53b500d)) (.fork (.fork
      (.leaf 0x2e4f26fc9b5) (.leaf 0x17c953dd4593d60be9)) (.leaf 0x101640308e3))) (.fork (.fork
      (.fork (.leaf 0xa86ea15) (.leaf 0xb3c936c3ffce0f375cdd034b49ac)) (.leaf 0x2a0d53dd4d3))
      (.fork (.fork (.leaf 0xfff34bcd1b) (.leaf 0x597564f5188b1a)) (.leaf 0xbf32e644904e0c))))
      (.fork (.fork (.fork (.fork (.leaf 0x4599164)
      (.leaf 0xbf3ee58ae0ab7e542523d3ce8e953838c912c74afd271c9a32660996)) (.leaf 0x2b8d48f5215))
      (.fork (.fork (.leaf 0x2e4d2c94b1b) (.leaf 0x191c64699145ed57a753a94e0518937845c500d2fb8a6d))
      (.leaf 0x26a099e26508e323088b8))) (.fork (.fork (.fork (.leaf 0xb3927448b9)
      (.leaf 0x2cfcae52b8ea8b17db5f3566f59a52ed4b8523d43450c13db4e05346cb24))
      (.leaf 0x2fc959e5665)) (.fork (.leaf 0x2fc73834df5) (.leaf 0x163c4db12043cd0995)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67) (.leaf 0xb3aab82a868c91))
      (.leaf 0x2cff3dd4f4d)) (.fork (.fork (.leaf 0x17e12744913) (.leaf 0xbf12fc22cbcb2527248b9))
      (.leaf 0x2fbfae1eb7d))) (.fork (.fork (.fork (.leaf 0x5f257c5) (.leaf 0x5959654594164e))
      (.leaf 0x17af5375459)) (.fork (.fork (.leaf 0x19413264bef) (.leaf 0x17d951889b5))
      (.leaf 0x2a18a8392073740998)))) (.fork (.fork (.fork (.fork (.leaf 0x3db0f6a3da0f66)
      (.leaf 0xc4cefcf490d0df3db4e0d3244bbb2ce8131)) (.leaf 0x14eb486d171)) (.fork (.fork
      (.leaf 0x64ccb27) (.leaf
      (words [0x5b321cb1c26f88e1, 0x10db4300f77380cd, 0x87192d53e14f6518, 0x8b3cab8aae12a22a,
      0xbf12e5]))) (.leaf 0x19185ec13784840b09))) (.fork (.fork (.fork (.leaf 0x2a27)
      (.leaf 0x2e5c4e6d247490923a2c909bc)) (.leaf 0x2b7b59a5645)) (.fork (.leaf 0x812ce05)
      (.leaf 0x2900a3628b08ba))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3540d4e3530d4a)
      (.leaf 0xa8baa244dc099a)) (.leaf 0x17e3436d01d)) (.fork (.fork (.leaf 0xf352bf4a3f)
      (.leaf 0xb96192a436d0c042f8c842c70a3523848cf)) (.leaf 0x164453709a3))) (.fork (.fork (.fork
      (.leaf 0xb3d6cf3) (.leaf 0x313159b965b4e4124248d8d2d2c6ca3726d48b9)) (.leaf 0x2b95544d4dd))
      (.fork (.fork (.leaf 0x5234d3d) (.leaf 0x123b)) (.leaf 0x151054192d72f38a66)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4dbd36d) (.leaf
      (words [0xba2ce4b1d274c9c7, 0x4e0d37dcde43244b, 0xf8d66f4dc10da3db, 0x2b986b94ae3aa2c5,
      0x3133bf3efc]))) (.leaf 0x14f54e352d9)) (.fork (.fork (.leaf 0x116f2f3cbbb)
      (.leaf 0x3550d4a34b0d18)) (.leaf 0x1922646190e4094bee))) (.fork (.fork (.fork
      (.leaf 0x3ce4999) (.leaf 0xb36ab72321c9b323848b9)) (.leaf 0x2e595f657c5)) (.fork
      (.leaf 0x17bd3d34eb9) (.leaf 0x14e8537900d2f38a66))))))

/-- A part of `db8_67`. -/
def db8_67_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0x2e604e2cc822c689b2)) (.leaf 0x2b7b3d8cf43)) (.fork (.fork (.leaf 0x593c9af)
      (.leaf 0x2fc1a88aa1ca86167159956404e6ce033744d45)) (.leaf 0x2e5da896a11))) (.fork (.fork
      (.fork (.leaf 0x59cd66f) (.leaf 0x10bb37ac9b3)) (.leaf 0xb995391)) (.fork (.fork
      (.leaf 0x16693244bdf) (.leaf 0x597564f51890272fccb1a)) (.leaf 0x14fc53c917134d8a66)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ce4f37) (.leaf
      (words [0xa826909a22658994, 0xbd92eeca73271c9, 0x9bd4de4dd8f3e3cd, 0x6ae52b8ea8829f95,
      0xc4ceb9]))) (.leaf 0x2fcf437d0cb)) (.fork (.fork (.leaf 0x165d2c74a73)
      (.leaf 0x64b17c44e310bc)) (.leaf 0x51894584030a67))) (.fork (.fork (.fork (.leaf 0x5ebc12f)
      (.leaf 0xa88d7db5e997a2)) (.leaf 0x29f7591d63d)) (.fork (.leaf 0x19113744d5b)
      (.leaf 0xbf2afc04e54c8e2c989be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3244c8f)
      (.leaf 0x2ceaadf6a2459bd66943450153db4c91)) (.leaf 0x5955015)) (.fork (.fork
      (.leaf 0xc672bfca2d) (.leaf
      (words [0x33744d5b2f7c998, 0x10d93ddcf443b0ce, 0xee57a74e6d370485, 0x8a85993564719125,
      0xae5ab94a88aa1]))) (.leaf 0x15f45230953))) (.fork (.fork (.fork (.leaf 0xae06b7d)
      (.leaf 0xbf1138d4350e03)) (.leaf 0x2b6b53ad4e1)) (.fork (.fork (.leaf 0x12d734dcd2d)
      (.leaf 0xa6d)) (.leaf 0xf723da0e952ea0a40)))) (.fork (.fork (.fork (.fork (.leaf 0x486d219)
      (.leaf 0xbf050da43290c826f48e1)) (.leaf 0xbf1d243)) (.fork (.fork (.leaf 0xe8b2eecba7)
      (.leaf 0x2fc5544900b)) (.leaf 0x4e1937c4dc8ffd))) (.fork (.fork (.fork (.leaf 0xca127448c3)
      (.leaf 0x91c24488e0)) (.leaf 0x2b755f157b1)) (.fork (.leaf 0x14493aa4e9f)
      (.leaf 0x15bc4b8917a4048a71)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc0b2e)
      (.leaf 0xc4cefcfb966cdbadd4f763a54e0d34b8c912ef0131)) (.leaf 0x12f7409cfff)) (.fork (.fork
      (.leaf 0x2a292744995) (.leaf 0xb3aab725ee938243010be3798c822c4c9b326b89ab))
      (.leaf 0xa7629b08b9))) (.fork (.fork (.fork (.leaf 0x646d919) (.leaf 0xb382cdeb372cda))
      (.leaf 0x191b537545d)) (.fork (.fork (.leaf 0x2cf13264c7b) (.leaf 0x2e5d3ce4b1d26588b9))
      (.leaf 0x2ce8b37921b37909ac)))) (.fork (.fork (.fork (.fork (.leaf 0x407101a)
      (.leaf 0x124048d8bba)) (.leaf 0x1ab5491d19b)) (.fork (.fork (.leaf 0x2b712c74b07)
      (.leaf 0x15ca518891f)) (.leaf 0x193a5f4939a4328b27))) (.fork (.fork (.fork
      (.leaf 0xa2b230c8b9) (.leaf 0x2b94648190c5f6d5cb4e092f74bb50254054bee2fb09a2))
      (.leaf 0x2cdb596d651)) (.fork (.leaf 0x2b8b380cddb) (.leaf 0x12364338f6637f8c962cb89c6)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x378cde1) (.leaf
      (words [0xd3244a7629c0131, 0x2a0d4368f6d3a54e, 0xe52b8eadd6a2ea8b, 0x3bf22e63b962cdba,
      0x313]))) (.leaf 0xadc50c1)) (.fork (.fork (.leaf 0x5184a6d)
      (.leaf 0x2fcfae5aa18a8590db3ddcf4f3d089bd2660996)) (.leaf 0x166e54192363d989c7))) (.fork
      (.fork (.fork (.leaf 0xbf16fbf) (.leaf 0x2fc03244c8e2c989be)) (.leaf 0x17b559155bb)) (.fork
      (.fork (.leaf 0x57fcd43) (.leaf 0x2fc8)) (.leaf 0x194a65012f52fb891e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e6d397) (.leaf 0x3133bf3cf763244b39)) (.leaf 0x17b14de52ed)) (.fork (.fork
      (.leaf 0x4e6cc91) (.leaf 0x2e5c5f61462)) (.leaf 0xb39ab7ea8590c73238b26))) (.fork (.fork
      (.fork (.leaf 0x10db274c8e3) (.leaf 0x138d4e28b1b26d48b9)) (.leaf 0x2a1564d590d)) (.fork
      (.leaf 0x19273d34ec1) (.leaf 0x53f116f34d8a66))))))

/-- A part of `db8_67`. -/
def db8_67_12 : Bank ℕ :=
  .fork db8_67_10 db8_67_11

/-- A part of `db8_67`. -/
def db8_67_13 : Bank ℕ :=
  .fork db8_67_9 db8_67_12

/-- A part of `db8_67`. -/
def db8_67_14 : Bank ℕ :=
  .fork db8_67_6 db8_67_13

/-- A part of `db8_67`. -/
def db8_67_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x64b118d355891e))
      (.leaf 0x19473dccec1)) (.fork (.fork (.leaf 0x4dec9a5) (.leaf 0x48dcf67325cbbd))
      (.leaf 0x2cdb64ad921))) (.fork (.fork (.fork (.leaf 0x14e453894e053794dc)
      (.leaf 0xbf12e5cb962e54)) (.leaf 0x19194de52f7)) (.fork (.fork (.leaf 0x14d3319cbcf)
      (.leaf 0x17d93264bee2ef0b31)) (.leaf 0xb3d2b8ca8910d1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x380cdff) (.leaf 0x3133bf3ee60ae4aa2a49190df3820bbb27409c7)) (.leaf 0xae150cf))
      (.fork (.fork (.leaf 0x14dd2c1ca69) (.leaf 0xae0ab78485121237709a4))
      (.leaf 0x167e54592463dd89d1))) (.fork (.fork (.fork (.leaf 0xbf3efcd)
      (.leaf 0x2e664e28b1b28dc9b5230c8bb)) (.leaf 0x17bf593d5bd)) (.fork (.fork
      (.leaf 0x164f378cd47) (.leaf 0x1669)) (.leaf 0xa8b2a224db4998))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ea0ba6) (.leaf 0x14fe4e58f5e)) (.leaf 0x536500b)) (.fork (.fork
      (.leaf 0x2b87271c99f) (.leaf
      (words [0x363238be229a89b3, 0x8e033760dd034e0d, 0x8210d9402cf6c3da, 0xc5eb94f453713844,
      0xe5dadfab72a85aa0, 0x2]))) (.leaf 0xbd82f38bba2e988c5))) (.fork (.fork (.fork
      (.leaf 0x64bd92d) (.leaf 0xbf12fc2bf02fbe)) (.leaf 0x1949544545d)) (.fork (.fork
      (.leaf 0xe9534b4d0f) (.leaf 0x646165c51888b9)) (.leaf 0xbf0ae5a48dce02)))) (.fork (.fork
      (.fork (.fork (.leaf 0x432d0c5) (.leaf 0x2e66b9917c549090da2ce4b1b)) (.leaf 0xa83d20b))
      (.fork (.fork (.leaf 0x2b872cbcb07) (.leaf 0x17c85f197c4)) (.leaf 0x19445f7123c4350b31)))
      (.fork (.fork (.fork (.leaf 0xb07267c8b9) (.leaf 0x59155cb517544b409500d2fb8bec2f38a66))
      (.leaf 0x2cf359d564f)) (.fork (.leaf 0x2cdb37acde1)
      (.leaf 0xbf32e64b3f2b94a8b28c49d725f4923232486f20547bb167c54510d9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27209c6) (.leaf 0x2fc04e6cc8e2c989be)) (.leaf 0x2b953ddcf43))
      (.fork (.fork (.leaf 0x17b12684915) (.leaf 0x5ee97b05e98be4)) (.leaf 0x2cdbadceb69))) (.fork
      (.fork (.fork (.leaf 0x5ea57a7) (.leaf 0x5189460517945c)) (.leaf 0x16455385449)) (.fork
      (.fork (.leaf 0x17b131c4be5) (.leaf 0xb9817d95939462)) (.leaf 0x17cc5f091833528912)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d14f43) (.leaf 0x2b96437cb392c1ca2b)) (.leaf 0x12ed4615167))
      (.fork (.fork (.leaf 0x5eb4b07) (.leaf 0x64c17c84e410c0)) (.leaf 0x57115ba4b811784040a73)))
      (.fork (.fork (.fork (.leaf 0x6464131) (.leaf 0x2b94ae3aa234db12e34054fff3814d47))
      (.leaf 0x2a2159c563f)) (.fork (.leaf 0x1927379cd5b) (.leaf 0xbf3afc44e5cc92))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3468d18)
      (.leaf 0x3133bf3ee62b36eb753dd8e953834c912ef0131)) (.leaf 0x1677437d015)) (.fork (.fork
      (.leaf 0xc992cc4a2d) (.leaf
      (words [0x629a891323808cc, 0xbe42f88bd42f48b, 0xdb0f6a380cc8e323, 0x95e994f453712083,
      0xe5db3f2a0c5f3d7b, 0xb99a]))) (.leaf 0x58f14d44db12043cd0997))) (.fork (.fork (.fork
      (.leaf 0x2b96ae52b92ae42b8e) (.leaf 0x3133b95165b4e6d2424354f59380cd2d2c9cb1b28dc9b5))
      (.leaf 0x2b7953dd4dd)) (.fork (.fork (.leaf 0x1377375cd2d) (.leaf 0xe0e))
      (.leaf 0x10de4350ffd)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5239) (.leaf
      (words [0x262c6ca2b26608bb, 0x4ca13264c912cecb, 0xd38f4c3834dd134b, 0xa4879212433cf6d3,
      0xa1c59294e24e5d37, 0xb3cab72a8b2]))) (.leaf 0x14494b852d7)) (.fork (.fork
      (.leaf 0xf713284ba7) (.leaf 0xb9712464354e0e)) (.leaf 0x593964458e9015))) (.fork (.fork
      (.fork (.leaf 0xdd7267c8cd) (.leaf 0x1243402ce05)) (.leaf 0x2b8f5f8d7af)) (.fork
      (.leaf 0x164f3d34ea9) (.leaf 0x64a938a42e8b1b))))))

/-- A part of `db8_67`. -/
def db8_67_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x266c995) (.leaf 0x59c12e12f68a72))
      (.leaf 0x2a113d64f3b)) (.fork (.fork (.leaf 0x54149c7) (.leaf 0x2fcfb97538a321cb1a238c8b9))
      (.leaf 0x2b69a8069f7))) (.fork (.fork (.fork (.leaf 0x15ca57215c657115c2)
      (.leaf 0xade2b74adca9f953914e253794d33768d3d2c74a69)) (.leaf 0xae5537d)) (.fork (.fork
      (.leaf 0x575cbdf) (.leaf 0x64ed64e518924148710cf2f64b26)) (.leaf 0x10ca4300ff3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3aa8ea8) (.leaf 0x2a2ca8893724dc0998)) (.leaf 0xb3dd0df))
      (.fork (.fork (.leaf 0x163d2bf4a71) (.leaf 0x2ce564815bb4e012183d20d362c449ae26b0913))
      (.leaf 0xd543528d2c3460a35))) (.fork (.fork (.fork (.leaf 0x15cd)
      (.leaf 0xa83165b593cc912c709b526588e323108ba)) (.leaf 0x1925593d5cb)) (.fork (.fork
      (.leaf 0x17bf379cd51) (.leaf 0x166a)) (.leaf 0xb982e564e2cc822c689b2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3198c64) (.leaf 0xa85aa0c5371208402ca68))
      (.leaf 0x150b435500b)) (.fork (.fork (.leaf 0x2fc927449bd) (.leaf 0x1947))
      (.leaf 0x571945e4bd918e3af891d))) (.fork (.fork (.fork (.leaf 0x2a2ea8b2a2aa8a2a26) (.leaf
      (words [0x3426f48cd23088b8, 0xcd1b2f90be22e70a, 0x7500b3ff4e0f352, 0x94e6d3844bb52d74,
      0x2cf2ae2945]))) (.leaf 0x2a1753f54d3)) (.fork (.fork (.leaf 0x10c537d4d19) (.leaf 0x1462))
      (.leaf 0x2fc6b979245)))) (.fork (.fork (.fork (.fork (.leaf 0x46991a446891a0) (.leaf
      (words [0x822ee8b392c689d3, 0x4e953834dd13244c, 0x8b2a1c48f4f733db, 0xcb3dab94ae3ab7ea,
      0x133bf3ee61b976cf, 0x3]))) (.leaf 0xb3a521f)) (.fork (.fork (.leaf 0x2fc12cc4b27)
      (.leaf 0x57294623b04920)) (.leaf 0x3780dd63730d1b2e70a34))) (.fork (.fork (.fork
      (.leaf 0xbed24748c3) (.leaf
      (words [0xe52c90aff2668919, 0x936c4b8d0d13244b, 0x9bd669591563d542, 0x28129ee25f6d7cd5,
      0x75297aa4828c6a1b, 0x2fc2a88aa14a2ea]))) (.leaf 0x19415f6572f)) (.fork (.leaf 0x116f3a7ce8b)
      (.leaf 0x596938a3d489b3)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca73)
      (.leaf 0x3133bf3ee61b9653974e3138a49010d03dd8f723a54e0d34b4c912ef0b27))
      (.leaf 0x2fc53db4f63)) (.fork (.fork (.leaf 0x192126a491d)
      (.leaf 0x2b69a8b10d93db0f38380cddb3264b2f28b49a226788bb)) (.leaf 0x2fbfb3bece5))) (.fork
      (.fork (.fork (.leaf 0x5f757d9) (.leaf 0x5f717da5f617d4)) (.leaf 0x17c753dd457)) (.fork
      (.fork (.leaf 0x2a213264c67) (.leaf 0x2e5d5f655bd48710d13d08bee2f64bbd268099624648e123108ba))
      (.leaf 0x2b80add920f37689a2)))) (.fork (.fork (.fork (.fork (.leaf 0x3fd0ff2)
      (.leaf 0xae52b8e591137c4054e053740d47)) (.leaf 0x1647483d179)) (.fork (.fork
      (.leaf 0x2a032c4caff) (.leaf 0x2e5d380c912)) (.leaf 0x192c5f1138c42f0b1b))) (.fork (.fork
      (.fork (.leaf 0xae14131) (.leaf 0x2e5c490cf6d3adcb1b26d48b9)) (.leaf 0x2b8b59bd645)) (.fork
      (.leaf 0x8c94e0f) (.leaf 0x136e4818f363738c662bf8996))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3748dd03738dcc) (.leaf 0xb36eb754e290153d489a9)) (.leaf 0xa8250c1)) (.fork (.fork
      (.leaf 0xf712ce4a3f) (.leaf 0xb395380486cf483780c782f50ba826ac9a8))
      (.leaf 0x59414e84e012183d209af))) (.fork (.fork (.fork (.leaf 0xb96ee59)
      (.leaf 0x165b4e352423ddcd2d2c6ca3726d48b9)) (.leaf 0x2e4f53fd4f5)) (.fork (.fork
      (.leaf 0x14dd375cd3d) (.leaf 0x10d4)) (.leaf 0x167a59c12e12f68a72)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e0d381) (.leaf 0xa3f28d4a2b)) (.leaf 0x16454df52e1)) (.fork (.fork
      (.leaf 0x120f31bcbbb) (.leaf
      (words [0xe82ce4b262c6ca71, 0xce0d3768c912fb8b, 0xdc136e45c50d1406, 0xb56ed4ff517d4494,
      0x7db5f1566f59a55c, 0x8ecfcae52b8ea8b1, 0xb9]))) (.leaf 0x2ce0ade2a1042ecc88))) (.fork (.fork
      (.fork (.leaf 0x3d349ad) (.leaf 0xbf10e0f321cb1b29a89bd26d48b9)) (.leaf 0x2fcf5f9d7d3))
      (.fork (.leaf 0x17db3db4eb7) (.leaf 0x646190e409cbee))))))

/-- A part of `db8_67`. -/
def db8_67_17 : Bank ℕ :=
  .fork db8_67_15 db8_67_16

/-- A part of `db8_67`. -/
def db8_67_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464913) (.leaf 0xb95123b))
      (.leaf 0x97d4f77)) (.fork (.fork (.leaf 0x534c995)
      (.leaf 0xbf32cfcb3cab7053712474364f773d64ded3464b3128d8a2d23148b9)) (.leaf 0x2e61652592b)))
      (.fork (.fork (.fork (.leaf 0x150c54295085419504) (.leaf 0x2fbf4e5939448d90ce43190c4))
      (.leaf 0xa88d373)) (.fork (.fork (.leaf 0x15093264bd1) (.leaf 0x10152f60bba29008b9))
      (.leaf 0xb3eab92a8a90df3288b3a)))) (.fork (.fork (.fork (.fork (.leaf 0x3834e0b)
      (.leaf 0xc4cefccb990f663830bbc)) (.leaf 0xb37d0c1)) (.fork (.fork (.leaf 0x15092cc4a69)
      (.leaf 0xb9757d95f24eb7380c912)) (.leaf 0x247891423888bb))) (.fork (.fork (.fork
      (.leaf 0x537c12f) (.leaf 0x59014d84e450df3db49b52660997)) (.leaf 0x1913590d5cb)) (.fork
      (.fork (.leaf 0x17a7373cd4d) (.leaf 0xd42)) (.leaf 0xae52b8a4ddc9a2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f7cbd9) (.leaf 0xadfaa163244b26)) (.leaf 0x53b500b)) (.fork (.fork
      (.leaf 0x2cf927449a9) (.leaf
      (words [0xd229a891323808cc, 0xcc8e3230be22f50b, 0xda8e0337d4dd8356, 0x453713844820f6c3,
      0xb70a8319355eb94f, 0x2e66b976b7eadca]))) (.leaf 0x101640308e1))) (.fork (.fork (.fork
      (.leaf 0x2a1aa862a16a852a12) (.leaf 0x5f117c053dd4545140f592904919)) (.leaf 0x2a0953d54d3))
      (.fork (.fork (.leaf 0xf5f37dcd11) (.leaf 0x164551888b9)) (.leaf 0xbf22e604904e082ce09d0))))
      (.fork (.fork (.fork (.fork (.leaf 0x437d0d9) (.leaf
      (words [0x822ce4b1a274c9c8, 0xcf383834dd03244c, 0x9115094dc923d437, 0x1b962a20a85d66f5,
      0xc4cee6]))) (.leaf 0xaddd215)) (.fork (.fork (.leaf 0x2cf12cc4b13)
      (.leaf 0xbf12e61652138a2c6ca3726d48e023148b9)) (.leaf 0x26b09a226608e1))) (.fork (.fork
      (.fork (.leaf 0xb2f271c8b9) (.leaf 0x17ad)) (.leaf 0x2e6159e565b)) (.fork
      (.leaf 0x2e4d37d4deb) (.leaf 0x5208949)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2904a3f) (.leaf 0x3dd8f6c)) (.leaf 0x2cf53db4f4f)) (.fork (.fork
      (.leaf 0x17d92724915) (.leaf
      (words [0xd228ac9a2244c8cc, 0x4dd0356cc872f50b, 0xde90ce4300e0337d, 0x259e5648544d4fc4,
      0x75c97d248c64d591, 0xcab8aadfaa2ca312, 0x2fc4b3]))) (.leaf 0x2e61ae46b73))) (.fork (.fork
      (.fork (.leaf 0x5efd7bb) (.leaf 0x57295c857115c2)) (.leaf 0x17a7534d459)) (.fork (.fork
      (.leaf 0x192131e4bed) (.leaf 0x2e5db36990c5f6521c4344f422fb89d326d49a023848ba))
      (.leaf 0x2a1aa841205374899a)))) (.fork (.fork (.fork (.fork (.leaf 0x3d8cf5d)
      (.leaf 0xb3f2cf659bd3704820f6d3834de52ce4b3127448c2)) (.leaf 0x14dd4855171)) (.fork (.fork
      (.leaf 0x647cb13) (.leaf 0xbf06b8aae12a22a871503436d0cb3ddce033790c8e2c989c723088b8))
      (.leaf 0x19185ec13784840b07))) (.fork (.fork (.fork (.leaf 0x2a13)
      (.leaf 0x2fceb9997c54304b1b26d48b9)) (.leaf 0x2b73596d647)) (.fork (.leaf 0x7bb4e0f)
      (.leaf 0x23888ce23108ba))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x351cd41)
      (.leaf 0x9a8267899423088b8)) (.leaf 0x17cd431501b)) (.fork (.fork (.leaf 0xdf72c9ca37)
      (.leaf 0x2b8cae2ab84ae0ab80ade97b45ec939b3238b2626f89a42688915))
      (.leaf 0x59194de4dd920e3cf89a1))) (.fork (.fork (.fork (.leaf 0x2cf4b3cacf0b3bacec)
      (.leaf 0x3133596d38d34b4b1b28dc9b5)) (.leaf 0x2b8f544d4dd)) (.fork (.fork
      (.leaf 0x1463356cd3d) (.leaf 0xd50)) (.leaf 0x4909238459cbbc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4bd92f4) (.leaf
      (words [0x392c74a35271c9b3, 0x4ded3790c993244b, 0x4c97e359bd370383, 0x1ae52b8ea8b19346,
      0x3133bf3ee6]))) (.leaf 0x14f14e452d7)) (.fork (.fork (.leaf 0x4324c91) (.leaf 0xea13a5ce8d))
      (.leaf 0x17be5ed17aa4074be8))) (.fork (.fork (.fork (.leaf 0x3b04921) (.leaf 0x2e584354c91))
      (.leaf 0x2cf95f857b9)) (.fork (.leaf 0x17b33d0ceb9) (.leaf 0x1bf86a40c87))))))

/-- A part of `db8_67`. -/
def db8_67_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26949a1) (.leaf 0x2cf04e04c7a2c489aa))
      (.leaf 0x2b713d64f43)) (.fork (.fork (.leaf 0x593c9a9) (.leaf 0xdf537ac8cd))
      (.leaf 0x2e4fa85ea0d))) (.fork (.fork (.fork (.leaf 0x166a59a16665991662)
      (.leaf 0xc4cefcfb93d93f2eecb2e2c98a66)) (.leaf 0xb955391)) (.fork (.fork
      (.leaf 0x164f31e4bdb) (.leaf 0xbf02e5d5f650c73dd0bee23848bb)) (.leaf 0x14fc53c916f34d8a66))))
      (.fork (.fork (.fork (.fork (.leaf 0x3ce4f35) (.leaf 0x14de4dd8f3e31bcbd92eec99f))
      (.leaf 0x2fc143450c7)) (.fork (.fork (.leaf 0x164f2c44a73) (.leaf 0xb992e5a64a8c86))
      (.leaf 0xec03ad8a41))) (.fork (.fork (.fork (.leaf 0x167b) (.leaf 0x56ed2ed4b8d167))
      (.leaf 0x194959e55c5)) (.fork (.leaf 0x6354d5b) (.leaf 0xb982e564e44c822c689b2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3244c8d) (.leaf 0xa89166f593d0d13db4f3a))
      (.leaf 0x5915017)) (.fork (.fork (.leaf 0xbdb29cca2d) (.leaf 0x191f)) (.leaf 0x15e051e093f)))
      (.fork (.fork (.fork (.leaf 0x2b82ae02b7eadf2b7a) (.leaf 0x139b48f50d5))
      (.leaf 0x2a2f544d4d3)) (.fork (.fork (.leaf 0x4914e0d) (.leaf 0x100a))
      (.leaf 0xe0c3808d2f)))) (.fork (.fork (.fork (.fork (.leaf 0x4855213)
      (.leaf 0x3133bf3cf763a54c91)) (.leaf 0xb99d245)) (.fork (.fork (.leaf 0xdf7323cb9f)
      (.leaf 0xa7229a0a40)) (.leaf 0x4e013764db0ffd))) (.fork (.fork (.fork (.leaf 0xc97271c8c3)
      (.leaf 0x647191a64517b55e9d4d7517537845c4a6d)) (.leaf 0x2b715f257af)) (.fork
      (.leaf 0x12e33aace97) (.leaf 0x5140a6b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c98b24) (.leaf 0x3133bf3ee59b36eb754594f763a54e0d34b8c912ef0131))
      (.leaf 0x12ed4074fff)) (.fork (.fork (.leaf 0x2a1526f4995) (.leaf
      (words [0x6c29a899824608cc, 0x8c8e2f90be22f60a, 0x768dd83738d4d34d, 0x93d10f423b0ce033,
      0x38448510d93da8f5, 0x514ec53754d75165, 0xa85994e5f3d7b959, 0xb976a2c])))
      (.leaf 0x29c0a6628f88b9))) (.fork (.fork (.fork (.leaf 0x646d917) (.leaf 0xa892a22a882a1c))
      (.leaf 0x190f535d45f)) (.fork (.fork (.leaf 0x2b93328cc71) (.leaf 0x643d65c5188b1d23108b9))
      (.leaf 0x2ce8b37921937909ac)))) (.fork (.fork (.fork (.fork (.leaf 0x405d013)
      (.leaf 0x3133bf3cf763a54c912ef012f)) (.leaf 0x6a45199)) (.fork (.fork (.leaf 0x2b692c44b07)
      (.leaf 0xb974c87)) (.leaf 0x19345f313944310b27))) (.fork (.fork (.fork (.leaf 0x2fbd)
      (.leaf 0x2fceb96593b4304b1b26d48b9)) (.leaf 0x2cdd596d64f)) (.fork (.leaf 0x2b7537b4dd9)
      (.leaf 0x4e410c03d60c88))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3774ddb)
      (.leaf 0x3133bf3ee63b962cdbadd4f763a54e0d3244bdb2eec131)) (.leaf 0xadc50bb)) (.fork (.fork
      (.leaf 0x5144a6d) (.leaf 0x2fc4383cc872c6ca6a26f48b9)) (.leaf 0x166453f13943d709bf))) (.fork
      (.fork (.fork (.leaf 0x2fc4bf0afc0befafbc) (.leaf 0x2fcfb99ae6464ad7c559b92423244b1b))
      (.leaf 0x17a758fd5bd)) (.fork (.fork (.leaf 0x15cb356cd47) (.leaf 0x1511))
      (.leaf 0x17e25f612ed2f90914)))) (.fork (.fork (.fork (.fork (.leaf 0x4e5d395)
      (.leaf 0x3133bf3cf763244b3928fca2b)) (.leaf 0x172f4bdd2ed)) (.fork (.fork (.leaf 0x4e44c87)
      (.leaf 0x2e5c5f614624344c86)) (.leaf 0x2ceaae0aa1a4314c92))) (.fork (.fork (.fork
      (.leaf 0x10cf271c8e1) (.leaf 0x2e66b9713904e38c88)) (.leaf 0x1c1d65358ad)) (.fork
      (.leaf 0x191d3d0cec1) (.leaf 0x2cf6ae390dd))))))

/-- A part of `db8_67`. -/
def db8_67_20 : Bank ℕ :=
  .fork db8_67_18 db8_67_19

/-- A part of `db8_67`. -/
def db8_67_21 : Bank ℕ :=
  .fork db8_67_17 db8_67_20

/-- A part of `db8_67`. -/
def db8_67_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23888e0) (.leaf 0xb38921d))
      (.leaf 0x920cf6d)) (.fork (.fork (.leaf 0x5144915)
      (.leaf 0xbf3efbfb3f5513432cf77380c9c926fc8e323108ba)) (.leaf 0x2cfd6535925))) (.fork (.fork
      (.fork (.leaf 0x14f853d94f453c94f0) (.leaf 0x3d88c91)) (.leaf 0x2a114e45373)) (.fork (.fork
      (.leaf 0x14eb31ecbd1) (.leaf
      (words [0x272c90a2b26f4996, 0x4bf32f6cba92e74b, 0xbd52ed463d0cf3a5, 0x159a55bb51893954,
      0x194]))) (.leaf 0xb3f2b94a8b10db)))) (.fork (.fork (.fork (.fork (.leaf 0x3814e03)
      (.leaf 0x3838e04)) (.leaf 0xae3d0d9)) (.fork (.fork (.leaf 0x14f52c74a69) (.leaf 0x1451))
      (.leaf 0x247091223808b9))) (.fork (.fork (.fork (.leaf 0x1479)
      (.leaf 0x2fbf4e5d0d834b4c91238c8cf)) (.leaf 0x17d959c55bd)) (.fork (.fork
      (.leaf 0x167f383cd47) (.leaf 0x2e5b)) (.leaf 0x2a26a871371))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f50bd22f40bce) (.leaf
      (words [0x912ef0b1b271c131, 0xf6d3a54e0e3828c, 0xe52b8eadd523d436, 0xfb98ae61b962ceaa,
      0xc4cefc]))) (.leaf 0x538d00b)) (.fork (.fork (.leaf 0x2cdb26cc9a9) (.leaf
      (words [0xd22c4491323808cc, 0x4d5b3230c872f50b, 0x300f6c3da8e0337d, 0x55ee94fc53712124,
      0x2e66adf993]))) (.leaf 0xd4634f08cd))) (.fork (.fork (.fork (.leaf 0x194e653194a6521946)
      (.leaf 0x3133bf06e5d65017c45f0165b53c138d34b4b2f29c0a4128dc9bd24708b8))
      (.leaf 0x29f753754d7)) (.fork (.fork (.leaf 0xeab350cd11) (.leaf 0x59714622c748b9))
      (.leaf 0xbf12e5c48e4e04)))) (.fork (.fork (.fork (.fork (.leaf 0x43550cf)
      (.leaf 0xb99ae6464ad24249010df2cecb1d)) (.leaf 0x2a2b490d207)) (.fork (.fork
      (.leaf 0x2cdb2c6cb11) (.leaf 0x2fcfbefd9484e5138a43690d83834d543244b2726f4914233c8b9))
      (.leaf 0x194a5f892424368b3b))) (.fork (.fork (.fork (.leaf 0xb1b26cc8b9)
      (.leaf 0x2fcf5f3566956f517945c50153a2cd0f3244bce2c90a66)) (.leaf 0x2cff59e564f)) (.fork
      (.leaf 0x2cf5380cde5) (.leaf 0x145e4bd918e3af891d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x28b0a2a) (.leaf 0x2fcfbf150cb)) (.leaf 0x2ce33d8cf4d)) (.fork (.fork
      (.leaf 0x17bf26bc919) (.leaf 0xada54dc402cbcf29a4a2d)) (.leaf 0x2e4dadf6b73))) (.fork (.fork
      (.fork (.leaf 0x5ed57b1) (.leaf 0x540950053f94fc)) (.leaf 0x164f53a544b)) (.fork (.fork
      (.leaf 0x17d93264be5) (.leaf 0x2e61b9757d959a52124344f433b04bee26d491f23848ba))
      (.leaf 0x193464a918f355091c)))) (.fork (.fork (.fork (.fork (.leaf 0x3d3cf4d)
      (.leaf 0xde43768dd0)) (.leaf 0x144b45ed171)) (.fork (.fork (.leaf 0x5f54b2f)
      (.leaf 0x2fccb992cfca31275c97d248c59f151353750db383cde4)) (.leaf 0x190e5e9936e4818afd)))
      (.fork (.fork (.fork (.leaf 0x194b) (.leaf 0x2c6ca3526d48b9)) (.leaf 0x2b735975645)) (.fork
      (.leaf 0x194d3834d5b) (.leaf 0x194264b991a64418fc63c98e863518ca63018ac6289460))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34f4d37) (.leaf 0x16702f50a6c28b48bb))
      (.leaf 0x172f409d01d)) (.fork (.fork (.leaf 0xd112904a37) (.leaf 0x2488918))
      (.leaf 0x58f94d64db92063cd899b))) (.fork (.fork (.fork (.leaf 0xb37ecdb)
      (.leaf 0xc4cee6259bd2432ce8a7328dc9c7)) (.leaf 0x2b7f540d4dd)) (.fork (.fork
      (.leaf 0x139537d4d2d) (.leaf 0x15c9)) (.leaf 0x49012364594bba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491d243) (.leaf 0x313359bcc8c3208bba2ce4a37274c9c7)) (.leaf 0x14d34dbd2d7)) (.fork
      (.fork (.leaf 0x4054bdd) (.leaf
      (words [0x582ee8b2f29d091f, 0x10ca4054ec13568d, 0x96592b5f1566f4e3, 0x4bf0ae66b992e5cb,
      0xc4c6fc]))) (.leaf 0x17ba5ec17a6406cbe4))) (.fork (.fork (.fork (.leaf 0xdf526f48cd)
      (.leaf 0x17cc5700eb83544d3d)) (.leaf 0x2cf15f657bb)) (.fork (.leaf 0x5e54eb7)
      (.leaf 0x64f92364338b2f))))))

/-- A part of `db8_67`. -/
def db8_67_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268499f) (.leaf 0x65012f52fb891e))
      (.leaf 0x2a253db4f3b)) (.fork (.fork (.leaf 0x572c921) (.leaf 0xb97538a321c8b9))
      (.leaf 0x2b85a88e9f9))) (.fork (.fork (.fork (.leaf 0x5925647)
      (.leaf 0xbf06e5db93eb8aae12a22a8710cb402ce033238b262c74a66)) (.leaf 0xb3f5387)) (.fork (.fork
      (.leaf 0x164731bcbd9) (.leaf 0x17d951888e3)) (.leaf 0x139a4e41165)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b0cebd) (.leaf 0x3133bf3eb753dd8c912ef0b1b29c8131)) (.leaf 0x2e6143650bb))
      (.fork (.fork (.leaf 0x16452c1ca73) (.leaf 0x65117dc48f10d4)) (.leaf 0xd5a3540a37))) (.fork
      (.fork (.fork (.leaf 0x5924131) (.leaf 0x138a2c70a3726d48c4)) (.leaf 0x193b59a55c9)) (.fork
      (.fork (.leaf 0x17dd3814d51) (.leaf 0x15cb)) (.leaf 0xb982e564e34c822c689b2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3224c83) (.leaf 0x405900c)) (.leaf 0x590d015)) (.fork
      (.fork (.leaf 0xb9f28dca2d) (.leaf 0xb3f594e649991e6471912644190c5ee57a759e4bdf))
      (.leaf 0x57294623b0891f))) (.fork (.fork (.fork (.leaf 0xadaab68)
      (.leaf 0xc4cd65b4e34d2d2c94b1b28dc9b5)) (.leaf 0x2a2354254d3)) (.fork (.fork
      (.leaf 0x4854ddb) (.leaf 0x10152fa4913)) (.leaf 0x3828e0034b4b9e28d88ce)))) (.fork (.fork
      (.fork (.fork (.leaf 0x482d207) (.leaf 0x2b913284b39)) (.leaf 0xb95523d)) (.fork (.fork
      (.leaf 0xd0f2e9cb9d) (.leaf 0x5f615c15448eb7383ca76)) (.leaf 0x3d30f423ce0e83))) (.fork
      (.fork (.fork (.leaf 0xc6f267c8c3) (.leaf 0x2a2c59bd63d4b8d0d13db4be52bfc9af))
      (.leaf 0x2a235f6d7a9)) (.fork (.leaf 0x12373d9ce8b) (.leaf 0x59b92363d989c7)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c24b07)
      (.leaf 0x2fcfb986e59b3aab75437d0c532449c726cc131)) (.leaf 0x11673ffcff5)) (.fork (.fork
      (.leaf 0x193526f491d) (.leaf
      (words [0x9824608e023308b8, 0x4be229b0a6a26689, 0xe5936c3db0f6a37d, 0x9653992664314dd4,
      0xcfdae4ea21a8569f, 0x2fc4bf0a]))) (.leaf 0x3133b99ee55))) (.fork (.fork (.fork
      (.leaf 0x644d90d) (.leaf 0x64e993864d1932)) (.leaf 0x17cf53fd455)) (.fork (.fork
      (.leaf 0x2b6b31ecc71) (.leaf 0x5f65462)) (.leaf 0x2b82ade121137709a4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x402d009) (.leaf 0xc4cefcfb99aa2ea889644490d21248290df3db4e0d3244bbb2c74a73))
      (.leaf 0x17b94865183)) (.fork (.fork (.leaf 0x2a172c9caff) (.leaf 0xb9754dd5124e03))
      (.leaf 0x19305f213904300b1d))) (.fork (.fork (.fork (.leaf 0x2ced)
      (.leaf 0xb9750c13adcb1b26d48b9)) (.leaf 0x2b8959c5649)) (.fork (.leaf 0x2a253814dd3)
      (.leaf 0x13804860f483780c782c409a8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3770dda3760dd6) (.leaf 0x2b92437d0153dd4ea9274499f)) (.leaf 0xa8750d1)) (.fork
      (.fork (.leaf 0x4054a75) (.leaf 0x53754d3)) (.leaf 0x165a53c938a3d489b5))) (.fork (.fork
      (.fork (.leaf 0xb98ee61) (.leaf 0x321c9b5238c8cf)) (.leaf 0x2e67545d4f9)) (.fork (.fork
      (.leaf 0x150d3814d3d) (.leaf 0x2e65)) (.leaf 0x17e05f592eb2f88912)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e3538b) (.leaf 0x139a4e610c73ffcd1b)) (.leaf 0x164f4e1d2e1)) (.fork (.fork
      (.leaf 0x12393264bbd) (.leaf 0x2fc4bf08b312c9c8bb)) (.leaf 0xb36ab72a8290c13208b1a))) (.fork
      (.fork (.fork (.leaf 0x10bb26cc8e1) (.leaf 0xbf112424338e08321cb2729b0a4128dca2b23348b9))
      (.leaf 0x1a9164b58a3)) (.fork (.leaf 0x63ccec3) (.leaf 0x2b7ea8590c53238b26))))))

/-- A part of `db8_67`. -/
def db8_67_24 : Bank ℕ :=
  .fork db8_67_22 db8_67_23

/-- A part of `db8_67`. -/
def db8_67_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c91d) (.leaf 0xbf19245))
      (.leaf 0xa2ecf6d)) (.fork (.fork (.leaf 0x53749a1) (.leaf
      (words [0x312c68a3623148b9, 0xde43464c872ee8b, 0x3550bb3ffcf663d3, 0xb53dd4dd51510d94,
      0xe5db3f97d85f1165, 0x2]))) (.leaf 0x2fcf653d93b))) (.fork (.fork (.fork (.leaf 0x5455513)
      (.leaf 0x15102f38a66)) (.leaf 0x2b7f4e5d379)) (.fork (.fork (.leaf 0x15bd2f94bdb)
      (.leaf 0xbefd72d5189241433cb2726f491d24648b9)) (.leaf 0x3230c822ef4b9c28a88c2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a0ce81) (.leaf 0xbf3ecfcb3daceb59a5015274499423088b8))
      (.leaf 0xb3a50cb)) (.fork (.fork (.leaf 0x570ca73) (.leaf 0xbf26fbf64d57e05f65247))
      (.leaf 0xbf22fa0a2b))) (.fork (.fork (.fork (.leaf 0x1507) (.leaf
      (words [0xec2f64a3f28b4998, 0x4f383264c672fb8b, 0xe452ed437cf6d3d5, 0xa590964057015be4,
      0x5f6d7a]))) (.leaf 0x191b59155cb)) (.fork (.fork (.leaf 0x17b13764d4d) (.leaf 0x1678))
      (.leaf 0xb3eacf04e04c7a2c489aa))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be3)
      (.leaf
      (words [0x912c909d3271c9bf, 0x90c74028f763768c, 0x919212437d0d4434, 0x4a892a1459914dc4,
      0xbf3ece]))) (.leaf 0x14f142f500b)) (.fork (.fork (.leaf 0x2e6127449b3) (.leaf
      (words [0x6a299c91323808cc, 0x8c8c2f88bd42c1ca, 0xdb0f6a380cd5b323, 0x35f254f753714593,
      0xb99ae5d64d57e]))) (.leaf 0x57014583ae0913))) (.fork (.fork (.fork (.leaf 0xa86ea17) (.leaf
      (words [0x3423848cd23088b8, 0x4d1b2f88b9c2904a, 0xa50e8a383cd4b34b, 0x545bd00b3af0eb23,
      0xb3cab8a51652f]))) (.leaf 0x2a1153d54d3)) (.fork (.fork (.leaf 0x10253554d19)
      (.leaf 0x10152f6cafd29c4a2b)) (.leaf 0xbf22e60490ce082ce09d0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45e9178) (.leaf 0x313359bcf3a3cd8bba2bf49c726588b9)) (.leaf 0x2b93490d211)) (.fork
      (.fork (.leaf 0x2e592cc4b1d) (.leaf 0x2e5d572891e)) (.leaf 0x26b09a226608e3))) (.fork (.fork
      (.fork (.leaf 0xb9d23348c3) (.leaf 0x2ceab392ce24869218)) (.leaf 0x313359dd66f)) (.fork
      (.leaf 0xffd3a54e81) (.leaf 0x5348999)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29b4a69) (.leaf 0xbf12e5c48e8e03)) (.leaf 0x2e5d3db4f59)) (.fork (.fork
      (.leaf 0x19112664923) (.leaf 0xf6c3da8b312904a2d)) (.leaf 0x2fcfae5eb83))) (.fork (.fork
      (.fork (.leaf 0x5f3d7cd) (.leaf 0x59f967c59e1676)) (.leaf 0x17b35375459)) (.fork (.fork
      (.leaf 0x19473284bf3) (.leaf 0xb9750ce328cc96274c8b9)) (.leaf 0x2a12a821209)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3db4f69)
      (.leaf 0xc4cefcfb99acfcb3dab94ae3ab73a8b2a1c490cf6d3a54e0d3744c912eecb3b))
      (.leaf 0x15bb460d179)) (.fork (.fork (.leaf 0x651cb3b)
      (.leaf 0x2fcfb3fab80ade99265f3d665572d513534d45d436cf4c3adc915))
      (.leaf 0x19225ee93824868b11))) (.fork (.fork (.fork (.leaf 0xadcc12f)
      (.leaf 0x2e6765357c549090cb2c90a3726d48b9)) (.leaf 0x2b7f59a5645)) (.fork (.leaf 0x8604dd1)
      (.leaf 0x4058d462f78a76))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3568d583558d54)
      (.leaf 0xa8b163c4dc1208481100a3db4995)) (.leaf 0x192d42f5027)) (.fork (.fork
      (.leaf 0xf552c74a41)
      (.leaf 0xb9758fc63c98e85f3d4f453714d33da8ec0380cddb356cc872f50bd224548e1))
      (.leaf 0x59514ec4e1121c3d309a9))) (.fork (.fork (.fork (.leaf 0xb3fecf9)
      (.leaf 0xb99965b544d38d4908d2d2c6ca3726d48b9)) (.leaf 0x2b9154454df)) (.fork (.fork
      (.leaf 0x14d33734d3d) (.leaf 0x2e5d)) (.leaf 0x151654312d72f50a6c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4de5377) (.leaf 0x3133bf3ee66437cf6d3244bba)) (.leaf 0x15bb4bad2e1)) (.fork
      (.fork (.leaf 0x11792f64bbb)
      (.leaf 0xb9717cd56f15bb5188ea13a34d583244bbb2e70b1b29c49c7247c8e1))
      (.leaf 0x1920645990c409cbec))) (.fork (.fork (.fork (.leaf 0x3cec999)
      (.leaf 0x65399442fc8922)) (.leaf 0x2e5d5f757c9)) (.fork (.leaf 0x17c93d64eb9)
      (.leaf 0x164858f90172f68a72))))))

/-- A part of `db8_67`. -/
def db8_67_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ab) (.leaf 0xb95138f))
      (.leaf 0x2b833d8cf45)) (.fork (.fork (.leaf 0x598c9bf)
      (.leaf 0xbf06a2ca88aa1ca86166556ed4594e6d00b380cdd134f4be22f68bd8)) (.leaf 0x2fc1a886a17)))
      (.fork (.fork (.fork (.leaf 0x167e59f167a59e1676) (.leaf 0x59e15104900f70))
      (.leaf 0xbf1d39b)) (.fork (.fork (.leaf 0x16793284bd9) (.leaf 0x64819166430bec))
      (.leaf 0x166459691793500a70)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf39)
      (.leaf 0xc4cefcf4918e082eecb1b28ac9d3271c8bb)) (.leaf 0x12d945c5167)) (.fork (.fork
      (.leaf 0x166f2cbca71) (.leaf 0x2e5d653992c64a8f592fc8922)) (.leaf 0x145a5140a6b))) (.fork
      (.fork (.fork (.leaf 0x17c3) (.leaf
      (words [0xee2fb0b2426f4996, 0x4fff3db4ea93244b, 0xbd52ed4b8d0cf409, 0xf59a55cb4e553704,
      0xa2c65057dc5f5166, 0x2]))) (.leaf 0x2a01594563d)) (.fork (.leaf 0x191b376cd5b)
      (.leaf 0xbf3afc44e54c92))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc91)
      (.leaf 0xbf3d0df3d8cf4327449bd2680131)) (.leaf 0x593d017)) (.fork (.fork (.leaf 0xc712c24a2d)
      (.leaf
      (words [0x8e2f90be229a89b3, 0x8e033740d3834d8c, 0x8210d9402cf6c3da, 0xf5e994fd53d14dc4,
      0xb976b7ea8317c]))) (.leaf 0x16085280967))) (.fork (.fork (.fork (.leaf 0xae0eb7f)
      (.leaf 0x166e48d8f66)) (.leaf 0x2b7353d54dd)) (.fork (.fork (.leaf 0x12ed3534d2f)
      (.leaf 0xe05)) (.leaf 0xf703d98e972e98a3e)))) (.fork (.fork (.fork (.fork (.leaf 0x487d21b)
      (.leaf 0xe0a3800d2d2ea4a3f28d88ce)) (.leaf 0xbf35247)) (.fork (.fork (.leaf 0xeab2f6cba9)
      (.leaf 0x5729462)) (.leaf 0x4e1937c4dc8fff))) (.fork (.fork (.fork (.leaf 0xd1923848cd)
      (.leaf 0x545950c2f50a6c)) (.leaf 0x2b7f5f3d7b1)) (.fork (.leaf 0x15113dc4e9f)
      (.leaf 0x643136c4810afd)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ce8b38)
      (.leaf 0x3133bf12e66b992e5948f4f6d3d78d2c32189bd)) (.leaf 0x138d42f4fff)) (.fork (.fork
      (.leaf 0x2b7326cc99f) (.leaf 0xb3954d22f50b112bf4a6a)) (.leaf 0x29c8a6829008bb))) (.fork
      (.fork (.fork (.leaf 0x19266491922648191e) (.leaf 0xb3d2cf2b3c2cee)) (.leaf 0x192153a545d))
      (.fork (.fork (.leaf 0x31313284c97) (.leaf 0x14623d34b1d23148b9)) (.leaf 0x2ce2b36121d))))
      (.fork (.fork (.fork (.fork (.leaf 0x43010be42f10ba) (.leaf 0xc4cc9d1271c8c3))
      (.leaf 0x6fe51a3)) (.fork (.fork (.leaf 0x2b752c74b09) (.leaf 0x14585159454))
      (.leaf 0x19405f612384340b2f))) (.fork (.fork (.fork (.leaf 0xa3523348b9)
      (.leaf 0xae517db572d3814db92f74bb52e140950152fb8bec)) (.leaf 0x2ceb59a564f)) (.fork
      (.leaf 0x2b8d380cddb) (.leaf 0x48f10d43db0e04))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3794de3) (.leaf 0xb36eb94ae3ab755ec13724054fff3ce0e0d3244b392c6ca3f28b49b322ec131))
      (.leaf 0xaded0c5)) (.fork (.fork (.leaf 0x14d32bf4a69)
      (.leaf 0x2e5d5f6d7cf5f254f75164e03321ca6a2458912)) (.leaf 0x166e54192363d989c9))) (.fork
      (.fork (.fork (.leaf 0xbf16fc1)
      (.leaf 0x2b94ae3aa2c5f6d7a259bd65b4e5d3914dc0f6d3740d2d2f94b262c6ca2b))
      (.leaf 0x17b559155bd)) (.fork (.fork (.leaf 0x16433744d45) (.leaf 0xc87))
      (.leaf 0x194a65012f72fb891e)))) (.fork (.fork (.fork (.fork (.leaf 0x145851594545149450)
      (.leaf 0xbf3ea2ca8aaa1b3d8cf4e3d309d126b89a823088b8)) (.leaf 0x17bb4e0d2ed)) (.fork (.fork
      (.leaf 0x145f2fbcbd1) (.leaf 0xb971462)) (.leaf 0xb39ab7ea8590cb3238b26))) (.fork (.fork
      (.fork (.leaf 0x484c9a3) (.leaf 0x2e66b98565b4e6d0cb3dc8f70)) (.leaf 0x2b7364ad917)) (.fork
      (.leaf 0x192f3d64ec1) (.leaf 0x59711793508a72))))))

/-- A part of `db8_67`. -/
def db8_67_27 : Bank ℕ :=
  .fork db8_67_25 db8_67_26

/-- A part of `db8_67`. -/
def db8_67_28 : Bank ℕ :=
  .fork db8_67_24 db8_67_27

/-- A part of `db8_67`. -/
def db8_67_29 : Bank ℕ :=
  .fork db8_67_21 db8_67_28

/-- A part of `db8_67`. -/
def db8_67_30 : Bank ℕ :=
  .fork db8_67_14 db8_67_29

/-- A part of `db8_67`. -/
def db8_67_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22e88b8) (.leaf 0x5f311853528912))
      (.leaf 0x19453db4ec3)) (.fork (.fork (.leaf 0x4dcc999)
      (.leaf 0xbf3d66e4e2923a48d8c872ce48b9)) (.leaf 0x2b8d64fd915))) (.fork (.fork (.fork
      (.leaf 0x14da53614d653514d2) (.leaf 0xc4cefcf3dd8c91)) (.leaf 0x190f4dbd2f7)) (.fork (.fork
      (.leaf 0x51bcbcf) (.leaf 0xc4c57d92fb8bbc271c8b9)) (.leaf 0xb3cab8aa8890d1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x37d8df4) (.leaf 0xbf3ee60ae4aa2a49190df3820ca22eec9d0))
      (.leaf 0xae050cb)) (.fork (.fork (.leaf 0x14df2c1ca67) (.leaf 0x2a2c58f12043db4f392660994))
      (.leaf 0x167a54492423dc89d1))) (.fork (.fork (.fork (.leaf 0xbf3efc9)
      (.leaf 0xb99ae642c6c9d326d48bb)) (.leaf 0x17b9593d5bd)) (.fork (.fork (.leaf 0x164f3784d47)
      (.leaf 0xf62)) (.leaf 0xa8aaa204db4c662bf8996))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2e7cb9d) (.leaf 0x3133bf3ee59b36eb753dd8e953834c912ef0131)) (.leaf 0x534d009))
      (.fork (.fork (.leaf 0x2b7f26fc9a1) (.leaf 0x17d84340be4244c8e1)) (.leaf 0xbde2f508c3)))
      (.fork (.fork (.fork (.leaf 0x64c592b) (.leaf 0xb99ae64b98ae60)) (.leaf 0x1941542545f))
      (.fork (.fork (.leaf 0xe83346cd11) (.leaf 0x64614623d34a7328ac9b523148b9))
      (.leaf 0xbf02e5848dce002cc09c8)))) (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4)
      (.leaf 0xc4cefcfb3f2cf6ae52b8ea8b2a0d59bd5093a54e0d3244bbd2c6c9d1271c8b8))
      (.leaf 0x29f94845207)) (.fork (.fork (.leaf 0x2b7f2c9cb09) (.leaf 0x5ed17b25ec17ae))
      (.leaf 0x19405f612384340b31))) (.fork (.fork (.fork (.leaf 0xaff265c8bb) (.leaf
      (words [0x912fb8bec29cc998, 0x11714095015346cc, 0x7115bd56e938445e, 0x4a8b17db5f355cb5,
      0xb3f2b9]))) (.leaf 0x2cf359bd64f)) (.fork (.leaf 0x2b97383cddd)
      (.leaf 0xbf0ae5ab3cab8aa88a8ba9d4a5ea920a31a86ca04a7b8967254290d1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x26f89bc) (.leaf 0x2fc04e5cc8e2c989be)) (.leaf 0x2b8d3db4f45))
      (.fork (.fork (.leaf 0x17af267c913) (.leaf 0x15132f50bd22ce4a6728d08b8))
      (.leaf 0x3133a8aea21))) (.fork (.fork (.fork (.leaf 0x17aa5ea17a65e917a2)
      (.leaf 0x51614565151450)) (.leaf 0x163f534d449)) (.fork (.fork (.leaf 0x17a7319cbe5)
      (.leaf 0x2e63b97564e4344dd12744996)) (.leaf 0x1666597117b3508a72)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d0cf41) (.leaf 0x3133bf3eb753dd8e953244bbc2c6ca70)) (.leaf 0x12eb460d165))
      (.fork (.fork (.leaf 0x5e8caff) (.leaf 0xb9757c4380cd51)) (.leaf 0x57295c04058a71))) (.fork
      (.fork (.fork (.leaf 0x190b) (.leaf 0xae52b8e591136c4b8d0153ffce053740d47))
      (.leaf 0x2a1d59bd63f)) (.fork (.leaf 0x19253794d5b) (.leaf 0xbf32fc24e5cc90))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3440d0e) (.leaf 0x59bcc972f6cb2f29d8a74))
      (.leaf 0x1675434d015)) (.fork (.fork (.leaf 0xc972cbca2b)
      (.leaf 0xadf138b4854f3e3758c6e2c1899e)) (.leaf 0x59014d84dc12083ce0995))) (.fork (.fork
      (.fork (.leaf 0xae36b8b) (.leaf 0x64d538d490924043690d8)) (.leaf 0x2b7953d54dd)) (.fork
      (.fork (.leaf 0x136d3734d2d) (.leaf 0xbde)) (.leaf 0x43690d03ff48e2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x48f5237) (.leaf 0xb3f2cf6a8b166f59153703db4e0d3284c993244b262c6ca3f27448b8))
      (.leaf 0x3133490d239)) (.fork (.fork (.leaf 0xf67325cba7) (.leaf 0x65017d848e10d0))
      (.leaf 0x53a94e0535900d2f40a68))) (.fork (.fork (.fork (.leaf 0xd57247c8cf)
      (.leaf 0x1512490d0df3ddce0e)) (.leaf 0x2b8b5f6d7b5)) (.fork (.leaf 0x16453d14eab)
      (.leaf 0x5ee93824868b13))))))

/-- A part of `db8_67`. -/
def db8_67_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x265c995) (.leaf 0x54412d92f38a66))
      (.leaf 0x2a0f3d64f39)) (.fork (.fork (.leaf 0x53c49b5) (.leaf 0x2b8c4354b312c24a2d))
      (.leaf 0x2a116fe5be1))) (.fork (.fork (.fork (.leaf 0x56f55bb)
      (.leaf 0xc4cefcfb93d93f2eecb2e2c98b1b)) (.leaf 0xae5d37b)) (.fork (.fork
      (.leaf 0x15cb2fccbdf) (.leaf 0x172d51892412fa0b27238c8b9)) (.leaf 0xc923220bbd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a80e9e) (.leaf 0xc4cefcfadd56623dd8c912ef0b1b29c8131))
      (.leaf 0xb3dd0db)) (.fork (.fork (.leaf 0x5724a77)
      (.leaf 0xb9757da5f194f7537545951593903adce03244c8e3)) (.leaf 0xbf22fa0a2d))) (.fork (.fork
      (.fork (.leaf 0x15c7) (.leaf 0x643990c572d0152fb8bec)) (.leaf 0x1921593d5cb)) (.fork (.fork
      (.leaf 0x17b93784d4b) (.leaf 0x17d3)) (.leaf 0x2cf6b3b1385))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2fccbef)
      (.leaf 0xbf3efbfb392a24a8514dc48490d4434900a3dd8e0d3768c912c909d3271c9bf))
      (.leaf 0x1505435500b)) (.fork (.fork (.leaf 0x2fc127249bf) (.leaf
      (words [0x729a8a6726cc9a8, 0x8e033794c822f50b, 0x3010be3ddcf443d0, 0x485121248210d94,
      0xb725ee94d24e6d37, 0xb3cab96ae52]))) (.leaf 0x56e94524ba91823ac8919))) (.fork (.fork (.fork
      (.leaf 0xa896a23) (.leaf 0x2cf24e6d384383cde53730d1b2e70a3426f49ac26508cd23088b8))
      (.leaf 0x2a0d53d54d7)) (.fork (.fork (.leaf 0x10bd37b4d1b) (.leaf 0x5188a2b))
      (.leaf 0xbf3ae66490ce0e)))) (.fork (.fork (.fork (.fork (.leaf 0x467119a4661196)
      (.leaf 0x9ac2688998)) (.leaf 0xb37d21f)) (.fork (.fork (.leaf 0x2fbf2cbcb25)
      (.leaf 0x15ca5188d51)) (.leaf 0x3790dda3740d19))) (.fork (.fork (.fork (.leaf 0xbe524548c5)
      (.leaf 0x2a0c596d37d4b8d0c14054f382c70aff29cc9b526608b9)) (.leaf 0x19215ee572d)) (.fork
      (.leaf 0x11673a5ce8d) (.leaf 0x14ea4e0921a3d289af)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x29dca71) (.leaf 0x491923c)) (.leaf 0x2fc13da4f5f)) (.fork (.fork
      (.leaf 0x191d2694923)
      (.leaf 0xb3cace8b38ab8aae12a2c4e6d0d93ddce033740b2f27249bd26b09a226788bb))
      (.leaf 0x2e61b3e6cdb))) (.fork (.fork (.fork (.leaf 0x5f6d7d9) (.leaf 0x5f217c65f117c0))
      (.leaf 0x17c553d5455)) (.fork (.fork (.leaf 0x2a0331ecc67) (.leaf 0xbf02e5d28d49d3233c8c5))
      (.leaf 0xadf2b72483cdd62c1899e)))) (.fork (.fork (.fork (.fork (.leaf 0x3ddcf73)
      (.leaf 0xc4cee66b990b3b2c749c7)) (.leaf 0x163f481d17b)) (.fork (.fork (.leaf 0x2a012c44afd)
      (.leaf 0xb9755cb380c912)) (.leaf 0x192a5f0938a42e8b1b))) (.fork (.fork (.fork
      (.leaf 0xae1c12f) (.leaf 0xb99d23d4304b1b26d48b9)) (.leaf 0x2b8959bd645)) (.fork
      (.leaf 0x8c6ce05) (.leaf 0x3b08d5a2fc8922))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x356cd57) (.leaf 0x3133bf3ee604918e082eeca2b271c8c3)) (.leaf 0xa8250bd)) (.fork
      (.fork (.leaf 0xf692cc4a41) (.leaf
      (words [0xbd26ac99e23848bb, 0x8c842f50bd229a89, 0xe5921b436d0c042f, 0x564a951353714d34,
      0xb99ae64b962ce]))) (.leaf 0x164e53989ad))) (.fork (.fork (.fork (.leaf 0x2e5cb96ae58b95ae54)
      (.leaf 0xbf1539b49092402c909bc)) (.leaf 0x2cf954454e9)) (.fork (.fork (.leaf 0x14df375cd37)
      (.leaf 0x1246)) (.leaf 0x151654312d92f50a6c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e193844e09380) (.leaf 0x3133bf22e58571123d3db4e0e3828c993244bbc2ce4b1d29cc9b3))
      (.leaf 0x16454de52e1)) (.fork (.fork (.leaf 0x1207319cbbd) (.leaf
      (words [0xe82ce4b262c6ca71, 0xce0d3768c912fb8b, 0xdc136e45c50d1406, 0xb56ed4ff517d4494,
      0xa2c5f6d7c559bd5c, 0x8ecfcb3cab94ae3a, 0xb9]))) (.leaf 0xb36ab72a8290bb3208b1a))) (.fork
      (.fork (.fork (.leaf 0x3d149a3) (.leaf 0xe0837f8b9c28d08cc)) (.leaf 0x2fc55f757d3)) (.fork
      (.leaf 0x17db3daceb7) (.leaf 0x646190e4094bee))))))

/-- A part of `db8_67`. -/
def db8_67_33 : Bank ℕ :=
  .fork db8_67_31 db8_67_32

/-- A part of `db8_67`. -/
def db8_67_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913) (.leaf 0x2fbe48e4dfe2cb89c6))
      (.leaf 0x97acf6d)) (.fork (.fork (.leaf 0x5184923) (.leaf 0x2b692c44a2d26b89ac23148b9))
      (.leaf 0x2e5d6515931))) (.fork (.fork (.fork (.leaf 0x53fd4fd) (.leaf 0x193e48d90ce))
      (.leaf 0x2a1b4e6d373)) (.fork (.fork (.leaf 0x14f7321cbd5) (.leaf 0x5f6546249008e0))
      (.leaf 0xb3e2b90a8a10df3280b38)))) (.fork (.fork (.fork (.fork (.leaf 0x383ce09)
      (.leaf 0x1674383ca76)) (.leaf 0xae550df)) (.fork (.fork (.leaf 0x14ff2c9ca69)
      (.leaf 0x2e5d5f65390380c915)) (.leaf 0x247091223808bb))) (.fork (.fork (.fork
      (.leaf 0x5374131) (.leaf 0x995230c8b9)) (.leaf 0x17e159e55bb)) (.fork (.fork
      (.leaf 0x5db4d4f) (.leaf 0x17c4)) (.leaf 0xae4ab884ddcc702c209a0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f78bdc2f68bd8) (.leaf 0xbf22e58adfaa16542523d3a54e0e3244b302c749c7))
      (.leaf 0x538d00d)) (.fork (.fork (.leaf 0x2cf127249ab) (.leaf 0x5384bd42f48b07299ca2b))
      (.leaf 0x101440288e1))) (.fork (.fork (.fork (.leaf 0x2a10a83aa0ca82aa08)
      (.leaf 0x3133bf3efc1b93d93f596d4f04e34d2d2c98b1b28dc9bd24708b8)) (.leaf 0x2a0353ad4d7))
      (.fork (.fork (.leaf 0xf5d37d4d0f) (.leaf 0x14622c708b9)) (.leaf 0xbf02e5848f4e002cc09c8))))
      (.fork (.fork (.fork (.fork (.leaf 0x436d0d9) (.leaf 0x2e61ae5ab94ae3ab73))
      (.leaf 0xade5213)) (.fork (.fork (.leaf 0x2cef2cbcb11) (.leaf
      (words [0xee2fb0b2426f4996, 0x4fff3db4ea93244b, 0xbd52ed4b8d0cf409, 0xf59a55cb4e553704,
      0xa8b19415f7166]))) (.leaf 0x26a89a026588e123108ba))) (.fork (.fork (.fork
      (.leaf 0xb2726fc8bb) (.leaf 0xb3f17db5f3566f59a56454db92ed4b8523d43450c13ff4f6d3814b24))
      (.leaf 0x2e5959c565d)) (.fork (.leaf 0x2cff383cde7) (.leaf 0x578093f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2900a3e) (.leaf 0x3240c86)) (.leaf 0x2cf33db4f4d))
      (.fork (.fork (.leaf 0x17cf26fc915) (.leaf 0xca128ac8c3)) (.leaf 0x2e5dae36b79))) (.fork
      (.fork (.fork (.leaf 0x5efd7b9) (.leaf 0x57015be56f15ba)) (.leaf 0x17a7535d455)) (.fork
      (.fork (.leaf 0x191731bcbed) (.leaf 0xb976cdaa88d7d94344bee274c9b526b09a023848ba))
      (.leaf 0x2a18a8392053740998)))) (.fork (.fork (.fork (.fork (.leaf 0x3d7cf5d)
      (.leaf 0xc4cd24348210df3834bbb2ce8a2d271c131)) (.leaf 0x14d7481d171)) (.fork (.fork
      (.leaf 0x647cb11) (.leaf 0x2fc1a88aa1c540d4dd432ce033790d3d3238b26))
      (.leaf 0x19165eb93764838b07))) (.fork (.fork (.fork (.leaf 0x2a0b)
      (.leaf 0xbf3ae6643550c12cec9b523148b9)) (.leaf 0x2b795975645)) (.fork (.leaf 0x7b8ce05)
      (.leaf 0x23808cc23088b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x350cd41)
      (.leaf 0x3133b98ee5dadd524649110df43050153dd8bbb29c88c522e4131)) (.leaf 0x5eb501d)) (.fork
      (.fork (.leaf 0xdf52c94a35) (.leaf 0x2b82ae02b7a5ed17b22c949a124548bb))
      (.leaf 0x59294e24de92123d0899f))) (.fork (.fork (.fork (.leaf 0x2ceab3a2ce6b392ce2)
      (.leaf 0xc4cd65b4e34d2d2c6ca3726f49b5)) (.leaf 0x2b8754354dd)) (.fork (.fork
      (.leaf 0x145f355cd39) (.leaf 0xe0d)) (.leaf 0x4901236459cbba)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4bb12ea) (.leaf 0xb986b94ae42b8eaddab705f8d4f551653914054e0d3790dd03544d47))
      (.leaf 0x14dd4ddd2d9)) (.fork (.fork (.leaf 0x4304c87) (.leaf 0x490cf73328cbbb))
      (.leaf 0x17ba5ec17a64074be4))) (.fork (.fork (.fork (.leaf 0x3adc919) (.leaf 0x3568d50))
      (.leaf 0x2cf75f8d7b9)) (.fork (.leaf 0x17b53d0ceb7) (.leaf 0x5f892424368b3b))))))

/-- A part of `db8_67`. -/
def db8_67_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c9a1) (.leaf 0xa871371))
      (.leaf 0x2a2f3ddcf3b)) (.fork (.fork (.leaf 0x59149a5) (.leaf 0xdf528d48cd))
      (.leaf 0x2b93a8ae9f9))) (.fork (.fork (.fork (.leaf 0x597565b) (.leaf 0x15132ea4b39299c8c5))
      (.leaf 0xb97538f)) (.fork (.fork (.leaf 0x165131e4bd9)
      (.leaf 0x2fc0b986e5d5f650c73dd0bee23848bb)) (.leaf 0x139a4e41167)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ce8f383cd8f34) (.leaf 0xae5ab94ae3aa20a7e5642590136d31c4bd929cc99f26588bb))
      (.leaf 0x2fbf433d0c5)) (.fork (.fork (.leaf 0x16512c44a71) (.leaf 0x192a4e290ba))
      (.leaf 0x3af0eb23a50e8a3a00a41))) (.fork (.fork (.fork (.leaf 0x1667)
      (.leaf 0x3dccca32ceca2b)) (.leaf 0x193f59bd5c5)) (.fork (.leaf 0x632cd5b)
      (.leaf 0x2e5eb95138f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3224c87)
      (.leaf 0xf4e3d10f3a)) (.leaf 0x5935015)) (.fork (.fork (.leaf 0xbcf299ca2b) (.leaf
      (words [0x83b00d56321cbdf, 0x563e537537848292, 0x3017b95ec17a759e, 0xc63c98e863518ca6,
      0x91e647191064318f, 0x61eb065399426499, 0x9c825b8914218080, 0xb3f6a22a846a0e])))
      (.leaf 0x15d651b8935))) (.fork (.fork (.fork (.leaf 0xade6b73) (.leaf
      (words [0x1b29c8a3726d48cc, 0x90c43d64df534b4b, 0xe5939443410ce431, 0x3bf12fc2b95165b4,
      0x313]))) (.leaf 0x2a2d544d4d3)) (.fork (.fork (.leaf 0x48f4e03) (.leaf 0x1015))
      (.leaf 0x3820dfe34bcb9c28d08cc)))) (.fork (.fork (.fork (.fork (.leaf 0x485520f)
      (.leaf 0xbf110de3dd8c91)) (.leaf 0xb995247)) (.fork (.fork (.leaf 0xdcd3194b9d)
      (.leaf 0xb97192a57290153adcd50)) (.leaf 0x48792144828ff5))) (.fork (.fork (.fork
      (.leaf 0xc7b26ac8c5) (.leaf 0x19175ec14e4517537845c500d)) (.leaf 0x2a2b5f8d7a7)) (.fork
      (.leaf 0x12e13aa4e95) (.leaf 0x54492423dc89d3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c74b1b) (.leaf 0x3133bf3ee61b9653974e3138a4900f763dc8e953834d2d3244bbc2c9c8bb))
      (.leaf 0x12eb406cffd)) (.fork (.fork (.leaf 0x2a0d26d4997) (.leaf
      (words [0x9a26608e323308b9, 0xa6a29a09aa26809, 0x760dce321cbd829b, 0x43db0f6a380cdf53,
      0xa21a85538b4e1938, 0xbf12ce0b37a]))) (.leaf 0x3131bf1efc5))) (.fork (.fork (.fork
      (.leaf 0x6465917) (.leaf 0xa86aa18a85aa14)) (.leaf 0x1913534d45d)) (.fork (.fork
      (.leaf 0x2b913284c6f) (.leaf 0x5188f4d26d48e323108ba)) (.leaf 0xadfab744854dd82c209a0))))
      (.fork (.fork (.fork (.fork (.leaf 0x4055013)
      (.leaf 0x2a2ea8b2a22a870f6d3d38f4c3284c992cecaff26608bb)) (.leaf 0x6a45197)) (.fork (.fork
      (.leaf 0x2a2b2cecaff) (.leaf 0xb9750d5)) (.leaf 0x193a5f4939a4328b25))) (.fork (.fork (.fork
      (.leaf 0x2e5f) (.leaf 0x10ca3adcb1b26d48b9)) (.leaf 0x2cdb598564f)) (.fork
      (.leaf 0x2b7337acdd7) (.leaf 0x138c42f0f5437b0c842c709b4))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x376cdd9) (.leaf 0xa862a0e5e9936e4db0dd02bf4998)) (.leaf 0xa8b50df)) (.fork
      (.fork (.leaf 0x5144a69) (.leaf 0x2fc4b36ab72383cc8729a89bd23848b9))
      (.leaf 0x166653f93963d789bd))) (.fork (.fork (.fork (.leaf 0xb99ee65) (.leaf 0x13904e3138a))
      (.leaf 0x3133544d509)) (.fork (.fork (.leaf 0x15c13544d47) (.leaf 0x10cb))
      (.leaf 0x17e05f592ed2f88912)))) (.fork (.fork (.fork (.fork (.leaf 0x4e693984e59394)
      (.leaf 0xc4cefcfa834f763244b392c98a3f)) (.leaf 0x172d4bd52eb)) (.fork (.fork
      (.leaf 0x4e3cc87) (.leaf 0xc4c6fc4bf0ae66b992e593264b2f28fc8bb))
      (.leaf 0xb39ab7ea8590c53238b26))) (.fork (.fork (.fork (.leaf 0x10c726fc8e3)
      (.leaf 0xb9710ca2c6c8b9)) (.leaf 0x1bf964b58ad)) (.fork (.leaf 0x191b3d0cec1)
      (.leaf 0x2b84a8710d3))))))

/-- A part of `db8_67`. -/
def db8_67_36 : Bank ℕ :=
  .fork db8_67_34 db8_67_35

/-- A part of `db8_67`. -/
def db8_67_37 : Bank ℕ :=
  .fork db8_67_33 db8_67_36

/-- A part of `db8_67`. -/
def db8_67_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x233c8cd) (.leaf 0x2a14482cdcc2bf0994))
      (.leaf 0x9144f39)) (.fork (.fork (.leaf 0x5144913)
      (.leaf 0xbf3efbfb3f9513534d0cb380cde427249bf26a88e323108ba)) (.leaf 0x2cf96525921))) (.fork
      (.fork (.fork (.leaf 0x53ad4e9) (.leaf 0xb97138e3ddcc87)) (.leaf 0x19354e552f5)) (.fork
      (.fork (.leaf 0x14e931e4bcf) (.leaf 0x53d0f713244b272c68a2c26c88ba))
      (.leaf 0xb3fab96a8b90d9)))) (.fork (.fork (.fork (.fork (.leaf 0x3814e01)
      (.leaf 0xc4cefcfb36eb753dd8e953834c912ef0131)) (.leaf 0xae2d0d5)) (.fork (.fork
      (.leaf 0x14eb2c4ca69) (.leaf 0x9182450912)) (.leaf 0x167e54592463dd89d3))) (.fork (.fork
      (.fork (.leaf 0x145b) (.leaf 0x2e66b990b392c6c8b9)) (.leaf 0x17cd59955bb)) (.fork (.fork
      (.leaf 0x16753814d47) (.leaf 0xf6d)) (.leaf 0xa8baa244dbc99a))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ef4bbb) (.leaf
      (words [0xd126d48c222e0131, 0x4d113244b252c6c9, 0xdd6a1c54250c53db, 0x1b976ceaae52b8ea,
      0xbf3efc]))) (.leaf 0x536500d)) (.fork (.fork (.leaf 0x2b93274c9a1) (.leaf
      (words [0xa2265891323808cc, 0xbd22c44b09299c9, 0x740c8c321cc7b2f5, 0x2432cf6c3da8e033,
      0xb99aa2c5ee921]))) (.leaf 0xd4234e0d2e34408cd))) (.fork (.fork (.fork (.leaf 0x650593f)
      (.leaf 0x59e55be4e3517934f4d2d2f7cbd12ef0a4128dca2b248c8e223148bb)) (.leaf 0x29f953754d3))
      (.fork (.fork (.leaf 0xea134e4d11) (.leaf 0x59714623ce48b9)) (.leaf 0xbf0ae5a48e4e02))))
      (.fork (.fork (.fork (.fork (.leaf 0x43450cf) (.leaf 0x3133bf3ea2c3dd8e953244b1b))
      (.leaf 0x2a294905205)) (.fork (.fork (.leaf 0x2b932cecb09) (.leaf 0x194e6531948))
      (.leaf 0x19485f812404360b3b))) (.fork (.fork (.fork (.leaf 0xb1326ac8bb)
      (.leaf 0xbf3d669512d0153aacd0f3244bce2c90a66)) (.leaf 0x2cf959fd64f)) (.fork
      (.leaf 0x2cf33814de5) (.leaf 0x15ba4ba91823ac8919)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x274c9d1) (.leaf 0x2e67b9750c1)) (.leaf 0x2ce13d64f4f)) (.fork (.fork
      (.leaf 0x17bb26ac915) (.leaf 0x537100b2f3cb0929a4a2d)) (.leaf 0x2cebadeeb69))) (.fork (.fork
      (.fork (.leaf 0x5ed57af) (.leaf 0x53e14f653d14f0)) (.leaf 0x164f53ad449)) (.fork (.fork
      (.leaf 0x17d33244be7) (.leaf 0x2e605f65462)) (.leaf 0x193664b118d355891e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d3cf4b) (.leaf 0xb98cb392c6c8b9)) (.leaf 0x1383486d167)) (.fork
      (.fork (.leaf 0x5f04b1d) (.leaf 0xb96192a436d0c042f8c842c708e1233c8bb))
      (.leaf 0x190c5e9136c4810afd))) (.fork (.fork (.fork (.leaf 0x1937) (.leaf 0x13804dd936c))
      (.leaf 0x2b695945647)) (.fork (.leaf 0x194d3834d59)
      (.leaf 0x17da5f197b25ea17945e297805db17625d617445ce9456))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x34e4d37) (.leaf 0x16702f68a72)) (.leaf 0x172d409501b)) (.fork (.fork
      (.leaf 0xd0f28fca35) (.leaf
      (words [0x603b00e03356cc87, 0x98e85f915c854514, 0x4b991a64418fc63c, 0xc9d725f4923194d6,
      0xae52a2]))) (.leaf 0x58f14d44db12043cd099b))) (.fork (.fork (.fork (.leaf 0xb376cdb)
      (.leaf 0xc4cd65b4e34d3634b4b1b28dc9b5)) (.leaf 0x2b7f53f54dd)) (.fork (.fork
      (.leaf 0x1383378cd2f) (.leaf 0x15c3)) (.leaf 0x10de4350fff)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491d241) (.leaf 0x31333264b3928dc9c7)) (.leaf 0x145f4bdd2d9)) (.fork (.fork
      (.leaf 0x402cbd5) (.leaf 0xbf12fc2b972e595f155c056f938c432901537b4bec2ee8b2f29cca3f))
      (.leaf 0x17b85eb97a4406cbe2))) (.fork (.fork (.fork (.leaf 0xded26d48cf)
      (.leaf 0x64e97d24e690ca)) (.leaf 0x2ce55f357b9)) (.fork (.leaf 0x5e2ceb7)
      (.leaf 0x5f393964318b27))))))

/-- A part of `db8_67`. -/
def db8_67_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26909a2268099e)
      (.leaf 0x5f812ed2f88912)) (.leaf 0x2a233db4f39)) (.fork (.fork (.leaf 0x5724923)
      (.leaf 0x2fc9b9757e3596d4f749090d942ecfff37b4d19321cb312c688b9)) (.leaf 0x2b77a8269f9)))
      (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf 0x14fc34d8a66))
      (.leaf 0x2ceb4e6d387)) (.fork (.fork (.leaf 0x163f319cbdb) (.leaf 0x5cb54624904be8238c8b9))
      (.leaf 0x4e5938c4594d2e)))) (.fork (.fork (.fork (.fork (.leaf 0x3ae4eb7)
      (.leaf 0xa702998a3e)) (.leaf 0x2e5d43550c1)) (.fork (.fork (.leaf 0x16472c1ca71)
      (.leaf 0x91e24508e2)) (.leaf 0xd543528d2c3460a37))) (.fork (.fork (.fork (.leaf 0x591412f)
      (.leaf 0x2fceb99994843690d8)) (.leaf 0x193559955c5)) (.fork (.fork (.leaf 0x17db380cd51)
      (.leaf 0x15c5)) (.leaf 0xb99ae5c4e2cc88))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x321cc83) (.leaf 0x405100a)) (.leaf 0x5905015)) (.fork (.fork (.leaf 0xb9d28d4a2b)
      (.leaf 0x17ba4e0921a)) (.leaf 0x57214603b0091f))) (.fork (.fork (.fork (.leaf 0xa8bea2d)
      (.leaf 0xbf06e5db93ea22a8714fd53dd4d2402ce03321cb26)) (.leaf 0x2a1d54254d3)) (.fork (.fork
      (.leaf 0x484cddb) (.leaf 0x64b17d85160d472f90be2)) (.leaf 0x3820dfe34b4b9c28d08cc)))) (.fork
      (.fork (.fork (.fork (.leaf 0x482d205) (.leaf 0x59bcc972ee8a3f271c8bb))
      (.leaf 0x2cff491d21f)) (.fork (.fork (.leaf 0x31332cecb31) (.leaf 0x2e5a64a8c86))
      (.leaf 0x3d38f443ce8e81))) (.fork (.fork (.fork (.leaf 0xc67265c8c5)
      (.leaf 0xb9710c13ae4b1b26d48b9)) (.leaf 0x2a175f3d7a7)) (.fork (.leaf 0x117b3aace8d)
      (.leaf 0x53f93963d789bf)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c20b06)
      (.leaf 0xbf3ee59b3aab75437d0c53244b1d274c9c726cc131)) (.leaf 0x11653ff4ff3)) (.fork (.fork
      (.leaf 0x192d26d491f) (.leaf 0xa7e4b112c1cafd)) (.leaf 0x2fc9b986e4d))) (.fork (.fork (.fork
      (.leaf 0x643d90d) (.leaf 0x64c192e64b192a)) (.leaf 0x17c953e5459)) (.fork (.fork
      (.leaf 0x2b6931e4c6f) (.leaf 0x17d95188f42)) (.leaf 0x2b80add921137689a2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4035007) (.leaf 0x3133bf3ee66adcaa0d596964f490d0df3db4e0d3244bbb))
      (.leaf 0x172d4635183)) (.fork (.fork (.leaf 0x2a152c94afd)
      (.leaf 0xb99ae6464d592d59e55c5544d4f55189460)) (.leaf 0x192c5f1138c42f0b1d))) (.fork (.fork
      (.fork (.leaf 0x2ce7) (.leaf 0x490d0c13adcb1b26d48b9)) (.leaf 0x2b8759bd647)) (.fork
      (.leaf 0x2a25380cdd1) (.leaf 0x4dd920e3cf8dd631b8b062678131))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x374cdd1) (.leaf 0x9ae269099a)) (.leaf 0xa8750cf)) (.fork (.fork
      (.leaf 0x402ca6d) (.leaf
      (words [0xd42f48a6a24548e1, 0xe03356cc872f90b, 0x3d14dc534cf6a3b0, 0xc63c98e85f3d7a65,
      0xb9758f]))) (.leaf 0x165c53d138c3d509b3))) (.fork (.fork (.fork (.leaf 0x2e66b992e62b982e5e)
      (.leaf 0x53f94f434e0a68)) (.leaf 0x2e63544d4f5)) (.fork (.fork (.leaf 0x14fd37d4d37)
      (.leaf 0x1241)) (.leaf 0x167e59d12e32f78a76)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e4138e4e3138a) (.leaf 0x17b85eb8be2)) (.leaf 0x164f4e0d2e1)) (.fork (.fork
      (.leaf 0x1237325cbbb) (.leaf 0xb9717db5f155bb51892d745ed0d134b0c912fa0be22e70b1b29c49c7))
      (.leaf 0x2ce0ade2a1042f4c88))) (.fork (.fork (.fork (.leaf 0x101b244c8e1)
      (.leaf 0x2e61b9750ce383cc872fc89bf26d48b9)) (.leaf 0x1a79644d8a3)) (.fork (.leaf 0x63a4ec3)
      (.leaf 0x2cdaadc90c13208b1a))))))

/-- A part of `db8_67`. -/
def db8_67_40 : Bank ℕ :=
  .fork db8_67_38 db8_67_39

/-- A part of `db8_67`. -/
def db8_67_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d) (.leaf 0x2e62490ce0a2ce89d2))
      (.leaf 0x9d74f77)) (.fork (.fork (.leaf 0x537499f) (.leaf
      (words [0x3528b49af26a08b9, 0xcc652ee8b312bf4a, 0xd28f48380cde0350, 0xa4860fff3d98f593,
      0x4dd515144b4db121, 0x117c058f551053dd, 0xae42b86ada57d85f, 0x2e5d])))
      (.leaf 0x2fc96525935))) (.fork (.fork (.fork (.leaf 0x544d511)
      (.leaf 0xbf059404e5923843410c6)) (.leaf 0x2b7d4e55377)) (.fork (.fork (.leaf 0x15bb2f8cbd9)
      (.leaf 0x2e5d59153804b8cde4)) (.leaf 0xc923220bbb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a08e80) (.leaf 0x31333264b31)) (.leaf 0xb38d0cb)) (.fork (.fork (.leaf 0x56fca77)
      (.leaf 0x17e249090da)) (.leaf 0x2fb8be42ef0a2b))) (.fork (.fork (.fork (.leaf 0x14fb)
      (.leaf 0x19415f655114bd52ea4b65236463ceb23264bee2fb0bd928b4919)) (.leaf 0x191959155cb))
      (.fork (.fork (.leaf 0x17af375cd4b) (.leaf 0xd41)) (.leaf 0xae5ab8c4df49a4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f94be3) (.leaf 0x2b69a7dcb07)) (.leaf 0x14f142ed00b)) (.fork
      (.fork (.leaf 0x2e5927249b5) (.leaf 0x17db56fce0f)) (.leaf 0x56f94563ad8913))) (.fork (.fork
      (.fork (.leaf 0xa866a17) (.leaf 0x2cf2ae294d34b64fff383cd3d34b4d1b2e70a3426b08cd23088b8))
      (.leaf 0x2a0f53d54d3)) (.fork (.fork (.leaf 0x101b352cd19) (.leaf 0x59110152f6cb0729c4a2b))
      (.leaf 0xbf3ae664904e0e)))) (.fork (.fork (.fork (.fork (.leaf 0x45c116e)
      (.leaf 0xb272c748bb)) (.leaf 0x2b91490520f)) (.fork (.fork (.leaf 0x2e4f2c9cb1d)
      (.leaf 0xb97194849190ce271c8b9)) (.leaf 0x26a89a026588e323108ba))) (.fork (.fork (.fork
      (.leaf 0xb3b274c8bb)
      (.leaf 0xae52b8e5f3566959115bd4db92e1430501d4054ffd3814d472fa0be22c90919))
      (.leaf 0x2fcf59fd66b)) (.fork (.leaf 0xff33a2ce81) (.leaf 0x163c4db12043cd0997)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a67) (.leaf 0xffd3a54d2d))
      (.leaf 0x2cff3ddcf4f)) (.fork (.fork (.leaf 0x190f265c91f) (.leaf
      (words [0xb326b0996238c8b9, 0xcdd03230b3b28b49, 0x8490d9432cf77380, 0xc59294e24e6d37a4,
      0xbf12e66b3caa2]))) (.leaf 0x2fc1ae26b7f))) (.fork (.fork (.fork (.leaf 0x17d25f417ce5f317ca)
      (.leaf 0x166a59a1664)) (.leaf 0x17b15375459)) (.fork (.fork (.leaf 0x19493284bed)
      (.leaf 0x2e5d325ca73274c8b9)) (.leaf 0x2a1aa841207374899a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3db4f67) (.leaf 0xadcea29a88aa1ca83564c5929642590138a3db4ca13264ba929cca3f2744998))
      (.leaf 0x1511490516f)) (.fork (.fork (.leaf 0x651cb39) (.leaf 0xb974e0324488bb))
      (.leaf 0x19205ee13804860b11))) (.fork (.fork (.fork (.leaf 0xadac131) (.leaf 0x3b00eb6))
      (.leaf 0x2b7d59a5645)) (.fork (.leaf 0x8154e0f) (.leaf 0x4030d3c2f50a6c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0x2a2c58f12043db4f392660995))
      (.leaf 0x6455027)) (.fork (.fork (.leaf 0xf532c6ca3f) (.leaf
      (words [0xbd26bc9a823848cc, 0xcbd82c9ca72299c9, 0x34d2183d20e03321, 0xdadcab6964a96505,
      0x2e5]))) (.leaf 0x59194de4dd920e3cf89a5))) (.fork (.fork (.fork (.leaf 0x2cfeb3f2cfab3e2cf6)
      (.leaf 0x3131596d24248dcf673d64b1b26d48b9)) (.leaf 0x2b97544d4dd)) (.fork (.fork
      (.leaf 0x525cd3d) (.leaf 0x123d)) (.leaf 0x151254212d72f40a68)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4df137a4de1376)
      (.leaf 0x3133a8b2a28a872a0ea82166f4e44f733db4e0d3744bba2c749d3271c8b9)) (.leaf 0x54152d7))
      (.fork (.fork (.leaf 0x11712f44bbd) (.leaf 0xd573528d2c247c8e1))
      (.leaf 0x192664719124094bf2))) (.fork (.fork (.fork (.leaf 0x3ce499b)
      (.leaf 0x59914fc4e50f5c)) (.leaf 0x2e5d5f557c5)) (.fork (.leaf 0x17c73d64eb7)
      (.leaf 0x164e5911015))))))

/-- A part of `db8_67`. -/
def db8_67_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab) (.leaf 0x2e604e34c822c689b2))
      (.leaf 0x2b813d8cf43)) (.fork (.fork (.leaf 0x598c9bd) (.leaf
      (words [0xd8271c91323088b8, 0x4d4634f4be22f68b, 0xddceb7380cddb353, 0x4e6d21c436500b3,
      0xb80ade97cf59955c, 0x2b8aae12]))) (.leaf 0x2e63a8aea0d))) (.fork (.fork (.fork
      (.leaf 0x59d566f) (.leaf 0xc4cefcf64fd38a3d9cbbb2cb8b26)) (.leaf 0xbf0d39b)) (.fork (.fork
      (.leaf 0x166f325cbd9) (.leaf 0xb98d7d95188b1d)) (.leaf 0x14fe53d117134e0a68)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3cecf37)
      (.leaf 0xc4cefcfadd53914918e083210bbb2c6ca2b271c9a826909a22678994)) (.leaf 0x12d745bd165))
      (.fork (.fork (.leaf 0x16652c94a71) (.leaf 0x2e5d4350e03)) (.leaf 0x51894584030a69))) (.fork
      (.fork (.fork (.leaf 0x17b7) (.leaf 0x2cf2b392a2ca8893954e010cf3ffcf6d3d30c912c909bd2660996))
      (.leaf 0x29f9591563d)) (.fork (.leaf 0x1913374cd5b) (.leaf 0xbf32fc24e54c90))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x324cc8f) (.leaf 0xf4c3d08f38)) (.leaf 0x595d015)) (.fork
      (.fork (.leaf 0xc6f2c1ca2b) (.leaf
      (words [0xe22f50a6a26cc913, 0xce03356cc872f90b, 0x3650c03ddcf593b0, 0xc5f3d4f753754594,
      0xb976cf2a88aa1]))) (.leaf 0x15fe525895d))) (.fork (.fork (.fork (.leaf 0xae0eb7d)
      (.leaf 0x2fce5448f773d64e0e)) (.leaf 0x2b7153dd4dd)) (.fork (.fork (.leaf 0x12eb352cd2d)
      (.leaf 0xbd5)) (.leaf 0xf763db0e95)))) (.fork (.fork (.fork (.fork (.leaf 0x487d219)
      (.leaf 0xc4cefc4b99ae64b96523d43690ca4320f6d3d78e0a3800b2f2c6c8c2)) (.leaf 0xbf1d247)) (.fork
      (.fork (.leaf 0xe8d2ef4ba9) (.leaf 0xbf16e6464a90d5)) (.leaf 0x4e013764db0fff))) (.fork
      (.fork (.fork (.leaf 0xca3274c8c5) (.leaf 0x65217e049010d8)) (.leaf 0x2b7d5f357af)) (.fork
      (.leaf 0x144b3aacea1) (.leaf 0x5708a75)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cc4b2f) (.leaf 0x13944e28d2c)) (.leaf 0x138b42ecffd)) (.fork (.fork
      (.leaf 0x2a2b274c997) (.leaf 0xb36ab7243010be3208b1a)) (.leaf 0x29c0a6628f88bb))) (.fork
      (.fork (.fork (.leaf 0x6475919) (.leaf 0xb3aace8b392ce2)) (.leaf 0x19195375461)) (.fork
      (.fork (.leaf 0x2cf93284c79) (.leaf 0x51890d02c688b9)) (.leaf 0x2ceab38121b37989ae)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4099024) (.leaf 0x2b7ea834c912c98b1b)) (.leaf 0x6fe51a1))
      (.fork (.fork (.leaf 0x2b732c6cb07) (.leaf 0xa6c29a0a66)) (.leaf 0x193e5f592364338b2f)))
      (.fork (.fork (.fork (.leaf 0xa2d23148bb) (.leaf 0xa8b17db5e8936f4bb4998))
      (.leaf 0x2ce559a564f)) (.fork (.leaf 0x2b8b3814ddb) (.leaf 0x12384340f683800c982cc09c8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3794de1)
      (.leaf 0x3133b98ee58b36eb94ae3ab754054f6d3a54e0d3284c9129c09d12650131)) (.leaf 0xaddd0c1))
      (.fork (.fork (.leaf 0x14d32bfca67)
      (.leaf 0x2e5dadcaa1664a97ba5349208380cde0321cbd42f48b2729a89bd26588e1))
      (.leaf 0x167054212383da09c7))) (.fork (.fork (.fork (.leaf 0xbf0efc1)
      (.leaf 0xbf3ee66b99192b5f1566e3244b1b)) (.leaf 0x17af59155bd)) (.fork (.fork
      (.leaf 0x5824d43) (.leaf 0x10c0)) (.leaf 0x194e65112f52fc8922)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5129448) (.leaf
      (words [0xd126a099823088b8, 0x4e0d3790c842c709, 0x3613914dc10c13db, 0x4ae3aa2ca8316405,
      0x2e63b372b9]))) (.leaf 0x17b94e052eb)) (.fork (.fork (.leaf 0x14592fa4bd5)
      (.leaf 0x2e5a5f11391)) (.leaf 0x2ceaae0aa1a431cc92))) (.fork (.fork (.fork (.leaf 0x482c999)
      (.leaf 0x2fcebf32e66b9916783dc8f70)) (.leaf 0x2a21650590f)) (.fork (.leaf 0x19273d3cec3)
      (.leaf 0x53f117134d8a66))))))

/-- A part of `db8_67`. -/
def db8_67_43 : Bank ℕ :=
  .fork db8_67_41 db8_67_42

/-- A part of `db8_67`. -/
def db8_67_44 : Bank ℕ :=
  .fork db8_67_40 db8_67_43

/-- A part of `db8_67`. -/
def db8_67_45 : Bank ℕ :=
  .fork db8_67_37 db8_67_44

/-- A part of `db8_67`. -/
def db8_67_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23108c2) (.leaf 0x64b118f355891e))
      (.leaf 0x194d3dd4ec1)) (.fork (.fork (.leaf 0x4df49a3) (.leaf 0x5f1d4f75151450))
      (.leaf 0x2ce564d5921))) (.fork (.fork (.fork (.leaf 0x53854df) (.leaf 0xb954c87))
      (.leaf 0x19214e052f5)) (.fork (.fork (.leaf 0x14df31bcbcf) (.leaf 0xbee2f90bbc))
      (.leaf 0xb3b2b84a8710d3)))) (.fork (.fork (.fork (.fork (.leaf 0x3814dff)
      (.leaf 0x10152f68bd8)) (.leaf 0xae150d1)) (.fork (.fork (.leaf 0x14e12c24a69)
      (.leaf 0x2e5d5f6d4f7380cc86)) (.leaf 0x167854412403dc09d3))) (.fork (.fork (.fork
      (.leaf 0xc4cb130) (.leaf 0x4e28b1b28dc9b5230c8bb)) (.leaf 0x17b9593d5bf)) (.fork (.fork
      (.leaf 0x164f3794d47) (.leaf 0x2e58)) (.leaf 0xa8baa244db499a))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2ea4ba7) (.leaf 0xb96150948f4e0e34b0c912cc09c8)) (.leaf 0x536d00b))
      (.fork (.fork (.leaf 0x2b8927249a1) (.leaf 0xb112c1cafd)) (.leaf 0xbda2f40bbc2ea08c5)))
      (.fork (.fork (.fork (.leaf 0x64c592d) (.leaf 0xbf3afccbf22fc6)) (.leaf 0x29f753754d3))
      (.fork (.fork (.leaf 0xe9734bcd11) (.leaf 0xb976a2ea7e4b1c26688b9))
      (.leaf 0xbf12e5c48dce04)))) (.fork (.fork (.fork (.fork (.leaf 0x432d0c7)
      (.leaf 0x2b94ae3ab79596d3914054e053740d47)) (.leaf 0xa86520b)) (.fork (.fork
      (.leaf 0x2b892cc4b09) (.leaf 0x17dc5f697d8)) (.leaf 0x19485f812404360b39))) (.fork (.fork
      (.fork (.leaf 0xb0926848bb) (.leaf
      (words [0x732998a3726608cd, 0xc912fb8bec2f38a, 0x55cd4a3508d18344, 0x4e111714054e8b3,
      0x5c456f55ba518946, 0x52a2c5f6d7cd572d, 0x2cfcae]))) (.leaf 0x2cf559bd64f)) (.fork
      (.leaf 0x2cdd37b4de3) (.leaf 0xbf32e64b3f2b94a8b28c49d725f4923232486f20547bb167c54510db))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27249c7) (.leaf 0x43290c0))
      (.leaf 0x2b973dd4f43)) (.fork (.fork (.leaf 0x17b52694919)
      (.leaf 0x17cf53f54dd51650cb3238be42f88b26)) (.leaf 0x2ce3ae06b69))) (.fork (.fork (.fork
      (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x53694d853594d2)) (.leaf 0x16495375449)) (.fork (.fork
      (.leaf 0x17bb31ecbe5) (.leaf 0x2e63b97564f4344f392744996)) (.leaf 0x17cc5f091853528912))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d34f49) (.leaf 0xc4cefcfadd4f763a54c912ef0a70))
      (.leaf 0x12f54635165)) (.fork (.fork (.leaf 0x5eb4b09) (.leaf 0x2e5d380cd51))
      (.leaf 0x57295c04058a73))) (.fork (.fork (.fork (.leaf 0x1923)
      (.leaf 0x572d3814bd52e3409d0152fb8bec)) (.leaf 0x2b69593d645)) (.fork (.leaf 0x192b37acd55)
      (.leaf 0xbf22fbe4e6cc8c2c909bc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34b8d2c)
      (.leaf 0x31332cc49c9)) (.leaf 0x167d437d015)) (.fork (.fork (.leaf 0xca12ce4a2b) (.leaf
      (words [0x629a891323808cc, 0xbe42f88bd42f48b, 0xd64e03356cd4b322, 0xc51652083db0f6a3,
      0x7e35f3d7c953d14d, 0x2e5db3f2a10a831]))) (.leaf 0x59014d84dc12083ce0997))) (.fork (.fork
      (.fork (.leaf 0xae5eb95) (.leaf 0x3133596d38d490924034b4b1b28dc9b5)) (.leaf 0x2b7153dd4e1))
      (.fork (.fork (.leaf 0x13793764d2f) (.leaf 0xa71)) (.leaf 0x43610ce3ffc8e0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x49192444909240) (.leaf 0x3133bf3ee66437cf6d3834c912ee8b1b))
      (.leaf 0x144b4b8d2d9)) (.fork (.fork (.leaf 0xf73328cba9) (.leaf 0x10df3ddce0e))
      (.leaf 0x594164658f10172f60a70))) (.fork (.fork (.fork (.leaf 0xde126a48cd)
      (.leaf 0x402ce05)) (.leaf 0x2b935f8d7b1)) (.fork (.leaf 0x164f3d34eab)
      (.leaf 0x64a938a42e8b1d))))))

/-- A part of `db8_67`. -/
def db8_67_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x266c997) (.leaf 0x59c12e32f68a72))
      (.leaf 0x2a193d8cf39)) (.fork (.fork (.leaf 0x56fc919) (.leaf 0xbf3ee5d4e28c872c688b9))
      (.leaf 0x2b6ba80e9f9))) (.fork (.fork (.fork (.leaf 0x1642590163e58f163a)
      (.leaf 0xbf06e5db93eb8aae12b7f402ce032c74a69)) (.leaf 0x2cdb4e2d381)) (.fork (.fork
      (.leaf 0x5784bdf) (.leaf 0x593c9a3)) (.leaf 0x10ca4300ff5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3adceb3) (.leaf 0x165a4e28f52)) (.leaf 0xb3f50df)) (.fork (.fork
      (.leaf 0x163f2bfca73) (.leaf
      (words [0xe42f889ac248c913, 0xe033768d5b34f4b, 0x34d2374364f773ce, 0x264d57d95e995bb5,
      0xfbfb962cf2b3a2ce, 0xbf02]))) (.leaf 0xd563530d2e3468a35))) (.fork (.fork (.fork
      (.leaf 0x15eb) (.leaf 0x2fc4bf0138a2c70a3726d48c4)) (.leaf 0x1927595d5cb)) (.fork (.fork
      (.leaf 0x17cf37dcd4d) (.leaf 0x165a)) (.leaf 0xb98ae584e2cc842c709b4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31c0c6e) (.leaf 0xc4cefcfb98acdbadd4f763a54e0d3244bbc271c131))
      (.leaf 0x1515437d00b)) (.fork (.fork (.leaf 0x313127449c7)
      (.leaf 0x2cfd6539926647967959455c5)) (.leaf 0x57214603b0091d))) (.fork (.fork (.fork
      (.leaf 0xa8b6a29) (.leaf
      (words [0xbd26b08cd23088b8, 0xcbe42f88b9c28d09, 0xff4e0f352cd3d346, 0xb4e112ed4b5d01b3,
      0xb8a59114d3516539, 0xb3ca]))) (.leaf 0x2a17540d4d3)) (.fork (.fork (.leaf 0x10c737dcd1b)
      (.leaf 0x64b1458351c915)) (.leaf 0xbf22e60491ce082ce09d0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x48292084819204)
      (.leaf 0xc4cefcfb986e5dadfaa2c48f50df3dccf6d3a54e0d3244c822ee8b392c689d3))
      (.leaf 0x2cf548f521f)) (.fork (.fork (.leaf 0x2fc92ce4b25) (.leaf 0x64d192a355091c))
      (.leaf 0x3790dda3740d1b))) (.fork (.fork (.fork (.leaf 0xbef247c8c5)
      (.leaf 0xb984f763dd0f532cecb1b)) (.leaf 0x2a095f257a7)) (.fork (.leaf 0x11713a84e8d)
      (.leaf 0x596938a3d489b5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bf8afc)
      (.leaf 0x3133b986e592c6c8b9)) (.leaf 0x2fcf3ddcf63)) (.fork (.fork (.leaf 0x192726bc923)
      (.leaf
      (words [0x872f50bd2244c8cc, 0xcdf5356cc8e3230c, 0x1650c03db0f6a380, 0x55f8d7c95ebd4f45,
      0xb99993]))) (.leaf 0x2fcfb3feceb))) (.fork (.fork (.fork (.leaf 0x5f8d7e1)
      (.leaf 0x6449910643990c)) (.leaf 0x17c953dd457)) (.fork (.fork (.leaf 0x2a293284c65)
      (.leaf 0x5f654623d08c96)) (.leaf 0x2b82ade120f37709a4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ff8ffc) (.leaf 0x3133bf3ee66ade5645490d0df3db4e0d3244bbb)) (.leaf 0x1649484517b))
      (.fork (.fork (.leaf 0x2a092c74afd) (.leaf 0xb99ae6464b567959915c5544d4f55189460))
      (.leaf 0x19305f213904300b1b))) (.fork (.fork (.fork (.leaf 0xae4c131)
      (.leaf 0xb9712433adcb1b26d48b9)) (.leaf 0x2b8b59d5645)) (.fork (.leaf 0x2a1737dcdcf)
      (.leaf 0x13724828f3a374899a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3744dcd)
      (.leaf 0x64617b04de1210)) (.leaf 0xa83d0c1)) (.fork (.fork (.leaf 0xf732ceca41)
      (.leaf 0x2fc4bf089c726f48b9)) (.leaf 0x59494ea4e0921a3d289af))) (.fork (.fork (.fork
      (.leaf 0xb976e59) (.leaf 0x596d38d4908d2d2c6ca3726d48b9)) (.leaf 0x2e5954254f5)) (.fork
      (.fork (.leaf 0x14dd3764d3d) (.leaf 0x2fcf)) (.leaf 0x167e59d12e12f78a76)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e1d381) (.leaf 0xc4cefcfb99ab72593d0da4360f6d3a5cc913208bbc2ce4b1d))
      (.leaf 0x16454ddd2e3)) (.fork (.fork (.leaf 0x121131c4bbd) (.leaf
      (words [0x392c98b1b29c4a34, 0x4c912fa0be22e70b, 0x84917b45950d1355, 0xb53fd4624ba92d74,
      0xb9717db5f155b]))) (.leaf 0xb36ab72a8290bd3208b1a))) (.fork (.fork (.fork (.leaf 0x3d349af)
      (.leaf 0x2fc0b9612373800b3b27449c8)) (.leaf 0x31335f857d5)) (.fork (.leaf 0x17dd3db4eb9)
      (.leaf 0x2cdaadc90bb3208b1a))))))

/-- A part of `db8_67`. -/
def db8_67_48 : Bank ℕ :=
  .fork db8_67_46 db8_67_47

/-- A part of `db8_67`. -/
def db8_67_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464915) (.leaf 0x2fbe48f4dfe2cb89c6))
      (.leaf 0x9c84f39)) (.fork (.fork (.leaf 0x534c997)
      (.leaf 0xbf32cfcb3c94f7491d0d942ecf773d64ded3464c883208b312c68a2d23148b9))
      (.leaf 0x2e67653d931))) (.fork (.fork (.fork (.leaf 0x542d509)
      (.leaf 0x2fc1650139648e10d04318b31)) (.leaf 0x2b734e2d377)) (.fork (.fork
      (.leaf 0x15113284bcf) (.leaf 0xbefee5d6521394431cd542c9c9bd24508b9))
      (.leaf 0x3238c842eecb9e28b08c4)))) (.fork (.fork (.fork (.fork (.leaf 0x383ce0b)
      (.leaf 0x59c0a77)) (.leaf 0xb38d0c5)) (.fork (.fork (.leaf 0x15112ce4a67)
      (.leaf 0x2e5853dd3913b04e03)) (.leaf 0x92224608bb))) (.fork (.fork (.fork (.leaf 0x14e7)
      (.leaf 0x2a22a881391437cf6d3d54f383cd0998)) (.leaf 0x191559155cb)) (.fork (.fork
      (.leaf 0x17a33744d51) (.leaf 0xf71)) (.leaf 0xae52b8a4de49a2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f7cbdb) (.leaf 0x4e5d38a431ce95)) (.leaf 0x53bd00b)) (.fork (.fork
      (.leaf 0x2e4d26f49b3) (.leaf 0x2e5d5f617cf5f254f75164f59380cd4d29a8913))
      (.leaf 0x101440288e3))) (.fork (.fork (.fork (.leaf 0xa85ea15)
      (.leaf 0x4bd518f402cffe3a088e1)) (.leaf 0x2a0953dd4d3)) (.fork (.fork (.leaf 0xffd34b4d19)
      (.leaf 0x51888b9)) (.leaf 0xbf2ae624904e0a2ce89d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x437d0db) (.leaf 0x2e61b3f2cf63834de5351cc912ce4b1d)) (.leaf 0x2b8948e5211)) (.fork
      (.fork (.leaf 0x2cf92ce4b11) (.leaf 0x2a2c5f6d36f4bb4998)) (.leaf 0x26b89a426688e1))) (.fork
      (.fork (.fork (.leaf 0xb3127248bb)
      (.leaf 0x2cfcae52b8e5f6d7cd59bd6694db92ed4b8523d43450c13ff4f6d3814b24))
      (.leaf 0x2fbf59bd665)) (.fork (.leaf 0x2e4f37dcded) (.leaf 0x5820967)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66) (.leaf 0xbf3efc5))
      (.leaf 0x2cfd3ddcf4d)) (.fork (.fork (.leaf 0x17d5271c919) (.leaf 0xc4cee66b990b3b2c749d3))
      (.leaf 0x2e63ae4eb75))) (.fork (.fork (.fork (.leaf 0x17c85f197c45f097c0)
      (.leaf 0x590964058f963c)) (.leaf 0x17ab536d459)) (.fork (.fork (.leaf 0x19393244bf3)
      (.leaf 0x2e5db3ccf4237689d126588b9)) (.leaf 0xa85aa0c481cdce2bf8996)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d8cf5f) (.leaf 0x166f48210df3db4e0d376cb392cc4a2b2308131))
      (.leaf 0x14e14845171)) (.fork (.fork (.leaf 0x64ccb25) (.leaf
      (words [0x1b3238b1b26f88b8, 0xd0bd3ddce03356cd, 0x3d94604e6d0db432, 0x4a88aa1c64b54f85,
      0xb99acf2ae2ab8]))) (.leaf 0x19165eb93764838b09))) (.fork (.fork (.fork (.leaf 0x2a1f)
      (.leaf 0x2fceb9997c54e30b1b26d48b9)) (.leaf 0x2b755975649)) (.fork (.leaf 0x8064dd1)
      (.leaf 0x28f8a3428a88b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x351cd43)
      (.leaf 0x165c3508a72)) (.leaf 0x17d9434501d)) (.fork (.fork (.leaf 0xe0b2ceca37)
      (.leaf 0xadfd7cf5ed17b2)) (.leaf 0x59294e24de92123d089a1))) (.fork (.fork (.fork
      (.leaf 0xb3cecf1) (.leaf 0x166f53c138d4908d2d2c6ca7028dc8b9)) (.leaf 0x2b91544d4dd)) (.fork
      (.fork (.leaf 0x520cd3d) (.leaf 0xe02)) (.leaf 0x124648f1167)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4dc93704db936c) (.leaf
      (words [0x392c94b1d274c9c7, 0x4df73790c912ee8b, 0x9bd3704368f6d383, 0x1ae52b8ea8b17e35,
      0xc4cefcfbf0ae6]))) (.leaf 0x14f14e452d9)) (.fork (.fork (.leaf 0x432cc91)
      (.leaf 0x166453d13943a84e953244a68)) (.leaf 0x1920645990c4094bec))) (.fork (.fork (.fork
      (.leaf 0x3b04923) (.leaf 0x59714f44e30f54)) (.leaf 0x2e4f5f3d7c5)) (.fork
      (.leaf 0x17b53d14eb9) (.leaf 0x14dc534900b))))))

/-- A part of `db8_67`. -/
def db8_67_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26949a3) (.leaf 0xb3d9385))
      (.leaf 0x2b793d64f45)) (.fork (.fork (.leaf 0x593c9ab)
      (.leaf 0xbf12e66544d0ce380cc872f60b272c6ca6c29a8a3726fc8cd)) (.leaf 0x2e59a886a0d))) (.fork
      (.fork (.fork (.leaf 0x59c566f) (.leaf 0x138d491ce0a3208b3a2c68a3f28ac8c5))
      (.leaf 0xb96d391)) (.fork (.fork (.leaf 0x16633244bdb) (.leaf 0xb252c6c8b9))
      (.leaf 0x14fe53d116f34e0a68)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf35)
      (.leaf 0xae5ab94ae3aa20a7e564259014de4dd8f3e3cd0bd92eeca73267c99b26588bb))
      (.leaf 0x2fc543550cb)) (.fork (.fork (.leaf 0x165b2c6ca71) (.leaf 0x3d60c87))
      (.leaf 0xec23ae0a41))) (.fork (.fork (.fork (.leaf 0x17a5)
      (.leaf 0x2a2c5f6d7a25cbd645572d2f54b8d0253ffcbee2fb0998)) (.leaf 0x194f59fd5cb)) (.fork
      (.leaf 0x190d3734d55) (.leaf 0xb98ae584e44c842c709b4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x324cc8d) (.leaf 0x2ce4adf2a143244b24)) (.leaf 0x592d017)) (.fork (.fork
      (.leaf 0xc652bf4a2b) (.leaf
      (words [0x33768d5b321cbdf, 0x10d93ddcf593b0ce, 0xee57b05e9d4dd482, 0xda88aa1c64719135,
      0x2e5]))) (.leaf 0x15ea5208949))) (.fork (.fork (.fork (.leaf 0xadfeb7d)
      (.leaf 0xc4cee54596d39b4354f5934b4b272c6ca7228dc9b5)) (.leaf 0x2b6953ad4dd)) (.fork (.fork
      (.leaf 0x491ce0d) (.leaf 0x100d)) (.leaf 0xe0e3810d2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x487921c4869218) (.leaf 0x437d0d5)) (.leaf 0xbf0d23d)) (.fork (.fork
      (.leaf 0xe093284b9d) (.leaf 0x2fc9544524234d8a72)) (.leaf 0x4e093784db8ffd))) (.fork (.fork
      (.fork (.leaf 0xc9927248c5) (.leaf 0x647191a64517b55e9d4ea5381462514137845c500d2fb8a6d))
      (.leaf 0x2b715f257b1)) (.fork (.leaf 0x136d3cd4e95) (.leaf 0x145c4b5916e4018a6d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c9cb25) (.leaf 0xbf12fc2b964b2f2c94b1b))
      (.leaf 0x12f54094ffd)) (.fork (.fork (.leaf 0x2a212724997) (.leaf 0xb3954d72f50afd29a8a66))
      (.leaf 0x29c8a6829008b9))) (.fork (.fork (.fork (.leaf 0x6475917) (.leaf 0xa8baa2ca8aaa28))
      (.leaf 0x1917537d45d)) (.fork (.fork (.leaf 0x2cef325cc79)
      (.leaf 0x2e61518937a3d0cb1d26d48b9)) (.leaf 0x2ceab38121937989ae)))) (.fork (.fork (.fork
      (.fork (.leaf 0x405d015) (.leaf 0xc4cefcf3dd8e953244bbc)) (.leaf 0x6a4519d)) (.fork (.fork
      (.leaf 0x2b6b2c4cb09) (.leaf 0xb974f77)) (.leaf 0x19365f393964318b27))) (.fork (.fork (.fork
      (.leaf 0x2fcb) (.leaf 0x144945e51713a5ce8b)) (.leaf 0x2ce1596d64f)) (.fork
      (.leaf 0x2b853814ddb) (.leaf 0x4e690ca3d88c92))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3798de43788de0)
      (.leaf 0xc4cefc8b98ee58b36eb94ae3ab75a8b13704368f6d3ce4e953834c9129c0131)) (.leaf 0xadc50bd))
      (.fork (.fork (.leaf 0x515ca6d) (.leaf 0xb976b96adcaa16380cc872c9ca6a26f49ac266099623848b9))
      (.leaf 0x166653f93963d789bf))) (.fork (.fork (.fork (.leaf 0xbf06fbf) (.leaf 0x2fcebf10c91))
      (.leaf 0x17af591d5bb)) (.fork (.fork (.leaf 0x57d4d43) (.leaf 0x192a))
      (.leaf 0x17e65f712ed2fa0918)))) (.fork (.fork (.fork (.fork (.leaf 0x4e6d395)
      (.leaf 0xc4cefcf3dd8c912ce4a2b)) (.leaf 0x17a74dbd2ed)) (.fork (.fork (.leaf 0x4e64c91)
      (.leaf 0x5f38c87)) (.leaf 0xb392b7ca8510c73230b24))) (.fork (.fork (.fork
      (.leaf 0x10d127248e3) (.leaf 0x2e5c652194649190ce271c8b9)) (.leaf 0x29f9646590f)) (.fork
      (.leaf 0x19253d34ec1) (.leaf 0x2b92a8a90df3288b3a))))))

/-- A part of `db8_67`. -/
def db8_67_51 : Bank ℕ :=
  .fork db8_67_49 db8_67_50

/-- A part of `db8_67`. -/
def db8_67_52 : Bank ℕ :=
  .fork db8_67_48 db8_67_51

/-- A part of `db8_67`. -/
def db8_67_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x238c8e1) (.leaf 0x2cdc487cde22c489aa))
      (.leaf 0x9234f77)) (.fork (.fork (.leaf 0x5144919) (.leaf
      (words [0x3424a88e323108b9, 0x49b3259895c25489, 0x21cb1a2900a35272, 0xfbefee5d53dd0bb3,
      0x2fc]))) (.leaf 0x2cfd6535927))) (.fork (.fork (.fork (.leaf 0x53dd4f5) (.leaf 0x3248c88))
      (.leaf 0x2a154e5536d)) (.fork (.fork (.leaf 0x14f1321cbcf)
      (.leaf 0x17d953d14624900b3123808ba)) (.leaf 0xb3fab96a8b90db)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3838e0c3828e08) (.leaf 0x59f96742f78a76)) (.leaf 0xae3d0db)) (.fork (.fork
      (.leaf 0x14f12c6ca6d) (.leaf 0x917)) (.leaf 0x247891423888b9))) (.fork (.fork (.fork
      (.leaf 0x14a1) (.leaf 0xbf3efbf65219464e5138a43690d83834d543244b2726f4914233c8b9))
      (.leaf 0x17db59d55bf)) (.fork (.fork (.leaf 0x5d64d4f) (.leaf 0x165d))
      (.leaf 0xa8baa244dcc99a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f54bcf)
      (.leaf 0x2fc8bf053973230b242c749c7)) (.leaf 0x539500b)) (.fork (.fork (.leaf 0x2cdd26d49ab)
      (.leaf
      (words [0x92bf49a2244c8cc, 0xcc8731c4bd42f48b, 0x300e0337d4dd0356, 0x9544d4fc4de90ce4,
      0x5f49231935644967, 0x2ab7ea8b28c49d72, 0xbf12cf2ae]))) (.leaf 0xd4634f08cf))) (.fork (.fork
      (.fork (.leaf 0xa7e29f6) (.leaf 0xc4cefcc48e4f66)) (.leaf 0x29f953854d7)) (.fork (.fork
      (.leaf 0xf5337acd0f) (.leaf 0x165c51888b9)) (.leaf 0x2fbcb95123b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43550d1) (.leaf 0xb99ae6464ad7c549010df2ee8b1d)) (.leaf 0x2a2f491d20b))
      (.fork (.fork (.leaf 0x2cdd2c74b13) (.leaf 0xbf3d9483834d543244b2728fc91f233c8b9))
      (.leaf 0x7581bf86a40c87))) (.fork (.fork (.fork (.leaf 0xb1d26d48bb) (.leaf
      (words [0x6d29a0a2b26d48b9, 0x4bee2fb0b3b2c6ca, 0x560d423460ca1324, 0x2491924237b4d5a3,
      0x5c457015be53d146, 0x3d7db5f35669572d, 0xbf]))) (.leaf 0x2cf959e5651)) (.fork
      (.leaf 0x2cfd383cde5) (.leaf 0x5708921)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28d8a34) (.leaf 0xb93eb7fade10c1)) (.leaf 0x2ce93d8cf4d)) (.fork (.fork
      (.leaf 0x17c526d4915) (.leaf 0xadfab69544d4fd53d14dc432d00b34e0c8e)) (.leaf 0x2e4fadfeb75)))
      (.fork (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x543150a5421504))
      (.leaf 0x165d53d544b)) (.fork (.fork (.leaf 0x17e13284be3)
      (.leaf 0xb9757d94344f422fb89ad268099623848ba)) (.leaf 0x193664b118f355891e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d54f53) (.leaf 0x3133328cb3928b49c7)) (.leaf 0x145f463d171)) (.fork
      (.fork (.leaf 0x5f54b31) (.leaf 0xbf32e64b3f28c49d725f4923167c544d0db383cde4))
      (.leaf 0x190c5e9136c4810aff))) (.fork (.fork (.fork (.leaf 0x1d61)
      (.leaf 0xb99d7c548f50c126d48b9)) (.leaf 0x2b75596d645)) (.fork (.leaf 0x194f383cd5b)
      (.leaf 0xa88aa0e9c825b891421808061eb06f81a785ea14d8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34f4d39) (.leaf 0xc4cd2363d989c9)) (.leaf 0x5e8d01b)) (.fork (.fork
      (.leaf 0xdeb2c6ca35) (.leaf
      (words [0x6a267c91323808cc, 0x8c8c2f88bd42f48a, 0xda8e033760d5b323, 0x253d14dc4820f6c3,
      0xb70a8317cf5ed17b, 0x2e66b976b82adca]))) (.leaf 0x59194de4dd920e3cf899f))) (.fork (.fork
      (.fork (.leaf 0xb386cdb) (.leaf 0xb2728dc8bb)) (.leaf 0x2b7d53f54df)) (.fork (.fork
      (.leaf 0x14593544d3d) (.leaf 0x1670)) (.leaf 0x49092384594bbc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4b612d6) (.leaf 0x37dcb2528d48b9)) (.leaf 0x14d34db52d9)) (.fork (.fork
      (.leaf 0x4054bdf) (.leaf
      (words [0xc13568d5829d091f, 0x923843690ca4054e, 0x4ad7c559bd38c490, 0x2b99ae64b972e596,
      0x3131bf12fc]))) (.leaf 0x17be5ed17aa406cbe8))) (.fork (.fork (.fork (.leaf 0xdf726fc8cf)
      (.leaf 0x5f897d82f90914)) (.leaf 0x2cf35f6d7bd)) (.fork (.leaf 0x17a93ce4eb9)
      (.leaf 0x64f92364338b31))))))

/-- A part of `db8_67`. -/
def db8_67_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c99f) (.leaf 0x65012f72fb891e))
      (.leaf 0x2a2b3dccf37)) (.fork (.fork (.leaf 0x591499f)
      (.leaf 0xb9757d85f517c45f014f751514503d64e033540d4c24508cd)) (.leaf 0x2b85a8969f9))) (.fork
      (.fork (.fork (.leaf 0x16565951652594164e) (.leaf 0x15124908f72)) (.leaf 0xb95538b)) (.fork
      (.fork (.leaf 0x164531bcbdb) (.leaf 0xbefee61b974f7426d48bb)) (.leaf 0x4e5138a459cd2c))))
      (.fork (.fork (.fork (.fork (.leaf 0x3b04ebf) (.leaf 0xc4cefcfadd4f763a54c912ef0131))
      (.leaf 0x2e63436d0bd)) (.fork (.fork (.leaf 0x16492c24a73) (.leaf 0xb9757c45f014f75150e03))
      (.leaf 0xec03ad8a3f))) (.fork (.fork (.fork (.leaf 0x1653) (.leaf 0x31312ceca2d23148b9))
      (.leaf 0x193959a55cb)) (.fork (.fork (.leaf 0x17e7383cd51) (.leaf 0x0))
      (.leaf 0xb992e5a4e34c86))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x321cc85)
      (.leaf 0x2fbf4360c9126fc8e0)) (.leaf 0x5905017)) (.fork (.fork (.leaf 0xba728fca2b)
      (.leaf 0x2a22a846a0e9c825b891421808061eb064b5913628d7a85360c87)) (.leaf 0x15c25168921)))
      (.fork (.fork (.fork (.leaf 0x2b78addab74adcab70)
      (.leaf 0x3133b99965b3dc8f70380cd2d2c6ca7228dc8cc)) (.leaf 0x2a2554254d3)) (.fork (.fork
      (.leaf 0x487cde5) (.leaf 0x4054be9)) (.leaf 0xe0c3808d2d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4851212484120e)
      (.leaf 0x3133bf3ee61b976a2c48f50df3dccf6d3a54e0d3244c822ee8b392c689d3)) (.leaf 0xb96d23d))
      (.fork (.fork (.leaf 0xd112ea4b9f) (.leaf 0xb97192a57055113adcd502f54a76))
      (.leaf 0x3d38f443ce8e83))) (.fork (.fork (.fork (.leaf 0xc7126848c5)
      (.leaf 0x1656595164e58f4aff28ac9ae23148b9)) (.leaf 0x2a255f6d7a9)) (.fork
      (.leaf 0x12433dcce8d) (.leaf 0x59b92363d989c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c48b10) (.leaf 0x3133b986e592c6c9d3)) (.leaf 0x1183406cff3)) (.fork (.fork
      (.leaf 0x1941272491f) (.leaf 0xbf12a21a854f6c3da8e03321cbd82bf4a72299ca41266899823308b9))
      (.leaf 0x3133b98ee59))) (.fork (.fork (.fork (.leaf 0x644d911) (.leaf 0x653994c6521946))
      (.leaf 0x17d95425455)) (.fork (.fork (.leaf 0x2b87325cc6f)
      (.leaf 0x643d66953d54624344f43274c99623108ba)) (.leaf 0x2b7aadc1213)))) (.fork (.fork (.fork
      (.fork (.leaf 0x403500b) (.leaf 0x3133a8a4b3928b49c7)) (.leaf 0x190f481d18f)) (.fork (.fork
      (.leaf 0x2a212cc4aff) (.leaf 0x2e5d5124e03)) (.leaf 0x19345f313944310b25))) (.fork (.fork
      (.fork (.leaf 0x2cfb) (.leaf 0x2fc4b970c912c9c9c723808b9)) (.leaf 0x2b9159fd645)) (.fork
      (.leaf 0x2a2d383cdd1) (.leaf 0x13864878f4e37989ae))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3764dd7) (.leaf 0xc4cee63b962cdbadd4f763a54e0d3244c822f6ca7028ac9942308131))
      (.leaf 0xa8750d5)) (.fork (.fork (.leaf 0x4054a77) (.leaf
      (words [0xd42f48a6a24548e1, 0xe03356cc872f90b, 0xe994f4534cf6a3b0, 0xd63f18f263a17cf5,
      0x2e5]))) (.leaf 0x165c53d138c3d509b5))) (.fork (.fork (.fork (.leaf 0xb996e61)
      (.leaf 0x165b4e34d2d2c6ca3726d48b9)) (.leaf 0x2fc154254ff)) (.fork (.fork
      (.leaf 0x1517383cd3d) (.leaf 0x2fc7)) (.leaf 0x17e25f612eb2f90914)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e4538b) (.leaf
      (words [0x1c27449c723088b8, 0xd3703db4c913210b, 0xe52b8eadfaa2c59b, 0xfb98ecfcb3dacdca,
      0xbf3efb]))) (.leaf 0x16514e052e1)) (.fork (.fork (.leaf 0x12413284bbb)
      (.leaf 0xadfaa2c5f6d3703db4e0534b4c912f94b262c6ca2b)) (.leaf 0xb372b74a8310c13210b1c)))
      (.fork (.fork (.fork (.leaf 0x10bd26d48e3) (.leaf 0xb3928ac8b9)) (.leaf 0x1ab565358a3))
      (.fork (.leaf 0x63f4ec3) (.leaf 0x2b7ea8590c73238b26))))))

/-- A part of `db8_67`. -/
def db8_67_55 : Bank ℕ :=
  .fork db8_67_53 db8_67_54

/-- A part of `db8_67`. -/
def db8_67_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c91f) (.leaf 0x2e62491ce0a2ce89d2))
      (.leaf 0xa314f77)) (.fork (.fork (.leaf 0x53749a5)
      (.leaf 0x2e5da8a2a015f617c45f0151053dd4e9534d4544db4f663d64c792cc48b9))
      (.leaf 0x3131652593f))) (.fork (.fork (.fork (.leaf 0x545d513) (.leaf 0x5441015))
      (.leaf 0x2b834e6d37d)) (.fork (.fork (.leaf 0x15c12fa4bdf)
      (.leaf 0x2e615ea964f56f5462484901d2fa08e323108ba)) (.leaf 0x3238c842ef4b9e28b08c4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a30e8a)
      (.leaf 0xbf3ecfcb3dab94ae4ab8ea8696694054c91274499423088b8)) (.leaf 0xb3cd0d5)) (.fork (.fork
      (.leaf 0x572ca75) (.leaf 0x275c97d248c65357e4544d00b3b00e03376cd5b34f4c87))
      (.leaf 0x2fb0be22ee8a2d))) (.fork (.fork (.fork (.leaf 0x150f) (.leaf
      (words [0xd92ee8afd28b4998, 0x4f553ce0f342fb0b, 0xbb52d948d90df3db, 0xf57015be54453914,
      0x65057db5ea963]))) (.leaf 0x191d59355cb)) (.fork (.fork (.leaf 0x17ad376cd51)
      (.leaf 0x17dc)) (.leaf 0xb3f2cf24e049ac))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fa4be5) (.leaf 0xbf3eb7daddaa2459bd66459894dc48490d14028f763834dda274c8e1))
      (.leaf 0x14f7430500b)) (.fork (.fork (.leaf 0x2e63274c9b5) (.leaf
      (words [0x8e2f90be229a89b3, 0x8e033740d3834d8c, 0x8210d9402cf6c3da, 0xf5e994fd53d14dc4,
      0xb976b6ba8317c]))) (.leaf 0x57014583ae0915))) (.fork (.fork (.fork
      (.leaf 0x2a24a88aa20a87aa1c) (.leaf 0x459cfff3a5ce8b)) (.leaf 0x2a1153dd4d3)) (.fork (.fork
      (.leaf 0x1027355cd1b) (.leaf 0x165d5911462)) (.leaf 0xbf2ae62490ce0a2ce89d2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4611182) (.leaf
      (words [0xfd271c9b32660996, 0x8e953838c912c74a, 0x9fd50948f50153ce, 0x4ae3ab7eadcea1a5,
      0xe61b976cfcb3dab9, 0xbf3e]))) (.leaf 0x2b95491d213)) (.fork (.fork (.leaf 0x2e612ce4b1b)
      (.leaf 0x57295c04054a74)) (.leaf 0x26b89a426688e3))) (.fork (.fork (.fork
      (.leaf 0xb9f233c8c5) (.leaf
      (words [0x472fa0be22c90919, 0x501d4054ffd3814d, 0xdb92e1460d167430, 0xf5f857cd59a55bd4,
      0x2fc]))) (.leaf 0x190f5e9d72f)) (.fork (.leaf 0xfff3a5ce83)
      (.leaf 0x163c4db12043cd099b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29d8a7429c8a70) (.leaf 0x3830e02)) (.leaf 0x2e613dc4f53)) (.fork (.fork
      (.leaf 0x1917267c91d) (.leaf
      (words [0xac2658913233c8b9, 0xc8729c8a6828b49, 0xdb0f6a380cdd0323, 0xa538937a48490cb3,
      0x2e66a8b164]))) (.leaf 0x2e4db396cdb))) (.fork (.fork (.fork (.leaf 0x5f4d7cd)
      (.leaf 0x5ea97a85e997a2)) (.leaf 0x17b55395459)) (.fork (.fork (.leaf 0x29f931c4c67)
      (.leaf 0x2e5d5ed121c486901b2fa09ac268099624648e123108ba)) (.leaf 0xa852a0a482cdcc2bf0994))))
      (.fork (.fork (.fork (.fork (.leaf 0x3dd8f743dc8f70)
      (.leaf 0x2cfcb3dab7359bd3703db4e0d3740ca13264c912c6ca3f27448b8)) (.leaf 0x15bd461517b))
      (.fork (.fork (.leaf 0x29f72c1cafd) (.leaf 0x2e5d5348e033790912))
      (.leaf 0x19225ee93824868b13))) (.fork (.fork (.fork (.leaf 0xadec12f)
      (.leaf 0x2e6765219465f150cb2c6ca3726d48b9)) (.leaf 0x2b8359a5645)) (.fork (.leaf 0x86cce05)
      (.leaf 0x12ea460901a3ac8d4a2f88912))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf
      (words [0x7226789942308131, 0xf423244c652eeca, 0x9190df4028f763d1, 0xfb98ee5dae0ab754,
      0xc4cefc]))) (.leaf 0x19494365025)) (.fork (.fork (.leaf 0xf5f2c9ca41)
      (.leaf 0xb3954e934d8b11)) (.leaf 0x59414e84e012183d209ab))) (.fork (.fork (.fork
      (.leaf 0xb3fecfd) (.leaf 0x64d17cc4e510c4)) (.leaf 0x2cdd53d54eb)) (.fork (.fork
      (.leaf 0x14d3373cd3d) (.leaf 0x2fc4)) (.leaf 0x151054192d92f38a66)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4df5377) (.leaf 0x59bcc972ce4a73274c9c7)) (.leaf 0x15bd4bb52e3)) (.fork
      (.fork (.leaf 0x117b2f6cbbd) (.leaf 0x15bc4048e953a2cbdb2eeca71))
      (.leaf 0x1922646190e409cbee))) (.fork (.fork (.fork (.leaf 0x3d0c9a3)
      (.leaf 0xb974e0f321cbf226fc9b523888b9)) (.leaf 0x2e635f8d7c5)) (.fork (.leaf 0x17d13d8ceb7)
      (.leaf 0x5ee17ae406cbe2))))))

/-- A part of `db8_67`. -/
def db8_67_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ad) (.leaf 0x2e604e44c822c689b2))
      (.leaf 0x2b853db4f43)) (.fork (.fork (.leaf 0x17a7265c915)
      (.leaf 0x2cf2b3a2ce264d5665595164e572d39b4e10e0f3794d5b)) (.leaf 0x2fbfa876a1b))) (.fork
      (.fork (.fork (.leaf 0x59f5679) (.leaf 0x37acb1b26cc8bb)) (.leaf 0xbf3539b)) (.fork (.fork
      (.leaf 0x5cecbe9) (.leaf 0xb36ab72ada564551890d131c4bbb29c89d126d49ac))
      (.leaf 0x166659711793508a72)))) (.fork (.fork (.fork (.fork (.leaf 0x3d0cf3f)
      (.leaf 0xb96150953d123d45bcea13a54e0e3244b3029a09c8)) (.leaf 0x12e145e5165)) (.fork (.fork
      (.leaf 0x16792ce4a71) (.leaf 0x2e5d64b192a380c91f)) (.leaf 0x51714524b5916e4018a6d))) (.fork
      (.fork (.fork (.leaf 0x17cb) (.leaf 0xa85120b3d8cf383cd0ba92e74b272bf0994))
      (.leaf 0x2a0d597563f)) (.fork (.leaf 0x191d3774d5b) (.leaf 0xbf22fbe4e5cc8c2c909bc)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3260c96) (.leaf 0x313332649c9))
      (.leaf 0x5955017)) (.fork (.fork (.leaf 0xc792c44a2b) (.leaf 0xadad4ee53b14e453894dc2c24a67))
      (.leaf 0x58f14d44db12043cd0995))) (.fork (.fork (.fork (.leaf 0x2b8cae2ab88ae1ab84)
      (.leaf 0x652124249010da4360b3b)) (.leaf 0x2b7353dd4dd)) (.fork (.fork (.leaf 0x12f53554d2d)
      (.leaf 0xa76)) (.leaf 0xf763db0e97)))) (.fork (.fork (.fork (.fork (.leaf 0x48f123a48e1236)
      (.leaf 0x4e5d0c737dcd2d)) (.leaf 0xbf3d245)) (.fork (.fork (.leaf 0xf353194ba7)
      (.leaf 0xbf1523c4350e04)) (.leaf 0x53994dc534900b))) (.fork (.fork (.fork
      (.leaf 0xd1b238c8cf) (.leaf 0x12d7490d0d5402ce05)) (.leaf 0x2b895f657b1)) (.fork
      (.leaf 0x163d3cd4ea9) (.leaf 0x643136c4810aff)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cecb39) (.leaf 0x4e69390)) (.leaf 0x1397431cfff)) (.fork (.fork
      (.leaf 0x2b7526d49a1) (.leaf
      (words [0xd429a89a824608cc, 0x8d4d3238be42f88b, 0xda8f593b0ce03373, 0x2516538448210d93,
      0x94e5f3d7b953d14d, 0xb976b72a859]))) (.leaf 0xa7629b08bb))) (.fork (.fork (.fork
      (.leaf 0x193064b992c64a9928) (.leaf 0xb3facfcb3e2cf6)) (.leaf 0x192d53d545f)) (.fork (.fork
      (.leaf 0x3133328cc99) (.leaf 0x190f59714622c688b9)) (.leaf 0xb39acdc487cde22c489aa)))) (.fork
      (.fork (.fork (.fork (.leaf 0x43050bb)
      (.leaf 0x2fc4bf0966f5424e953828e003244b2728ac9c723088b8)) (.leaf 0x6fe51a7)) (.fork (.fork
      (.leaf 0x2b7b2c9cb07) (.leaf 0x14f853d94f4)) (.leaf 0x19445f7123c4350b2f))) (.fork (.fork
      (.fork (.leaf 0xa37233c8bb) (.leaf 0x13844e093804db92e14054ffd)) (.leaf 0x2ce55995651))
      (.fork (.leaf 0x2b95383cddb) (.leaf 0x49190de3dd8e0e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x379cde5) (.leaf
      (words [0x302c74a73271c131, 0x4e953838c912ce4b, 0xdd567f542523d405, 0x8b3f2cf6ae52b8ea,
      0xbf3ee5]))) (.leaf 0xaded0c7)) (.fork (.fork (.leaf 0x14d72bfca69)
      (.leaf 0xbf3ecfcb3d99494e44f6d3d8cf4d3b04e03)) (.leaf 0x167054212383da09c9))) (.fork (.fork
      (.fork (.leaf 0xbf16fc3) (.leaf 0x166f4e5138a2ef0b1b28dc9d126d4912230c8bb))
      (.leaf 0x17b959455bb)) (.fork (.fork (.leaf 0x164d376cd45) (.leaf 0xc90))
      (.leaf 0x194e65112f72fc8922)))) (.fork (.fork (.fork (.fork (.leaf 0x5165455)
      (.leaf 0x2fc8bef93973230b2728dc8cd)) (.leaf 0x17cd4e552eb)) (.fork (.fork
      (.leaf 0x14632fccbd5) (.leaf 0x14622fa0918)) (.leaf 0xb3cab8aa8890cf))) (.fork (.fork (.fork
      (.leaf 0x48549a3) (.leaf 0xb98d38a4340deb321c9b3)) (.leaf 0x2b7d64d5917)) (.fork
      (.leaf 0x19313d64ec3) (.leaf 0x597117b3508a72))))))

/-- A part of `db8_67`. -/
def db8_67_58 : Bank ℕ :=
  .fork db8_67_56 db8_67_57

/-- A part of `db8_67`. -/
def db8_67_59 : Bank ℕ :=
  .fork db8_67_55 db8_67_58

/-- A part of `db8_67`. -/
def db8_67_60 : Bank ℕ :=
  .fork db8_67_52 db8_67_59

/-- A part of `db8_67`. -/
def db8_67_61 : Bank ℕ :=
  .fork db8_67_45 db8_67_60

/-- A part of `db8_67`. -/
def db8_67_62 : Bank ℕ :=
  .fork db8_67_30 db8_67_61

/-- The clauses of the refutation of the board 8_67. -/
def db8_67 : Bank ℕ :=
  db8_67_62

end RACatalog.S4N0.RA2997
