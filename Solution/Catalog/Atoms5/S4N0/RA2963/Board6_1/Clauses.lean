/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_1 of $2963_{3013}$

The board of the chart 1 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_1.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_1. -/
def board6_1 : Board :=
  ⟨34,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0x820a0c6318c6318, 0x7bdef7ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bdeb5ad, 0x3def7bdef7bdef7b,
        0x7ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bdeb5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef7ad6b, 0xf7bdef7bdef7bde,
        0x892252106d6b5ad, 0xbdef7bdef7bde421, 0x5ad6b43def0884f7, 0x423def7a4894822b,
        0x420bdef7bdef7908, 0x4194ad6b5ad0f7bc, 0x108f7bdef7bde448, 0x404427bdef7bde42,
        0xf791208a52b5ad6b, 0x8423def7bdef7bde, 0xd6b5ad02105ef790, 0x821108290652422,
        0x2108f7bdef7bde11, 0x42252b5ad6b43def, 0x420bdef7bdef7832, 0xc64211ef78442084,
        0x41f0bdef23def7b, 0xffffffffffffff21, 0xf7bdef1bffffffff, 0xfffc8208bc4f7bc8,
        0xffffffffffffffff, 0x3def23def7bc6fff, 0xfffffffff10444f1, 0xf1bfffffffffffff,
        0x2213c2f7bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc6ffffffff, 0x1041ffffff0bde47,
        0xfffffffffffffff2, 0x4f791ef7bdef1bff, 0xffffc8208bfffffc, 0xbc6fffffffffffff,
        0xfffff13de47bdef7, 0xffffffffff10444f, 0xef7bdef1bfffffff, 0x22213fffffc2f791,
        0xfffffffffffffffc, 0x7bc8f7bdef7bc6ff, 0x21041ffffffffff1, 0xef1bffffffffffff,
        0xffffc9ef23def7bd, 0xfffffc8208bfffff, 0x7bdef7bc6fffffff, 0xffffffffff27bc8f,
        0xfffffffffff10444, 0x5ef23def7bdef1bf, 0xc22213fffffffffc, 0x7bc6ffffffffffff,
        0xfffff1791ef7bdef, 0xf21041ffffffffff, 0xdef7bdef1bffffff, 0xffffffffffc9e47b,
        0xffffffc8208bffff, 0x2791ef7bdef7bc6f, 0x4fffffffffffffff, 0xdef1bfffffff1044,
        0xfffffc5e47bdef7b, 0xfc22213fffffffff, 0x113def7bc6ffffff, 0xffffffffffff23de,
        0xfff9041fffffffff, 0xfc8f7884f7bdef1b, 0xffffffffffffffff, 0xf7bc6fffe208bfff,
        0xfffffff23de20bde, 0x44ffffffffffffff, 0x3def7bdef1bfff84, 0xfffffffffffd1e11,
        0x2083ffffffffffff, 0xf47884f7bdef7bc6, 0xffffffffffffffff, 0xbdef184117ffffff,
        0xffffffd1e20bdef7, 0xffffffffffffffff, 0x889f]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3d00000000000, 0x0, 0x0, 0xf0400000, 0x0, 0x0, 0x3c02, 0x0, 0xf00080000000000,
        0x0, 0x0, 0x1c000030000, 0x0, 0x3000000000000000, 0x380000])⟩

/-- A part of `db6_1`. -/
def db6_1_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f007a) (.leaf 0x3ef4db8343c11b))
      (.leaf 0x7404fb9)) (.fork (.leaf 0x9f5c94b)
      (.leaf 0x9f0d9266490e8f32e0cb632b8ca43268c5b2a3c9bd267c93d))) (.fork (.fork (.leaf 0x252c14f)
      (.leaf 0x14be4da921643088d1)) (.fork (.leaf 0x3974c61) (.leaf 0x99ea6663eecd10)))) (.fork
      (.fork (.fork (.leaf 0x3d10f423d00f3e) (.leaf 0x64e591f)) (.fork (.leaf 0x3284b4d)
      (.leaf 0x3d88cba2d988be))) (.fork (.fork (.leaf 0x2394851) (.leaf 0x8a0a27889b8b9e)) (.fork
      (.leaf 0x4f64e8f) (.leaf 0x291ea45a9149f5a68299a4fc13ee4e8d3a0cd142f00a922a2093e24d8934)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2d20b462d10b42) (.leaf 0x1bdd5a3d609)) (.fork
      (.leaf 0x64e4a9d) (.leaf 0x5f64145))) (.fork (.fork (.leaf 0x1937053c0b9)
      (.leaf 0x3490d1a3440c5b)) (.fork (.leaf 0x337cccb) (.leaf 0x1a5c695965c3454cbb328cc99))))
      (.fork (.fork (.fork (.leaf 0x6a0da81) (.leaf 0x2911846e10d)) (.fork (.leaf 0x191d2f4cb5b)
      (.leaf 0xa47e9179f55e7279c1e6c79a1e647439bba3f18bc523908e2235c14f))) (.fork (.fork
      (.leaf 0x18c7235c8af) (.leaf 0x10cd)) (.fork (.leaf 0x9f14e8b) (.leaf 0x7991d102f4c131))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4931) (.leaf 0x2c1c8a1))
      (.leaf 0xa45cfcf)) (.fork (.leaf 0x28d49bd) (.leaf 0x5de17765dc9770))) (.fork (.fork
      (.leaf 0x1361032c091) (.leaf 0x6a3993a5f996923a68a9b)) (.fork (.leaf 0x5a04c9d)
      (.leaf 0x26663f10e8b36e4d1c2a28a8404bc11d)))) (.fork (.fork (.fork (.leaf 0x5a1d683)
      (.leaf 0x7e9dcfd)) (.fork (.leaf 0x5894b47) (.leaf 0x23c289ba12c8488e83396cb0d))) (.fork
      (.fork (.leaf 0x2424869) (.leaf 0x7d)) (.fork (.leaf 0x1d233a1ce1f)
      (.leaf 0x6f20e973a34e33318414f))))) (.fork (.fork (.fork (.fork (.leaf 0x32b4cab)
      (.leaf 0x26695f357af)) (.fork (.leaf 0x294ca49) (.leaf 0x94a414d))) (.fork (.fork
      (.leaf 0x23c304ec109) (.leaf 0xa4927d099f0e952a60944)) (.fork (.leaf 0x99d4d11)
      (.leaf 0x1bdc6f20a9128dc9af)))) (.fork (.fork (.fork (.leaf 0x948651f) (.leaf 0x9f5e67b))
      (.fork (.leaf 0x2ea4b95) (.leaf
      (words [0x2424ec868216c84b, 0xce33184bd12a44a, 0x409d006ef8fca385, 0x679f1d3274a1d047,
      0x1fc47ee9e8])))) (.fork (.fork (.leaf 0x1fcf24ec8e1)
      (.leaf 0x29219f2a7c899da6743a34e8a24f8145)) (.fork (.leaf 0x17b13ee4f4b)
      (.leaf 0x1683589d6105838e142a4489d))))))

/-- A part of `db6_1`. -/
def db6_1_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21bc869) (.leaf 0x11c))
      (.leaf 0x93fcfc3)) (.fork (.leaf 0x32949af) (.leaf 0x8da23608d6))) (.fork (.fork
      (.leaf 0x3a1c13b) (.leaf 0x1a0e62e97665848a25)) (.fork (.leaf 0x4f64c83) (.leaf 0x144))))
      (.fork (.fork (.fork (.leaf 0x3f3cfcd) (.leaf 0x290f69e5a6b)) (.fork (.leaf 0x3f44bd3) (.leaf
      (words [0x4a25108f721a4145, 0x8e8e349cd112e789, 0x9da67099ba66c999, 0xc9f2268099ea6789,
      0x291])))) (.fork (.fork (.leaf 0x345485b) (.leaf 0xc6026b885a)) (.fork (.leaf 0x63b4e4f)
      (.leaf 0x1a563f14f5e3d04db93448c992f00b64))))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbd)
      (.leaf 0x290f59fd66f)) (.fork (.leaf 0x1bd92a44a1d) (.leaf 0x795411d))) (.fork (.fork
      (.leaf 0x1e51046c0e1) (.leaf 0x7991e5a7940e2b)) (.fork (.leaf 0x227f) (.leaf 0x7f41bd4))))
      (.fork (.fork (.fork (.leaf 0x210a84221068412102) (.leaf 0x26778f463a7)) (.fork
      (.leaf 0x6a1cb63) (.leaf 0xa496920a469fa47941d066ef1bba3f38fc338c8e143370a9d28608cc212c12f)))
      (.fork (.fork (.leaf 0x1a8d25248bf) (.leaf 0xbad)) (.fork (.leaf 0x3d24f3f)
      (.leaf 0xf603d78f403260c5b2f5011b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2960a562950a52) (.leaf 0x89c)) (.leaf 0x5f45677)) (.fork (.leaf 0x5a24a93)
      (.leaf 0x442c11b))) (.fork (.fork (.leaf 0x168105140a3) (.leaf 0xa602958a4c29089a9)) (.fork
      (.leaf 0x64dccad) (.leaf 0x210d)))) (.fork (.fork (.fork (.leaf 0x19266491922648191e)
      (.leaf 0x267d7a2de51)) (.fork (.leaf 0x2d8cb4f) (.leaf 0x2509))) (.fork (.fork
      (.leaf 0x162f238c8a1) (.leaf 0x120d)) (.fork (.leaf 0x8ecce53) (.leaf 0x3d24b51))))) (.fork
      (.fork (.fork (.fork (.leaf 0x3864e15) (.leaf 0x6a1d939)) (.fork (.leaf 0x99eca9b)
      (.leaf 0x24388f021b8855))) (.fork (.fork (.leaf 0x2919051412f)
      (.leaf 0x5a4168659f0f413268b46)) (.fork (.leaf 0x38ecdb9) (.leaf 0x9ef8fc534a0a9c2a4812f))))
      (.fork (.fork (.fork (.leaf 0x9f4e7d1) (.leaf 0xa4967d1)) (.fork (.leaf 0x99c4bbb)
      (.leaf 0x2924a4827ce3f34fc33a40e8336fcd22346cbd22f0494824d814d))) (.fork (.fork
      (.leaf 0x23c324cc901)
      (.leaf 0x6a21a7264e993264897e65f7968c59d8e963a50db82a709af252893a21a0145)) (.fork
      (.leaf 0x684cf5f) (.leaf 0x2f0085104e011b))))))

/-- A part of `db6_1`. -/
def db6_1_2 : Bank ℕ :=
  .fork db6_1_0 db6_1_1

/-- A part of `db6_1`. -/
def db6_1_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x5868db82ef811b))
      (.leaf 0x8434fcd)) (.fork (.leaf 0x2d449a5) (.leaf 0x21073978e5c36f8c5b))) (.fork (.fork
      (.leaf 0x2f0411d) (.leaf 0x2d80b562d30b422c1899f)) (.fork (.leaf 0x3eecd15)
      (.leaf 0xf612d88b60)))) (.fork (.fork (.fork (.leaf 0x3d8cf61) (.leaf 0x26716a0da59)) (.fork
      (.leaf 0x3a44b0d) (.leaf 0x23a23f34fbd349cbbb240885a))) (.fork (.fork (.leaf 0xc97226c855)
      (.leaf 0x9f4a7c89ef8fc33468bc6)) (.fork (.leaf 0x5a2ce99)
      (.leaf 0x69c97ca59d8f5e3d00f3e3280b642a78a9c2a489bd267c8a4))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d94b63) (.leaf 0x266b59fd661)) (.fork (.leaf 0x6a1ca9b) (.leaf 0x69fc143))) (.fork
      (.fork (.leaf 0x3840cd) (.leaf 0x646190e64108b0)) (.fork (.leaf 0x83e4d15)
      (.leaf 0x1912644190c)))) (.fork (.fork (.fork (.leaf 0x1d2c74a9d287499d24)
      (.leaf 0x27bf89b6257)) (.fork (.leaf 0x1a5b2efcb67) (.leaf 0x1e5b3348a2a))) (.fork (.fork
      (.leaf 0x699c8bf) (.leaf 0xba3)) (.fork (.leaf 0xa4a4e9b)
      (.leaf 0x291c99d0e943a34e8236e0a9c2a28a882520869)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x269099e) (.leaf 0x1bbd)) (.leaf 0x4a3527b)) (.fork (.leaf 0x544c9e7)
      (.leaf 0x7489d207479d1c))) (.fork (.fork (.leaf 0x152d0514099) (.leaf 0x1fa47941cfc6ea0bbf))
      (.fork (.leaf 0x5f7cca5) (.leaf
      (words [0x622a3899f22c4868, 0xd2232a8ca22f00b, 0xd78f423a08db934a, 0xa3f38fc43ef0f603,
      0x9185f797d45f3968, 0x266a6a29a8064c9]))))) (.fork (.fork (.fork (.leaf 0x5f457cd)
      (.leaf 0x2917747dd19)) (.fork (.leaf 0x166b2f1cb49) (.leaf 0x3a60e8336e0d272a2014c))) (.fork
      (.fork (.leaf 0x4f5c935) (.leaf 0xad)) (.fork (.leaf 0x397ce41) (.leaf
      (words [0x72a7099f24e88bf, 0x96833edcd0e2ef0b, 0xf897d35efd7af5a4, 0x86a29a846a01a635,
      0x27ce99aa66])))))) (.fork (.fork (.fork (.fork (.leaf 0x344cd11) (.leaf 0x292b5f9d7c5))
      (.fork (.leaf 0x23d72a6ca55) (.leaf 0x68496163878a23))) (.fork (.fork (.leaf 0x2671051411b)
      (.leaf 0x3a58e8c3a08db9)) (.fork (.leaf 0x9f3cd1d) (.leaf 0x290e3f14d223460d13316cbc0))))
      (.fork (.fork (.fork (.leaf 0x99fe67d) (.leaf 0x99c666f)) (.fork (.leaf 0x23ab2f1cba7)
      (.leaf 0x54dd5063f34fc0316cbd12a7c85b04c4127))) (.fork (.fork (.leaf 0x212f251c8ed)
      (.leaf 0x27d69f3a68169a993964399045ee96925a316742f28bc82d148a0)) (.fork (.leaf 0x19033edcf53)
      (.leaf 0xdb83448bd22f00bbe267c85b0530139))))))

/-- A part of `db6_1`. -/
def db6_1_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23448cd) (.leaf 0xe3f))
      (.leaf 0x9a04fbb)) (.fork (.leaf 0x38d4a3b) (.leaf 0xe203878e1c))) (.fork (.fork
      (.leaf 0x112704ec07b) (.leaf 0x69c191c5f21674)) (.fork (.leaf 0x1661344cc9b)
      (.leaf 0x17d43f14db92d108bf21bc12f)))) (.fork (.fork (.fork (.leaf 0x1610583960c5829608)
      (.leaf 0x6a2da77)) (.fork (.leaf 0x54dcb3b) (.leaf 0x212e3a34e8338f4b94))) (.fork (.fork
      (.leaf 0x3a64949) (.leaf 0xe1c3320a2023300d7)) (.fork (.leaf 0x69fce8b)
      (.leaf 0x74c97695860c9924cc8d022948a1))))) (.fork (.fork (.fork (.fork (.leaf 0x31d4c71)
      (.leaf 0x647d7cf)) (.fork (.leaf 0x7ef4a37) (.leaf 0x84b414d))) (.fork (.fork
      (.leaf 0x20fb046c0f3) (.leaf 0x94224fe93d0e5d)) (.fork (.leaf 0x93ecd15)
      (.leaf 0x1e8679c8cd4)))) (.fork (.fork (.fork (.leaf 0x23a88e9a3a48e8a3a0)
      (.leaf 0x27c1946e505)) (.fork (.leaf 0x1d1b) (.leaf 0xa4a691b74c9d307461d147440e813320a20)))
      (.fork (.fork (.leaf 0x741c8cd) (.leaf 0xfb9344c11b)) (.fork (.leaf 0x59dcf41)
      (.leaf 0x2920a440fc53a34e8134a0d123440a9c2a48a8424c012f)))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a78a9c2a68a98) (.leaf 0x682560d)) (.fork (.leaf 0x5f54a8f)
      (.leaf 0x5494139))) (.fork (.fork (.leaf 0x17df05340af) (.leaf 0x94123b089721083f10d19))
      (.fork (.leaf 0x69cccb7) (.leaf 0xfc336e0d12316cbd4)))) (.fork (.fork (.fork
      (.leaf 0x6975a57) (.leaf 0x8986111)) (.fork (.leaf 0x5f2cb51)
      (.leaf 0x9a0e66969d19045ec16783f0ce8034a4d112f1cb452c30a9d2a1c9a5216c127))) (.fork (.fork
      (.leaf 0x168f252c8a1) (.leaf 0x18bf)) (.fork (.leaf 0x99b4e87)
      (.leaf 0xf5f3d00c5b2d1485b))))) (.fork (.fork (.fork (.fork (.leaf 0x3978e5c3968e58)
      (.leaf 0x27c764a5913)) (.fork (.leaf 0xa43ca8b) (.leaf 0x8ef23b28ea0e51))) (.fork (.fork
      (.leaf 0x2a14931) (.leaf 0x6a21a7e69d0f5f32d0b60)) (.fork (.leaf 0x4924e4f)
      (.leaf 0x17c459c0fcc3d7cd1232649c3)))) (.fork (.fork (.fork (.leaf 0xa48691f)
      (.leaf 0xa466917)) (.fork (.leaf 0xa43cbd3)
      (.leaf 0x291d69c992259d8c602a70a8926f494621bc14d))) (.fork (.fork (.leaf 0x99c493b)
      (.leaf 0xa4a691a9f10e8f316ca9e270c86f04e4124)) (.fork (.leaf 0x69ccf5f)
      (.leaf 0x9f3ca8a24d0869))))))

/-- A part of `db6_1`. -/
def db6_1_5 : Bank ℕ :=
  .fork db6_1_3 db6_1_4

/-- A part of `db6_1`. -/
def db6_1_6 : Bank ℕ :=
  .fork db6_1_2 db6_1_5

/-- A part of `db6_1`. -/
def db6_1_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca)
      (.leaf 0x166a3f34d153268c982f24b442d0889c)) (.leaf 0x7e94fb9)) (.fork (.leaf 0x24ec931)
      (.leaf 0xe8f316ca9c2520127))) (.fork (.fork (.leaf 0x2a54145) (.leaf 0x15224f3927a4498935))
      (.fork (.leaf 0x3d0cc9d) (.leaf 0x292b64e5934647991864117cb5a4967659d166e2d148a021bc14d))))
      (.fork (.fork (.fork (.leaf 0x3d60f563d50f52) (.leaf 0x68ada17)) (.fork (.leaf 0xe412e54b0d)
      (.leaf 0x3968bb2297890a))) (.fork (.fork (.leaf 0x2f3c84b) (.leaf 0x99f267299a0fb93438bba))
      (.fork (.leaf 0x5854e1d) (.leaf 0xfcc326485b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d44b4d) (.leaf 0x1d1159bd61b)) (.fork (.leaf 0x69cca87) (.leaf 0x64b4145))) (.fork
      (.fork (.leaf 0x1a6b04bc0c1) (.leaf 0x3f40fc63ef0dbf270886e)) (.fork (.leaf 0x1e6d34a4cd5)
      (.leaf 0xa922a40a8e)))) (.fork (.fork (.fork (.leaf 0x6f55bd3) (.leaf 0x8986253)) (.fork
      (.leaf 0x682cb67) (.leaf 0xe3438c8cd23300a2a28608d6234084b))) (.fork (.fork
      (.leaf 0x193325148b1) (.leaf 0x1235)) (.fork (.leaf 0xa454e87) (.leaf
      (words [0xbd251c8cc216c84b, 0xa882a10a3628809, 0xa5ce343488b072a7, 0x674c9ba864a0fcb3,
      0xa441e8]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0x8bb))
      (.leaf 0xa48cfcd)) (.fork (.leaf 0x445c9c9) (.leaf 0x6831a0a6821a04))) (.fork (.fork
      (.leaf 0x13e30534091) (.leaf 0x3388cd83338cc4)) (.fork (.leaf 0x17b53454ca3)
      (.leaf 0xdb932d8b4422fc86f)))) (.fork (.fork (.fork (.leaf 0x5ec57af) (.leaf 0x26697475cff))
      (.fork (.leaf 0x16612f04b45) (.leaf 0xfcd349c869))) (.fork (.fork (.leaf 0x1267)
      (.leaf 0x98)) (.fork (.leaf 0x7ed4e37) (.leaf 0xfbc3edcc993184bd32c1c9322154139))))) (.fork
      (.fork (.fork (.fork (.leaf 0x332ccc9) (.leaf 0x27c15f457bf)) (.fork (.leaf 0x22832a6ca4b)
      (.leaf 0x139c4920903))) (.fork (.fork (.leaf 0x251504e4111) (.leaf 0x14c0508138)) (.fork
      (.leaf 0x9a0cd15) (.leaf 0x27bf2a28855)))) (.fork (.fork (.fork (.leaf 0x99be66d)
      (.leaf 0xa486679)) (.fork (.leaf 0x224f2eecb9d) (.leaf 0x210c7ee1bbc3f40fc32f50a9d215411b)))
      (.fork (.fork (.leaf 0x841c8ed) (.leaf 0x292b9a00a992528948)) (.fork (.leaf 0x5f54f4b)
      (.leaf 0x27ce7991d104f8928e3f38fc43a38bc1))))))

/-- A part of `db6_1`. -/
def db6_1_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8) (.leaf 0x1fa5))
      (.leaf 0x999cfbd)) (.fork (.leaf 0x29849af) (.leaf 0xb502d38b4c))) (.fork (.fork
      (.leaf 0x21407b) (.leaf 0x69599025eb965a)) (.fork (.leaf 0x32b4c99) (.leaf 0x1d29)))) (.fork
      (.fork (.fork (.leaf 0x12964a512924a4128e) (.leaf 0x6a0da73)) (.fork (.leaf 0x4a14b25)
      (.leaf 0x226e84c0e9a3a18e832a2894a24cc90b2404142))) (.fork (.fork (.leaf 0x38d48e5)
      (.leaf 0xf363238b3a2798099)) (.fork (.leaf 0x64cce9b) (.leaf 0x3d78f4036e49c3))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f4cbcf) (.leaf 0x5a0d679)) (.fork (.leaf 0x28d4a2b)
      (.leaf 0x7eec12f))) (.fork (.fork (.leaf 0x1fb904c40e9) (.leaf 0x89822568930e49)) (.fork
      (.leaf 0x8eecd27) (.leaf 0xa4827cc99e0e8b)))) (.fork (.fork (.fork
      (.leaf 0x2254894a250893a24c) (.leaf 0x8f563cb)) (.fork (.leaf 0x1bc7)
      (.leaf 0xa46e9106a18fc334a0d222a7412f))) (.fork (.fork (.leaf 0x1bcf24dc8c5)
      (.leaf 0x27d29f227be94223a0893210c7ee1e5073f1bbc3f40fce3f10fb936e0127)) (.fork
      (.leaf 0x165d3ee4f41) (.leaf 0xf402d14a8b04e412e)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a2ca85) (.leaf 0x6465671)) (.fork (.leaf 0x17b7) (.leaf 0x4a24145))) (.fork (.fork
      (.leaf 0x178503cc0af) (.leaf 0x164e591163a58c0c9b)) (.fork (.leaf 0x1a63346ccb7)
      (.leaf 0x267799ba6683ee4d143438bbf)))) (.fork (.fork (.fork (.leaf 0x64ed939)
      (.leaf 0x29297a25e6b)) (.fork (.leaf 0x5de4b51) (.leaf 0x27d13f0ca9d26bc12f))) (.fork (.fork
      (.leaf 0x167724d48a1) (.leaf 0x8d3)) (.fork (.leaf 0x9424e5f) (.leaf 0x3d00b45228085b)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3900e3e38f0e3a) (.leaf 0x267d64d5903)) (.fork
      (.leaf 0x9f0ca8b) (.leaf 0x17985e38ca5))) (.fork (.fork (.leaf 0x53c13b)
      (.leaf 0x5f797d45f28f4d)) (.fork (.leaf 0x42e4e15)
      (.leaf 0xa47290e9999a6d5a1968459bcfcf3ef0d193448c612d90b462d10a9e2a70851)))) (.fork (.fork
      (.fork (.leaf 0xa45e911) (.leaf 0x9f3e7bd)) (.fork (.leaf 0x2f3cbc5) (.leaf 0xbcb))) (.fork
      (.fork (.leaf 0x251f24ec909) (.leaf 0xe8a36e0b0d2a6ca88295894724d0851053c145)) (.fork
      (.leaf 0x1a5b3eecf63) (.leaf 0x4e011b))))))

/-- A part of `db6_1`. -/
def db6_1_9 : Bank ℕ :=
  .fork db6_1_7 db6_1_8

/-- A part of `db6_1`. -/
def db6_1_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x514143) (.leaf 0x59f8fcd3ef0f53227011b))
      (.leaf 0x8e84fb7)) (.fork (.leaf 0xb9929049a5) (.leaf 0xa470fc43a2cdb9316c145049c11b)))
      (.fork (.fork (.leaf 0x33640e1) (.leaf 0x32e8cb03298c9c31809af)) (.fork (.leaf 0x11213494c71)
      (.leaf 0x2922a438fcf2f50bd0)))) (.fork (.fork (.fork (.leaf 0x3f18fc43f08fc0)
      (.leaf 0x27c769fda61)) (.fork (.leaf 0x3d84b67) (.leaf 0x2254893cd272e708f4))) (.fork (.fork
      (.leaf 0xcb722fc85b) (.leaf 0xa49a91ca448fcd3490bd0)) (.fork (.leaf 0x5f54e8b)
      (.leaf 0x3f30c99))))) (.fork (.fork (.fork (.fork (.leaf 0x2ea4ba7) (.leaf 0x26815a45661))
      (.fork (.leaf 0x28eca1d) (.leaf 0x6f7414d))) (.fork (.fork (.leaf 0x3ac0d7)
      (.leaf 0x7461d0e7410e1d28988d2)) (.fork (.leaf 0x212b) (.leaf 0x9f4c14f)))) (.fork (.fork
      (.fork (.leaf 0x79dde71) (.leaf 0x947e3cb)) (.fork (.leaf 0x1a6f2f4cb67)
      (.leaf 0xd10318485b))) (.fork (.fork (.leaf 0x1a7f24ec8b9) (.leaf 0x1253)) (.fork
      (.leaf 0x48fcf21) (.leaf 0xf5e3280b622d308a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2898a242888a20) (.leaf 0xb07)) (.leaf 0x4f8d3d1)) (.fork (.leaf 0x166d)
      (.leaf 0x89ca27089ba26c))) (.fork (.fork (.leaf 0x161d03840a3) (.leaf 0x7f11e707471bc8))
      (.fork (.leaf 0x1917348ccab) (.leaf 0x7e91ba869a8fcc36e0c982f00b4422e011b)))) (.fork (.fork
      (.fork (.leaf 0x190864199046409900) (.leaf 0x74c5d27)) (.fork (.leaf 0x59fcb49)
      (.leaf 0x3a60e8e3a0cdb8349ca88))) (.fork (.fork (.leaf 0x22c489d) (.leaf 0xb7)) (.fork
      (.leaf 0x21333a6ce3d) (.leaf 0xfb92efc869))))) (.fork (.fork (.fork (.fork (.leaf 0x349cd23)
      (.leaf 0x68758c5)) (.fork (.leaf 0x252f2a7ca5f) (.leaf 0x1a4a5938a61))) (.fork (.fork
      (.leaf 0x27bf04ec127) (.leaf 0x4fa93e04f58f2b3220b34)) (.fork (.leaf 0xa464d29)
      (.leaf 0x1e8674c9bc832f894724f48e3)))) (.fork (.fork (.fork (.leaf 0x9f0e7bd)
      (.leaf 0xa43e7bb)) (.fork (.leaf 0x945cbb3) (.leaf 0x8430fd03f0cfb936e0bc12c18a9c))) (.fork
      (.fork (.leaf 0x226f24cc8f7) (.leaf 0x2922a43a6683f10fbc36e4d152ee814d)) (.fork
      (.leaf 0x6494f57) (.leaf 0x9a0267c99e965a3f40fb836e0d122ef885104e012f))))))

/-- A part of `db6_1`. -/
def db6_1_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e88f823d88f4) (.leaf 0xf3f))
      (.leaf 0x9f14fc3)) (.fork (.leaf 0x3a64a9d) (.leaf 0x584160e5831608))) (.fork (.fork
      (.leaf 0x123503cc087) (.leaf 0x6a0992e5f696863a38a8f)) (.fork (.leaf 0x167334a4c9b)
      (.leaf 0xa48a91c3f3cfbc3d78f423a28db934a0d1c3290a9c2a28948216c11b)))) (.fork (.fork (.fork
      (.leaf 0x599d665) (.leaf 0x291d6f55bc1)) (.fork (.leaf 0x583cb47)
      (.leaf 0xfcd3a28e83349ca8a269493221a4145))) (.fork (.fork (.leaf 0xf5322bc869)
      (.leaf 0x3ef0d142f0011b)) (.fork (.leaf 0x1bd53a34e15) (.leaf
      (words [0xb822848692154139, 0xc8e423688d023188, 0xd24b07252493624c, 0x53264bbe2d90b502,
      0x7663a08e143470d1, 0xeda5664d99185dc1, 0x99a1e8674c9cfc69, 0x266f])))))) (.fork (.fork
      (.fork (.fork (.leaf 0x326cc99) (.leaf 0x69dd7cf)) (.fork (.leaf 0x841ca41)
      (.leaf 0x8f0c13b))) (.fork (.fork (.leaf 0x226104bc0ff) (.leaf 0xa43a7ba9998e85)) (.fork
      (.leaf 0x3464d0f) (.leaf 0x27d29efa3a08931fb87941cfc6ef0fd03f38fc43ee4db8)))) (.fork (.fork
      (.fork (.leaf 0x23d08f3a3cc8f2a3c8) (.leaf 0x9f2e671)) (.fork (.leaf 0x1e6f)
      (.leaf 0x1fc479f1d286f20e8e3a18e843488d0e3184a9d28b8a2424f485b))) (.fork (.fork
      (.leaf 0x799c8d7) (.leaf 0x1e7c74a1bdc6f20a9128dc9af)) (.fork (.leaf 0x5a44f45)
      (.leaf 0x3d00b45)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c34b07)
      (.leaf 0x6a1d691)) (.fork (.leaf 0x1915) (.leaf 0x5a04145))) (.fork (.fork
      (.leaf 0x18f704440b9) (.leaf 0x94823cc89e2124)) (.fork (.leaf 0x6a1ccbb)
      (.leaf 0x1a615a4168a59f167a3f0cf553448c992f18b582a209a5)))) (.fork (.fork (.fork
      (.leaf 0x69b5a6b) (.leaf 0x94ae12f)) (.fork (.leaf 0x632cb5b) (.leaf
      (words [0x2928909312340127, 0xfce3f10fb936e0d, 0x409d0073f1bc86ef, 0x47ee1d3274a1d047,
      0x67399ae3a08931fc, 0x291f9f4a7c89efa])))) (.fork (.fork (.leaf 0x5f0c8a5) (.leaf 0x18cf))
      (.fork (.leaf 0x99ece9b)
      (.leaf 0x5a4167c59d8f603d7cf423cf8db83490c9a3168bd42f38b4f2d14a8a26a494a))))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a40e8e3a30e8a) (.leaf 0x2917649591b)) (.fork (.leaf 0xa49ca9b)
      (.leaf 0x3c80c782c909d0))) (.fork (.fork (.leaf 0xb492274851) (.leaf 0x74c1d267470cc8))
      (.fork (.leaf 0x4dace1d) (.leaf 0xa47290e9ef8fcc3a54e833448d102a78a9c2a249bd214414d))))
      (.fork (.fork (.fork (.leaf 0x22ac0af) (.leaf 0xa49691b)) (.fork (.leaf 0x3234c5b) (.leaf
      (words [0x8926f494b252086f, 0xc9a3258a9c2a64a, 0x494cb832d0cae329, 0xe3f44fc33ee4e953,
      0x7d45f397b059d966, 0xc992264117e65f79, 0xa44666f69c9a6a64, 0x292b])))) (.fork (.fork
      (.leaf 0x9eec937) (.leaf 0x2928a48a7c49f0a68099e8e8f3a0ca9e2a7094821a414d0514124)) (.fork
      (.leaf 0x6a1cf5f) (.leaf 0x36e0bbf22fc11b))))))

/-- A part of `db6_1`. -/
def db6_1_12 : Bank ℕ :=
  .fork db6_1_10 db6_1_11

/-- A part of `db6_1`. -/
def db6_1_13 : Bank ℕ :=
  .fork db6_1_9 db6_1_12

/-- A part of `db6_1`. -/
def db6_1_14 : Bank ℕ :=
  .fork db6_1_6 db6_1_13

/-- A part of `db6_1`. -/
def db6_1_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0xdb82ef8935228411b))
      (.leaf 0x7944fb7)) (.fork (.leaf 0xa46c93b) (.leaf 0xf603d70cb9))) (.fork (.fork
      (.leaf 0x28c40e1) (.leaf 0x14f04e7124843d0903)) (.fork (.leaf 0x3a04c5b)
      (.leaf 0xa4ada7264d191e59d8db83448bbe2a2414d)))) (.fork (.fork (.fork
      (.leaf 0x3d38f4c3d28f48) (.leaf 0x64e5929)) (.fork (.leaf 0x348cbcf)
      (.leaf 0x38c8cde28d88e2))) (.fork (.fork (.leaf 0xbb3243c851) (.leaf 0x94ba5249468bb6))
      (.fork (.leaf 0x534ce33) (.leaf 0x3490855))))) (.fork (.fork (.fork (.fork (.leaf 0x2d24b45)
      (.leaf 0x58bd61b)) (.fork (.leaf 0x6884a2f) (.leaf 0x643c127))) (.fork (.fork
      (.leaf 0x1a2503a40c1) (.leaf 0x3f28fc03ed8db926f0868)) (.fork (.leaf 0x1d13348ccc9)
      (.leaf 0x17c459c0fcd3d7c9c3)))) (.fork (.fork (.fork (.leaf 0x6a3da8d) (.leaf 0x942e261))
      (.fork (.leaf 0x64a4b57) (.leaf 0xa4aa91aa45e7ce6a18fce3f0cfba3a1cd292f38a9d24c4851053c12f)))
      (.fork (.fork (.leaf 0x192724dc8b1) (.leaf 0x18c9)) (.fork (.leaf 0x9f3ce97)
      (.leaf 0xa441fc47ee4fcb3a5ce8d3488c612f38a18251c93e216c14f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x24dc935) (.leaf 0x8a1)) (.leaf 0xa47cfcf)) (.fork (.leaf 0x3f449c3)
      (.leaf 0x63318ca63198c4))) (.fork (.fork (.leaf 0x13bf049c091)
      (.leaf 0x23808d623308c221a084b)) (.fork (.leaf 0x5a4cc9d)
      (.leaf 0x267469fd7b05970fc436e4a9c2a488b8212c11a)))) (.fork (.fork (.fork (.leaf 0x5a4568d)
      (.leaf 0x744dcfd)) (.fork (.leaf 0x58bcb47) (.leaf
      (words [0xc629789a82428145, 0x4fc4396cd273470b, 0x9da25f894e1083f3, 0xe948651b94323b08,
      0x7d49f4a7be9a0267, 0x2])))) (.fork (.fork (.leaf 0x24d486f) (.leaf 0x9d7)) (.fork
      (.leaf 0x796ce27) (.leaf 0x291c3ef4e973a34c993184b632c1c9c324ec8a121a4139))))) (.fork (.fork
      (.fork (.fork (.leaf 0x32e4cb7) (.leaf 0x26815f957b3)) (.fork (.leaf 0x8984a4d)
      (.leaf 0x136a48588d1))) (.fork (.fork (.leaf 0x24f7046c111) (.leaf 0xa49a7d299f8e972a68946))
      (.fork (.leaf 0x99ecd0f) (.leaf 0x27d564e590c)))) (.fork (.fork (.fork (.leaf 0x99ae669)
      (.leaf 0xa466673)) (.fork (.leaf 0x846cb95) (.leaf 0xe5c3960e3e38e8b0d2694851))) (.fork
      (.fork (.leaf 0x24048ed) (.leaf 0x6a21a7264e968c59d8f533a50cae2d68a9e2a70a89)) (.fork
      (.leaf 0x5f2cf4b) (.leaf 0xfbb2f0011b))))))

/-- A part of `db6_1`. -/
def db6_1_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a88a822988a4) (.leaf 0xfbd))
      (.leaf 0x3f44fbd)) (.fork (.leaf 0xce328dc9af) (.leaf 0xa2e28b0a2a))) (.fork (.fork
      (.leaf 0x3d640b9) (.leaf 0x1a2c636178458c0a43)) (.fork (.leaf 0x54d4c93) (.leaf 0x1681))))
      (.fork (.fork (.fork (.leaf 0x126e49b126a49a1266) (.leaf 0x29196a0da6d)) (.fork
      (.leaf 0x44ecb1d) (.leaf 0x94b23c23a68e863a0cb9e2a2894a24cc8f723b4145))) (.fork (.fork
      (.leaf 0x252c85b) (.leaf 0xdbe270886e)) (.fork (.leaf 0x64a4e8b) (.leaf 0xfb8344cbc0)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2f24bc5) (.leaf 0x29195a0d671)) (.fork (.leaf 0x73f4a23)
      (.leaf 0x7a1c14f))) (.fork (.fork (.leaf 0x1e7d05140e1) (.leaf 0x844a10883f8e3d29088ee))
      (.fork (.leaf 0x8e9cd15) (.leaf 0x17c45ec08a6)))) (.fork (.fork (.fork (.leaf 0x846e119)
      (.leaf 0x27bf8f063ab)) (.fork (.leaf 0x6ef4bd1) (.leaf
      (words [0x942a489bd2500127, 0x8d123440d0e2ee8a, 0xf44fce3f0ce8b3a0, 0xa47a90e9f227be3,
      0x292])))) (.fork (.fork (.leaf 0x6ef48c5) (.leaf 0x1645)) (.fork (.leaf 0x5824f41)
      (.leaf 0x3d78f402d1412e)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca5f)
      (.leaf 0x5f8d68b)) (.fork (.leaf 0x5a44a9d) (.leaf 0x44ec14f))) (.fork (.fork
      (.leaf 0x175d032c0af) (.leaf 0xe5a3940e4638f0c5b)) (.fork (.leaf 0x1a593444cb7)
      (.leaf 0x69d19205f316783a00a8a)))) (.fork (.fork (.fork (.leaf 0x64c592f)
      (.leaf 0x291179c5e67)) (.fork (.leaf 0x5dbcb51) (.leaf 0x99f5a863ee4bbd2a7414d))) (.fork
      (.fork (.leaf 0x59ac8a1) (.leaf 0x18b1)) (.fork (.leaf 0x23db3a6ce51)
      (.leaf 0x27be5a4167c59d8f5f3444c9a2f50b672d3cb45228012f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x38b0e2a38a0e26) (.leaf 0x6435903)) (.fork (.leaf 0x9eeca85)
      (.leaf 0x3978e4036f8c5b))) (.fork (.fork (.leaf 0x2925053412f)
      (.leaf 0x5f997dc5f48f493298b52)) (.fork (.leaf 0x3f3cdbf)
      (.leaf 0x290e9998fcf3ef0e5c38f8d193448bbe2c34a9e2a70851)))) (.fork (.fork (.fork
      (.leaf 0x2916a452912a44290e) (.leaf 0x9f1e7bd)) (.fork (.leaf 0x99f4bbb)
      (.leaf 0x27c83a34e8a36e0bd22f00a9c2a2094824c893021bc145))) (.fork (.fork (.leaf 0x942490b)
      (.leaf 0x3f00d15316cbd42f48bbe)) (.fork (.leaf 0x692cf5f) (.leaf 0x27ce3f14d28344885b))))))

/-- A part of `db6_1`. -/
def db6_1_17 : Bank ℕ :=
  .fork db6_1_15 db6_1_16

/-- A part of `db6_1`. -/
def db6_1_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e)
      (.leaf 0x267669ecfcd3d04b632c1c11b)) (.leaf 0x895cfc1)) (.fork (.leaf 0x28949a5)
      (.leaf 0x291c3f10e8b36e4bd22f04145049c11b))) (.fork (.fork (.leaf 0x3224091)
      (.leaf 0x2d98b5c2d48b482c309a5)) (.fork (.leaf 0x3f3cd29) (.leaf
      (words [0x4522e08a421bc855, 0xf4236e0b642d68b, 0x9d8f603d78f563d5, 0x264d191e5f797d45,
      0x1a7]))))) (.fork (.fork (.fork (.leaf 0x3ef4fb7) (.leaf 0x27bb69e5a61)) (.fork
      (.leaf 0x3d14b47) (.leaf 0x23a23f34fbd349c901))) (.fork (.fork (.leaf 0xca522a485b)
      (.leaf 0xa49291aa440fcb3488bce)) (.fork (.leaf 0x5e64e4f)
      (.leaf 0x64117b85ec166e5990fcc3470c99))))) (.fork (.fork (.fork (.fork (.leaf 0x2e64b95)
      (.leaf 0x267f5a2d65b)) (.fork (.leaf 0x6a3ca9d) (.leaf 0x6ecc127))) (.fork (.fork
      (.leaf 0x1bbd04c40cb) (.leaf 0x69c1a6669708be)) (.fork (.leaf 0x8434d29) (.leaf 0x99d411d))))
      (.fork (.fork (.fork (.leaf 0x1e6c79a9e687999e64) (.leaf 0x89de26d)) (.fork
      (.leaf 0x1a652f24b67) (.leaf
      (words [0x1a28588d0212c12f, 0x4bd42a1ca2e28a8a, 0x418e973a1cd29344, 0x79f55fae7e91e547,
      0x2925a46a91])))) (.fork (.fork (.leaf 0x1a7324cc8bf) (.leaf 0x163b)) (.fork
      (.leaf 0x3a6ce87) (.leaf
      (words [0x8a251089a216c14d, 0xc982f50bce2d30a, 0xd80f5e3d00e8e36e, 0xe5f1168a59b8fce3,
      0xa8664d192864797d, 0xa471]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27349c7) (.leaf 0xd13)) (.leaf 0x27d54fa53c1)) (.fork (.leaf 0x583ca1d)
      (.leaf 0x7a01e7e79f1e7a))) (.fork (.fork (.leaf 0x2e40a5) (.leaf 0x7ed9e627439bba3f18bc7))
      (.fork (.leaf 0x19053444cad) (.leaf 0x64e99386484f5332b8b5a)))) (.fork (.fork (.fork
      (.leaf 0x17e65f917e25f817de) (.leaf 0x292974d5d17)) (.fork (.leaf 0x16732f4cb49)
      (.leaf 0xa4923c289ba10d3968d27297893b))) (.fork (.fork (.leaf 0x54dc94b) (.leaf 0xca7))
      (.fork (.leaf 0x8434e41) (.leaf
      (words [0x1a267c8bf22bc869, 0xb5b2c1ca9c28e0a, 0xa10e813464cb72ef, 0x65a496833ef0fb73,
      0x7e25f4d7af5dc176, 0xa9a84698da1e6851, 0x27ce9efa7ba99])))))) (.fork (.fork (.fork (.fork
      (.leaf 0x346cd19) (.leaf 0x5f7d7cd)) (.fork (.leaf 0x9424a63) (.leaf 0x1a225898a39))) (.fork
      (.fork (.leaf 0x267b053411d) (.leaf 0x4a5928c4a08f2131f8b2a)) (.fork (.leaf 0xa43cd29)
      (.leaf 0x29257a19d326ea0e9738d0e1d3378c612c1ca36251c8d0216c84b)))) (.fork (.fork (.fork
      (.leaf 0x9a0e681) (.leaf 0x9a0e66f)) (.fork (.leaf 0x8f0cba9)
      (.leaf 0x9f393d249f8fcd3f0cd10316cbc12c18a9224ec8690534131))) (.fork (.fork (.leaf 0x242c8f7)
      (.leaf 0x9efca8a2154127)) (.fork (.leaf 0x19193f34f55) (.leaf 0x36e4bc004bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x238c8e1) (.leaf 0xfcd36e0b07))
      (.leaf 0x3f2cfc1)) (.fork (.leaf 0x3a14a8b) (.leaf 0xf4c3d28f48))) (.fork (.fork
      (.leaf 0x113d053407b) (.leaf 0x1a7264797ca59d8a89)) (.fork (.leaf 0x1667346cc99)
      (.leaf 0x5f50fc536e4b4422fc86f)))) (.fork (.fork (.fork (.leaf 0x1660597965c5969658)
      (.leaf 0x79cdbcb)) (.fork (.leaf 0x2d64b45) (.leaf
      (words [0x48251c94424f8869, 0x8a942a289a926949, 0xa6ce8d3a0cd272a7, 0x94a23cc89e0fcd3,
      0x9a0e67])))) (.fork (.fork (.leaf 0xf41228486f) (.leaf 0xe402e60a4423c00f3)) (.fork
      (.leaf 0x3874e13) (.leaf 0x7a1961a3264b4924cc8e423648c62284869))))) (.fork (.fork (.fork
      (.fork (.leaf 0x324cc8f) (.leaf 0x649d7cb)) (.fork (.leaf 0x2924a3f) (.leaf 0x89e4145)))
      (.fork (.fork (.leaf 0x212d05340f3) (.leaf 0xa4427bc99a0e832a10930)) (.fork (.leaf 0x943cd27)
      (.leaf 0x2928a47a9143f34bd2)))) (.fork (.fork (.fork (.leaf 0x8eee3b7) (.leaf 0x9ef6669))
      (.fork (.leaf 0x795cbbf) (.leaf 0x1fc47a19e7c74c9d283a5ce8d3854c61))) (.fork (.fork
      (.leaf 0x1d1f24cc8cf) (.leaf 0x11173f0cd1b2c709c8)) (.fork (.leaf 0x5a24f43)
      (.leaf 0xe983a58b07)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a74a9b)
      (.leaf 0x69b5671)) (.fork (.leaf 0x5f94a9f) (.leaf 0x596c11b))) (.fork (.fork
      (.leaf 0x18bf035c0b9) (.leaf 0x25088ed22608430d27)) (.fork (.leaf 0x6a14cbb)
      (.leaf 0x599cfc336e0d113264bd42d108a0)))) (.fork (.fork (.fork (.leaf 0x698da61)
      (.leaf 0x8ed610f)) (.fork (.leaf 0x5f7cb4f) (.leaf 0x27d16a18fc32a7412f))) (.fork (.fork
      (.leaf 0x22ec8a7) (.leaf 0x122b)) (.fork (.leaf 0x99dce8f) (.leaf 0xf5f3d10f402d1485b)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a1ce81) (.leaf 0x27d164cd913)) (.fork (.leaf 0xa464a93)
      (.leaf 0x5f997dc5f48f4b))) (.fork (.fork (.leaf 0x2ca4851) (.leaf 0x6a21a7e69d0f6332d0b60))
      (.fork (.leaf 0x4a14e8b) (.leaf
      (words [0x9c2a249bd229c14d, 0x8e8a3438c992c34a, 0xee4f5f3d24f3e3a3, 0x364897b85ec16863,
      0xa4a291e99d1a6]))))) (.fork (.fork (.fork (.leaf 0xa4ae925) (.leaf 0xa48e919)) (.fork
      (.leaf 0xa484bd5) (.leaf 0x166e5968fc33d7c86f))) (.fork (.fork (.leaf 0x99fc947)
      (.leaf 0x9f1267a99ca6663a3cd143438a8e252894821bc14d0514124)) (.fork (.leaf 0x6a14f61)
      (.leaf 0x29169f2a67c99d0fcd3ef4e973a34e8a2a70a98252094424f8131))))))

/-- A part of `db6_1`. -/
def db6_1_20 : Bank ℕ :=
  .fork db6_1_18 db6_1_19

/-- A part of `db6_1`. -/
def db6_1_21 : Bank ℕ :=
  .fork db6_1_17 db6_1_20

/-- A part of `db6_1`. -/
def db6_1_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2)
      (.leaf 0x79b1e6a69ada1e6829a045820db832dcb47227411b)) (.leaf 0x83e4fb9)) (.fork
      (.leaf 0x26a499f) (.leaf 0x27d03f14d27316ca9c04bc127))) (.fork (.fork (.leaf 0x2d4c0af)
      (.leaf 0x54e13e44a4113c3a50947)) (.fork (.leaf 0x3d84cb9)
      (.leaf 0x64d16925a0167659d0f423d00cad2d148b1228086f)))) (.fork (.fork (.fork
      (.leaf 0x3d88f603d78f5c) (.leaf 0x266969cda59)) (.fork (.leaf 0x2efcb0d)
      (.leaf 0x22603f34fbd349cd112eeca4c23e011b))) (.fork (.fork (.leaf 0x31cc85b)
      (.leaf 0x99ea6709998fbb)) (.fork (.leaf 0x59dce85)
      (.leaf 0x69c99285f297c459d96703f30f603d78b6422ec8ae2284855))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d6cb59) (.leaf 0x1fd15a0d627)) (.fork (.leaf 0x69eca89) (.leaf 0x69ac12f))) (.fork
      (.fork (.leaf 0x1a7f050c0c1) (.leaf 0x59c1666597089c)) (.fork (.leaf 0x1fb934a4cdd)
      (.leaf 0xe8e3a30e8a)))) (.fork (.fork (.fork (.leaf 0x1d187459d147449d10)
      (.leaf 0x267789f6253)) (.fork (.leaf 0x68a4b67)
      (.leaf 0xa495e8674c9bb26ea0e9738d0e333874b07234084b))) (.fork (.fork (.leaf 0x1a2123648bf)
      (.leaf 0xfd)) (.fork (.leaf 0xa484e8f)
      (.leaf 0x6ea0fcb3d78e343860cbe2f40b4528d8a20230c8a121a085b053012f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x252c945) (.leaf 0xf43)) (.leaf 0x49a5115)) (.fork
      (.leaf 0x127d2a149d1) (.leaf 0x6971a5a6961a56))) (.fork (.fork (.leaf 0x14f10424099)
      (.leaf 0x162658716125820b47)) (.fork (.leaf 0x5f54ca1) (.leaf 0x3d78f4236e4b622d10b07))))
      (.fork (.fork (.fork (.leaf 0x5f157c3) (.leaf 0x27cb74add0f)) (.fork (.leaf 0x165f2efcb49)
      (.leaf 0x266c3f34d27))) (.fork (.fork (.leaf 0x4a54949) (.leaf 0xb35)) (.fork
      (.leaf 0x1fdb3a5ce33) (.leaf 0x3d00caa3260b642d4099f22b88a4))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3450d123440d0e) (.leaf 0x27d15f7d7bf)) (.fork (.leaf 0x8ed4a53)
      (.leaf 0x32e8c9c31809af))) (.fork (.fork (.leaf 0x266704ec11b)
      (.leaf 0x2a60a8e2a109bd26a099e)) (.fork (.leaf 0x9eecd1d) (.leaf 0x3f04d1d)))) (.fork (.fork
      (.fork (.leaf 0x99e6673) (.leaf 0xa4ae683)) (.fork (.leaf 0x89bcb9f)
      (.leaf 0x2a78a8a270c94a24d08690534145))) (.fork (.fork (.leaf 0x84348f1)
      (.leaf 0x292b9a01a8869c993a64c99225f997de5a316763a50a9c2a2494a251886f)) (.fork
      (.leaf 0x62ecf53) (.leaf 0x53413904bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c623108c2) (.leaf 0x1a6b))
      (.leaf 0x99e4fbb)) (.fork (.leaf 0x2a149a9) (.leaf 0xc7c31e8c78))) (.fork (.fork
      (.leaf 0x10cd038407b) (.leaf 0x698990e5ee9666)) (.fork (.leaf 0x16213354c99)
      (.leaf 0xfc536e4d282d10a9c2a488bf21bc12f)))) (.fork (.fork (.fork (.leaf 0x4f853df)
      (.leaf 0x6a25a73)) (.fork (.leaf 0x4f94b2f) (.leaf
      (words [0x87269490223f88ec, 0xd0e2f04a942a48a, 0xa34e833918d27345, 0x68f323c289e226e3,
      0x267094a23d])))) (.fork (.fork (.leaf 0x3a14937) (.leaf 0xf5232a8b5622b80b9)) (.fork
      (.leaf 0x692ce5b) (.leaf 0x3d78cb62d90b622d80851))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f54bd3) (.leaf 0x5a2d679)) (.fork (.leaf 0x79a4a2d) (.leaf 0x83ec11b))) (.fork
      (.fork (.leaf 0x3f40f3) (.leaf 0x8ef23b28ea0e512960904)) (.fork (.leaf 0x23d3)
      (.leaf 0x530138)))) (.fork (.fork (.fork (.leaf 0x227289c226e89b226a) (.leaf 0x266d946e4fb))
      (.fork (.leaf 0x741cbc5) (.leaf
      (words [0x4424e886f212812f, 0x4db834a4a2e28909, 0x409bc86ef0fc43ee, 0x674c9d187419d047,
      0xfb87a19e7c7961e5, 0xf666b8e8224c7f11, 0xa4a67d29f227be99])))) (.fork (.fork
      (.leaf 0x235c8cd) (.leaf 0x27d49f2a7c03f10d1c3460127)) (.fork (.leaf 0x16673f0cf41)
      (.leaf 0xd122f5093c24d48692154138)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a50a922a40a8e) (.leaf 0x64c5689)) (.fork (.leaf 0x5f2ca8b) (.leaf 0x4f74145)))
      (.fork (.fork (.leaf 0x17c504c40af) (.leaf 0x93da3a2893a0fa3ed8d0f)) (.fork
      (.leaf 0x1a6d3494cb7) (.leaf 0x69a8fc33ee4c982d108b8)))) (.fork (.fork (.fork
      (.leaf 0x1a2a68a1a266891a22) (.leaf 0x7a15e7b)) (.fork (.leaf 0x17c72f4cb51)
      (.leaf 0x99dda8669f16803f0cd292f1cb602d08b0c2a749a5216c127))) (.fork (.fork
      (.leaf 0x168524f489d) (.leaf 0x10c3)) (.fork (.leaf 0x252f3a6ce5b)
      (.leaf 0xa48a91859fd65a3f30fba3ee0f5f26f0868))))) (.fork (.fork (.fork (.fork
      (.leaf 0x391ce45) (.leaf 0x645d90d)) (.fork (.leaf 0x9f3ca9f) (.leaf 0x7461d0e7410e1f)))
      (.fork (.fork (.leaf 0x26f4869) (.leaf 0x64e192e6490f5532b8b5a)) (.fork (.leaf 0x44ece97)
      (.leaf 0x3460bc9)))) (.fork (.fork (.fork (.leaf 0xa47691b) (.leaf 0x9f467c7)) (.fork
      (.leaf 0x9f3cbc7) (.leaf 0xdb82f00b062a7094821a0139))) (.fork (.fork (.leaf 0x252f251c90f)
      (.leaf 0x27d69f327c23f18fc43478bca)) (.fork (.leaf 0x1a653f14f63)
      (.leaf 0x3f38bc0216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_24 : Bank ℕ :=
  .fork db6_1_22 db6_1_23

/-- A part of `db6_1`. -/
def db6_1_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214484b) (.leaf 0x2ef811b))
      (.leaf 0x8ed4fcb)) (.fork (.leaf 0x2a2c9a5) (.leaf 0x3900b952694851))) (.fork (.fork
      (.leaf 0x388c0d7) (.leaf 0x3d88f583d38f4436f89bd)) (.fork (.leaf 0x323cc7b)
      (.leaf 0x69a8fcf3ee0f4136e48b8)))) (.fork (.fork (.fork (.leaf 0x3f1cfc3)
      (.leaf 0x27cf6a3da63)) (.fork (.leaf 0x3ef4bbf) (.leaf 0x8eea3b38e98e4e2958902))) (.fork
      (.fork (.leaf 0x23bc85b) (.leaf 0xa49291aa440fd13488bce)) (.fork (.leaf 0x5f8ce97)
      (.leaf 0x3d78f4136e4c992f0012e))))) (.fork (.fork (.fork (.fork (.leaf 0x2ef4bbb)
      (.leaf 0x27d35a2d665)) (.fork (.leaf 0x1bcb2a1ca19) (.leaf 0x7454131))) (.fork (.fork
      (.leaf 0x1d1504c40d7) (.leaf 0x79a9e607958e2728b88da)) (.fork (.leaf 0x899cd27)
      (.leaf 0x6a016843a30a8f)))) (.fork (.fork (.fork (.leaf 0x1fc07ef9fbc7ee9fb8)
      (.leaf 0x8ed63a9)) (.fork (.leaf 0x69ecb67) (.leaf 0xcdf2a74a23286414f))) (.fork (.fork
      (.leaf 0x1a8b251c8bb) (.leaf 0x107)) (.fork (.leaf 0x4e74f2b)
      (.leaf 0xf4036e0b45216c12f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca37)
      (.leaf 0x1670)) (.leaf 0x5ebd65b)) (.fork (.leaf 0x59f4a89) (.leaf 0x8f423ce8f323ca))) (.fork
      (.fork (.leaf 0x165b046c0a3) (.leaf 0x7f69e8674c9bde)) (.fork (.leaf 0x647ccaf)
      (.leaf 0x228086f214412f)))) (.fork (.fork (.fork (.leaf 0x1912644190e643190a)
      (.leaf 0x266b79c5e51)) (.fork (.leaf 0x5a2cb45) (.leaf 0xfc33a0cd27))) (.fork (.fork
      (.leaf 0x1617233c89d) (.leaf 0xcb1)) (.fork (.leaf 0x8984e45)
      (.leaf 0x5f14b642d1899f21a412f))))) (.fork (.fork (.fork (.fork (.leaf 0x34a4d27)
      (.leaf 0x69dd91f)) (.fork (.leaf 0x999ca8b) (.leaf 0x16265820b47))) (.fork (.fork
      (.leaf 0x290f04ec12f) (.leaf 0x5a3168259e0f3f3258b42)) (.fork (.leaf 0xa48cd27)
      (.leaf 0x27ce3f0cdb82f04b06)))) (.fork (.fork (.fork (.leaf 0x27d69f527d29f427ce)
      (.leaf 0xa46e7c7)) (.fork (.leaf 0x2f54bc1) (.leaf 0xfc33ef4db82f04b062a70869))) (.fork
      (.fork (.leaf 0x8eac8ff) (.leaf 0x3a60e963a2ca8826f4145)) (.fork (.leaf 0x64ccf55)
      (.leaf 0x26663a60db92ef8b07216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243890c2428908) (.leaf 0xcb9))
      (.leaf 0x9f54fc5)) (.fork (.leaf 0x3d349c3) (.leaf 0x598165e597165a))) (.fork (.fork
      (.leaf 0x127b04e4087) (.leaf 0x1a7c64a17d45a00a93)) (.fork (.leaf 0x59dcc99)
      (.leaf 0xfc43a28db92c3484b04bc11d)))) (.fork (.fork (.fork (.leaf 0x167e59f167a59e1676)
      (.leaf 0x7945d03)) (.fork (.leaf 0x5864b47) (.leaf 0x99de3cc8f2a3a7))) (.fork (.fork
      (.leaf 0xf6322ec86f) (.leaf 0x3a18a8a24d8139)) (.fork (.leaf 0x7414e21)
      (.leaf 0xf633d78f403264bc02d9085a))))) (.fork (.fork (.fork (.fork (.leaf 0x328cca1)
      (.leaf 0x6a2d7e3)) (.fork (.leaf 0x21252a44a41) (.leaf 0x93dc11b))) (.fork (.fork
      (.leaf 0x444107) (.leaf 0xa4727c899d0e8d2a4093c)) (.fork (.leaf 0x999cd11)
      (.leaf 0x29103ef0e863a10d283464d1204e411b)))) (.fork (.fork (.fork (.leaf 0x9416503)
      (.leaf 0x9f3e683)) (.fork (.leaf 0x7ee4bd1) (.leaf
      (words [0xc2a7493a051412f, 0xd292f1cb602d08b, 0xec16783f0cfb93a0, 0x399b1a8669d19045,
      0x2920a47a68])))) (.fork (.fork (.leaf 0x7edc8e7) (.leaf 0xe8b24fc145)) (.fork
      (.leaf 0x5dc4f49) (.leaf 0xf4036e08a1215412f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca4b25) (.leaf 0x588560d)) (.fork (.leaf 0x649ca89) (.leaf 0x5eec127))) (.fork
      (.fork (.leaf 0x191f04e40b9) (.leaf 0x2f38bc42ee8b07267884a)) (.fork (.leaf 0x1bbb346ccc5)
      (.leaf 0x1a613f00d1132648a0)))) (.fork (.fork (.fork (.leaf 0x69e5a77) (.leaf 0x266d847e0ff))
      (.fork (.leaf 0x19132f24b5b) (.leaf 0x29209f3267324e8145))) (.fork (.fork
      (.leaf 0x17e125148a5) (.leaf 0x8dd)) (.fork (.leaf 0x9eece83) (.leaf 0x291ca460e8f)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94) (.leaf 0x292b64e591b)) (.fork
      (.leaf 0x2a64a8f) (.leaf 0x3d10c9c2d208a0))) (.fork (.fork (.leaf 0xb6722ec851)
      (.leaf 0x7f69fd07f18cde)) (.fork (.leaf 0x4f3ce81) (.leaf 0x5a356843d14b44)))) (.fork (.fork
      (.fork (.leaf 0x23ec0ff) (.leaf 0x3248c8831f8c74318085b)) (.fork (.leaf 0xe193304c61)
      (.leaf 0x1bb3))) (.fork (.fork (.leaf 0x9f3c945) (.leaf 0x27c23f10e8f316ca9c2520127)) (.fork
      (.leaf 0x6eccfc3) (.leaf 0x99bcdb8343cc99228411b))))))

/-- A part of `db6_1`. -/
def db6_1_27 : Bank ℕ :=
  .fork db6_1_25 db6_1_26

/-- A part of `db6_1`. -/
def db6_1_28 : Bank ℕ :=
  .fork db6_1_24 db6_1_27

/-- A part of `db6_1`. -/
def db6_1_29 : Bank ℕ :=
  .fork db6_1_21 db6_1_28

/-- A part of `db6_1`. -/
def db6_1_30 : Bank ℕ :=
  .fork db6_1_14 db6_1_29

/-- A part of `db6_1`. -/
def db6_1_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e)
      (.leaf 0x59a8fcd3f0cd153268c982f24b442d0889c)) (.leaf 0x741cfc1)) (.fork (.leaf 0xa43c935)
      (.leaf 0xa4627c43a3cc5b2f50127))) (.fork (.fork (.leaf 0x2784091)
      (.leaf 0x14d24df922a43588e5)) (.fork (.leaf 0x3474c61) (.leaf 0x6a29a73)))) (.fork (.fork
      (.fork (.leaf 0x3d14f41) (.leaf 0x64ed927)) (.fork (.leaf 0x343cbbb)
      (.leaf 0x3870cc828808cc))) (.fork (.fork (.leaf 0xb9923b4851) (.leaf 0x94a251e9450bb0))
      (.fork (.leaf 0x4f9ce97) (.leaf 0x17c459c0fcc3d7cc99))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d24b43) (.leaf 0x589d615)) (.fork (.leaf 0x64eca9d) (.leaf 0x5f8c14f))) (.fork
      (.fork (.leaf 0x1a0f035c0c1) (.leaf 0x34a0d1e3450c5b26b885a)) (.fork (.leaf 0x1d053454ccb)
      (.leaf 0x6985a565970fc132648a0)))) (.fork (.fork (.fork (.leaf 0x6a2da89) (.leaf 0x84be11b))
      (.fork (.leaf 0x648cb59) (.leaf 0x7461d0e7410e20))) (.fork (.fork (.leaf 0x645c8af)
      (.leaf 0x161d)) (.fork (.leaf 0x9f34e8f) (.leaf 0x3d7cf402d1485b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x24d4933) (.leaf 0xca12284855)) (.leaf 0xa454fd1)) (.fork
      (.leaf 0x29749bd) (.leaf 0x5ef97bc5ee97b8))) (.fork (.fork (.leaf 0x138903cc091)
      (.leaf 0x6a219345f8168c3a50a9d)) (.fork (.leaf 0x5a3cc99) (.leaf 0x3d04cb832909a9)))) (.fork
      (.fork (.fork (.leaf 0x16925a4168e5a3168a) (.leaf 0x7435cfd)) (.fork (.leaf 0x589cb45)
      (.leaf 0x2528947a3c289ba12c8494fcd3a0ce4638f0d27251c902))) (.fork (.fork (.leaf 0x3f1c86f)
      (.leaf 0x85)) (.fork (.leaf 0x38c4e27) (.leaf 0x1a846a00f603d7893b22e4869))))) (.fork (.fork
      (.fork (.fork (.leaf 0x32bccad) (.leaf 0x267d5f857af)) (.fork (.leaf 0x893ca49)
      (.leaf 0x3248c74318085b))) (.fork (.fork (.leaf 0x23d7053c109)
      (.leaf 0xa4a27d49a00e952a70948)) (.fork (.leaf 0x99c4d15) (.leaf 0x3a2c93f)))) (.fork (.fork
      (.fork (.leaf 0x252e94b252a94a2526) (.leaf 0xa446667)) (.fork (.leaf 0x210d2f54b93)
      (.leaf 0x27ce6a18fc32a7412f))) (.fork (.fork (.leaf 0x1fdb251c8e3)
      (.leaf 0xa4ae7d269c96763f44e9636e0d143180c5b2f1ca9d2a2414d)) (.fork (.leaf 0x17c93f44f4b)
      (.leaf 0x9f5a7d25f997de5efd68d5994e97))))))

/-- A part of `db6_1`. -/
def db6_1_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489b) (.leaf 0xbc1))
      (.leaf 0x3f04fb7)) (.fork (.leaf 0x32e49af) (.leaf 0x90224008fe))) (.fork (.fork
      (.leaf 0x3a6c14f) (.leaf 0x1a1863117705870a2f)) (.fork (.leaf 0x151d3494c8f) (.leaf 0xa95))))
      (.fork (.fork (.fork (.leaf 0x3f44fcf) (.leaf 0x291b69fda6b)) (.fork (.leaf 0x11212f44b1d)
      (.leaf 0x3a2ce832e7894a25108f721a4145))) (.fork (.fork (.leaf 0x24c4855)
      (.leaf 0xdbe3180b0c)) (.fork (.leaf 0x648ce83) (.leaf 0x6958f5e3d04db93448c992f00b64)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4) (.leaf 0x290f59f5671)) (.fork
      (.leaf 0x28dca23) (.leaf 0x79a4131))) (.fork (.fork (.leaf 0x1e6504bc0e1)
      (.leaf 0x7ee1fae7e90e35)) (.fork (.leaf 0x8e84d15) (.leaf 0xd1c3448c5b)))) (.fork (.fork
      (.fork (.leaf 0x2114844a110843a10c) (.leaf 0x26838f663a7)) (.fork (.leaf 0x6a1cb67)
      (.leaf 0x3f3c12f))) (.fork (.fork (.leaf 0x23648c5) (.leaf 0x10f5)) (.fork (.leaf 0x3d7cf41)
      (.leaf 0x15244fa93e84f993d64a3d1283a00a9924cc851)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2988a602978a5c) (.leaf 0x5f7d68f)) (.fork (.leaf 0x5a2ca9b) (.leaf 0x44a4139)))
      (.fork (.fork (.leaf 0x168d05340a3) (.leaf 0x2ed8bac2e88b98)) (.fork (.leaf 0x1a13332ccb7)
      (.leaf 0x99f9a8664c968a3ef0db83450bd42f38b062520868)))) (.fork (.fork (.fork
      (.leaf 0x649d921) (.leaf 0x27cb79fde63)) (.fork (.leaf 0x5d9cb4f) (.leaf 0xe952a7414f)))
      (.fork (.fork (.leaf 0x59848a1) (.leaf 0x160b)) (.fork (.leaf 0x8ed4e51)
      (.leaf 0x3f34b672d1499f229c11a))))) (.fork (.fork (.fork (.fork (.leaf 0x387ce1d)
      (.leaf 0x6a2d933)) (.fork (.leaf 0x99eca9f) (.leaf 0x2988a4427089af))) (.fork (.fork
      (.leaf 0x291d0514131) (.leaf 0x5f897d85f38f493288b4e)) (.fork (.leaf 0x3eecdbf)
      (.leaf 0x696cd1332e0cb6)))) (.fork (.fork (.fork (.leaf 0x9f5e7d1) (.leaf 0xa4a67cf)) (.fork
      (.leaf 0x99c4bc1) (.leaf 0x27ce8430fc336e0bc12c18869))) (.fork (.fork (.leaf 0x93f490f)
      (.leaf 0x9f4a7c89ef8fd13f00db83454bbe)) (.fork (.leaf 0x688cf5f) (.leaf 0xbc004e011b))))))

/-- A part of `db6_1`. -/
def db6_1_33 : Bank ℕ :=
  .fork db6_1_31 db6_1_32

/-- A part of `db6_1`. -/
def db6_1_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x36e011b))
      (.leaf 0x8934fb7)) (.fork (.leaf 0x2d949a5) (.leaf 0x940e3a08930dbe344cc5b))) (.fork (.fork
      (.leaf 0x2f54131) (.leaf 0xb642d68b502d1899f)) (.fork (.leaf 0x3f14d1d)
      (.leaf 0xa49a90e64a191e3d5cbc02a78946250086f)))) (.fork (.fork (.fork (.leaf 0x3ee4fb7)
      (.leaf 0x267d6a1da59)) (.fork (.leaf 0x3d0cb47) (.leaf 0xfcd3ef4d272eec85a))) (.fork (.fork
      (.leaf 0xc9d227485b) (.leaf 0x9f5a7cc9f08fc33478bca)) (.fork (.leaf 0x5a34e95) (.leaf
      (words [0x46229c89a21bc12f, 0xb632a489bd26bc9, 0x6e0d143440ca02f0, 0x63f30fb93d78f403,
      0xa6d64117d45f3967, 0x2926a471a8669c9])))))) (.fork (.fork (.fork (.fork (.leaf 0x2d9cb65)
      (.leaf 0x26715a0d65d)) (.fork (.leaf 0x6a34a9d) (.leaf 0x6a2414d))) (.fork (.fork
      (.leaf 0x1ba904740cb) (.leaf 0x69a9a6069588b8)) (.fork (.leaf 0x8434d23)
      (.leaf 0x27cc9f2a7c6)))) (.fork (.fork (.fork (.leaf 0x1e587959e547949e50)
      (.leaf 0x291589b6261)) (.fork (.leaf 0x1a612f14b61) (.leaf
      (words [0x1a28588d0212c12f, 0x4bd42a1ca2e28a8a, 0xa1ce343870d29344, 0xaa45e7d57951d063,
      0xa49691])))) (.fork (.fork (.leaf 0x1a7b24d48bd) (.leaf 0x10eb)) (.fork (.leaf 0x3a2ce81)
      (.leaf 0x36e0d12316cbd4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089bc)
      (.leaf 0xfb9)) (.leaf 0x4a3d27d)) (.fork (.leaf 0x15352a449eb) (.leaf 0x74d9d3474c9d30)))
      (.fork (.fork (.leaf 0x15390534099) (.leaf 0x7ed9e627439bba3f18bc5)) (.fork
      (.leaf 0x18c5334ccad) (.leaf 0x291ea4527d69a0a6733f10fb93a34e833450bc02a48a8824f8934))))
      (.fork (.fork (.fork (.leaf 0x5f4d7cf) (.leaf 0x291f74add17)) (.fork (.leaf 0x16712f44b45)
      (.leaf 0xe8d3a0cd272a3ca882978a4126f414d))) (.fork (.fork (.leaf 0x4fa4949) (.leaf 0x8ab))
      (.fork (.leaf 0x83e4e41) (.leaf
      (words [0x9f22fc8af21a4139, 0xcb072a70a3828689, 0xa04d1932dcbbc2d6, 0x25a0cfbc3edce843,
      0x7bf5ebd7705d9969, 0x8da1e68517e25f4d, 0x9f3a7be99a9a8469])))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3454d13) (.leaf 0x5f857cb)) (.fork (.leaf 0x9424a5d) (.leaf 0x687162038a0a2d)))
      (.fork (.fork (.leaf 0x267b053c11b) (.leaf 0x44e91304498f1b)) (.fork (.leaf 0xa43cd25)
      (.leaf 0x291c3f10e8b36e4bd22f0411b)))) (.fork (.fork (.fork (.leaf 0x9a0e67d)
      (.leaf 0x99ee669)) (.fork (.leaf 0x23b72f3cba7)
      (.leaf 0x15064428fcd3f00c5b2f44949216c14d04c4127))) (.fork (.fork (.leaf 0x2133251c8f1)
      (.leaf 0x3f00d1a3448d10316cbd42f00127)) (.fork (.leaf 0x19093eecf57) (.leaf 0x13904bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x236c8d7) (.leaf 0x3f00d123444c99))
      (.leaf 0x99ecfbd)) (.fork (.leaf 0x397ca61) (.leaf 0xe483918e44))) (.fork (.fork
      (.leaf 0x1131051407b) (.leaf 0x69d19205f316783a00a87)) (.fork (.leaf 0x16613444c9d)
      (.leaf 0x3f14fbc34a0a9c2a489bd22fc11b)))) (.fork (.fork (.fork (.leaf 0x16245889620587961c)
      (.leaf 0x749dbd3)) (.fork (.leaf 0x54dcb3f) (.leaf
      (words [0xa23dc8f421a4145, 0xca5626a49a524c89, 0x8f0db8349cbc12a1, 0xc3f34e8a3a0ce503,
      0x99ce3c289ba12])))) (.fork (.fork (.leaf 0x3a6c949) (.leaf 0xe323378a3623880e9)) (.fork
      (.leaf 0x6a1ce9b) (.leaf 0x6a2da7b24f093222f88b821a4855))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3220c863210c82) (.leaf 0x648d7cb)) (.fork (.leaf 0x1fc72a1ca37) (.leaf 0x896c127)))
      (.fork (.fork (.leaf 0x210d04c40f3) (.leaf 0xa44a7be99a8e812a18932)) (.fork (.leaf 0x9424d25)
      (.leaf 0x27d29ef8fc33468bc6)))) (.fork (.fork (.fork (.leaf 0x8ece3b1) (.leaf 0x9eee66b))
      (.fork (.leaf 0x1d2f) (.leaf 0x2926a46e9109f40fc334a4d222a7412f))) (.fork (.fork
      (.leaf 0x74448cf) (.leaf 0x291c9f226743a34e8a36e0a9c2a2094824d0145)) (.fork (.leaf 0x59f4f45)
      (.leaf 0x3a04db82f54b452a1093022fc86904e412f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a74a99) (.leaf 0x696565d)) (.fork (.leaf 0x5f7ca9b) (.leaf 0x54dc14f))) (.fork
      (.fork (.leaf 0x3040b7) (.leaf 0x94123b089721083f10d1b)) (.fork (.leaf 0x69cccbb)
      (.leaf 0x16673f0cdb83444c992f50b44228012f)))) (.fork (.fork (.fork (.leaf 0x6975a5b)
      (.leaf 0x89de123)) (.fork (.leaf 0x5f54b51) (.leaf 0x9f45a863f0cbc72a7412f))) (.fork (.fork
      (.leaf 0x1693251c8a1) (.leaf 0xeb)) (.fork (.leaf 0x99c4e8b)
      (.leaf 0x17de3d7cf3f3268c5a2d408ae226885b))))) (.fork (.fork (.fork (.fork (.leaf 0x397ce5b)
      (.leaf 0x27d564e5911)) (.fork (.leaf 0xa45ca8b) (.leaf 0x4fa93e04f58f2b))) (.fork (.fork
      (.leaf 0x2a64945) (.leaf 0x6a31a8269e0f5f32e0b64)) (.fork (.leaf 0x49fce83)
      (.leaf 0x27be5a116653f14d282a7012f)))) (.fork (.fork (.fork (.leaf 0xa49e925)
      (.leaf 0xa48e911)) (.fork (.leaf 0xa464bcf) (.leaf 0x5f997e15f797d45f497d03290b50))) (.fork
      (.fork (.leaf 0x99ec949) (.leaf 0x3a3cc5b2a449af21bc85b)) (.fork (.leaf 0x69e4f63)
      (.leaf 0xdb82a2811b))))))

/-- A part of `db6_1`. -/
def db6_1_36 : Bank ℕ :=
  .fork db6_1_34 db6_1_35

/-- A part of `db6_1`. -/
def db6_1_37 : Bank ℕ :=
  .fork db6_1_33 db6_1_36

/-- A part of `db6_1`. -/
def db6_1_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0xfbd36e0c982ef811b))
      (.leaf 0x7ee4fcd)) (.fork (.leaf 0x252c937) (.leaf 0xfcd349c12f))) (.fork (.fork
      (.leaf 0x2cac087) (.leaf 0x54c13dc4a211343a3093d)) (.fork (.leaf 0x3d34ca5)
      (.leaf 0xa4aa9223ee4c5b2f50b0d215414d)))) (.fork (.fork (.fork (.leaf 0x3d5cf53)
      (.leaf 0x1e6769ada1b)) (.fork (.leaf 0xe5b2edcb0d) (.leaf 0x38f4b0d2694851))) (.fork (.fork
      (.leaf 0x2504851) (.leaf 0x9a0267699b0fb93448bbe)) (.fork (.leaf 0x593ce5b)
      (.leaf 0x69a97b13f30f603d788b82294869))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d70b5a2d60b56) (.leaf 0x1e6559c561f)) (.fork (.leaf 0x69e4a89) (.leaf 0x64dc14f)))
      (.fork (.fork (.leaf 0x1a7504e40c1) (.leaf 0x546951054189e4)) (.fork (.leaf 0x1fa53444ce3)
      (.leaf 0xd1c3468d18)))) (.fork (.fork (.fork (.leaf 0x1d047409d0073f9cfc)
      (.leaf 0x266d89c6253)) (.fork (.leaf 0x687cb67)
      (.leaf 0x291a9f527d09f3a66e7460fc33a1cd292a7484b053c12f))) (.fork (.fork
      (.leaf 0x193b252c8b1) (.leaf 0x1785)) (.fork (.leaf 0xa464e8d)
      (.leaf 0x166e599cfb93444bd02d148a1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x251c945) (.leaf 0x9c2)) (.leaf 0xa4acfcf)) (.fork (.leaf 0x11392a449cd)
      (.leaf 0x6881a1e6871a1a))) (.fork (.fork (.leaf 0x14c90384099) (.leaf 0xe3438a8e203858b07))
      (.fork (.leaf 0x5f34ca1) (.leaf 0xa43a7c23f10fbc3a18e3e36e4d282c3485104e411b)))) (.fork
      (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x2673749dcff)) (.fork
      (.leaf 0x16612efcb47) (.leaf 0x99b611a84620ff))) (.fork (.fork (.leaf 0x4a0c935)
      (.leaf 0x90)) (.fork (.leaf 0x1fcb3a1ce33) (.leaf 0x6460fb73d7ccaa2d9099f))))) (.fork (.fork
      (.fork (.fork (.leaf 0x338ccdd) (.leaf 0x27d15f7d7bd)) (.fork (.leaf 0x8e8ca53)
      (.leaf 0x2d98b482c3099f))) (.fork (.fork (.leaf 0x49411b) (.leaf 0x252093e24d0869)) (.fork
      (.leaf 0x9ef4d19) (.leaf 0x267469c96763a58db82c18a9b29589bc252093424c814c)))) (.fork (.fork
      (.fork (.leaf 0x99d6673) (.leaf 0xa49667b)) (.fork (.leaf 0x22632f3cb9d) (.leaf
      (words [0x10316ca8a2a2011b, 0xfc33ee4db83450d, 0xee1e5073f1bbc3f4, 0x29f22514846210c7,
      0x27d])))) (.fork (.fork (.leaf 0x84348ed)
      (.leaf 0x1a8869c993a64c99225f997de5a316763d48e9432b8a9e2a70a89252886f)) (.fork
      (.leaf 0x5f9cf4d) (.leaf 0x9a0267c99ea66c99a26665968db83448bc02ef899f214414d04e412f))))))

/-- A part of `db6_1`. -/
def db6_1_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9) (.leaf 0x24f5))
      (.leaf 0x99c4fb9)) (.fork (.leaf 0x347c9af) (.leaf 0xba02e78b9c))) (.fork (.fork
      (.leaf 0x26c07d) (.leaf 0x69719085ed1660)) (.fork (.leaf 0x32ecc9d) (.leaf 0x27c5)))) (.fork
      (.fork (.fork (.leaf 0x13d64f513d24f413ce) (.leaf 0x69fda75)) (.fork (.leaf 0x4a3cb27) (.leaf
      (words [0x92269490223f88ec, 0xd0e2e98b942a50a, 0x968e4638f0d27345, 0x894523cc8ea22783,
      0x267899c252])))) (.fork (.fork (.leaf 0x39048ef) (.leaf 0xf443270b4822800a3)) (.fork
      (.leaf 0x64ece9b) (.leaf 0x6a08f5e3448c99216811d))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f4cbd1) (.leaf 0x5a45677)) (.fork (.leaf 0x7944a2d) (.leaf 0x7f6414d))) (.fork
      (.fork (.leaf 0x1fc504e40e9) (.leaf 0x8ef23b28ea0e4f2960904)) (.fork (.leaf 0x23bf)
      (.leaf 0xa4827cc99e0e8d)))) (.fork (.fork (.fork (.leaf 0x897e25d) (.leaf 0x94364f9)) (.fork
      (.leaf 0x740cbbf) (.leaf
      (words [0xb834a4a2e212c12f, 0x1bbc3f10fb938d0d, 0x9f1e587959e506f2, 0x8931fc47ee1e867,
      0x7c89efa67d99ae3a, 0x29299f4a])))) (.fork (.fork (.leaf 0x1bd524f48c5)
      (.leaf 0x27bf94522578460a852970a3e)) (.fork (.leaf 0x165f3eecf45)
      (.leaf 0xe842c1c8692154138)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a2ca87)
      (.leaf 0x648d67b)) (.fork (.leaf 0x5f2ca85) (.leaf 0x4efc127))) (.fork (.fork
      (.leaf 0x17b104740af) (.leaf 0x18f663b18e26360caf)) (.fork (.leaf 0x1a67346ccbb)
      (.leaf 0xfc1228086f)))) (.fork (.fork (.fork (.leaf 0x1a166851a126841a0e) (.leaf 0x79ede71))
      (.fork (.leaf 0x17bf2f24b51) (.leaf 0x3ee4d112ef4b642d80b462d0811d))) (.fork (.fork
      (.leaf 0x167f24cc8a1) (.leaf 0xccf)) (.fork (.leaf 0x251f3a2ce59)
      (.leaf 0x6a18d14344ccb7316cbd42f38b452a289bd2528944))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3904e3d) (.leaf 0x268164e5907)) (.fork (.leaf 0x9f3ca99) (.leaf 0x191c6449908)))
      (.fork (.fork (.leaf 0x267c84b) (.leaf 0x64e99306498f5332c0b5c)) (.fork (.leaf 0x449ce83)
      (.leaf 0x27ce3f40fce3f30fc234a0d153184a9e2a70a922a209bc24c0851)))) (.fork (.fork (.fork
      (.leaf 0x2920a47a91ca46a918) (.leaf 0x9f5e7c3)) (.fork (.leaf 0x9efcbc7) (.leaf 0x17bb)))
      (.fork (.fork (.leaf 0x252b251c90b) (.leaf 0x23b7393cd13)) (.fork (.leaf 0x1a613f04f5d)
      (.leaf 0x36e0c5a2ef8a8a216c131))))))

/-- A part of `db6_1`. -/
def db6_1_40 : Bank ℕ :=
  .fork db6_1_38 db6_1_39

/-- A part of `db6_1`. -/
def db6_1_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53c14d) (.leaf 0x3d08f403cf8b642d88b07))
      (.leaf 0x8eacfc1)) (.fork (.leaf 0x2eec99f)
      (.leaf 0x94224f48ee23b48430fb638f0d273454b94295886e215411b))) (.fork (.fork (.leaf 0x347c127)
      (.leaf 0xf5e3d50f4a3d009bd)) (.fork (.leaf 0x44e4c75)
      (.leaf 0x290e6a3da6c69ad9183ef0fb83d04db92f00b45)))) (.fork (.fork (.fork (.leaf 0x3f14fc1)
      (.leaf 0x27cf6a3da61)) (.fork (.leaf 0x3eecbbf) (.leaf 0x3f34fbd349cbc0))) (.fork (.fork
      (.leaf 0xcc5231485b) (.leaf 0xa4aa920a458fcd34a0bd4)) (.fork (.leaf 0x5f7ce95)
      (.leaf 0x1a846a09a6a6958fce3d78f4236e4d152d10a8e2694851))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2edcbb3) (.leaf 0x27c75a0d665)) (.fork (.leaf 0x6ef4a17) (.leaf 0x740411d))) (.fork
      (.fork (.leaf 0x1d0104740d7) (.leaf 0x7461d0e7410e1f28988d2)) (.fork (.leaf 0x8934d15)
      (.leaf 0xa474131)))) (.fork (.fork (.fork (.leaf 0x1e8a7a21e867a11e82) (.leaf 0x8ed63a3))
      (.fork (.leaf 0x69dcb63) (.leaf 0xa47dd287499d17))) (.fork (.fork (.leaf 0x1a7d24f48bf)
      (.leaf 0x17a3)) (.fork (.leaf 0x49ecf23) (.leaf 0xf433260c96)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x28bca2b) (.leaf 0x17c459c0851)) (.leaf 0x5d9d61b)) (.fork
      (.leaf 0x59dca87) (.leaf 0x8a1a2848a0a280))) (.fork (.fork (.leaf 0x163b03fc0a3)
      (.leaf 0x7f29e767489bce)) (.fork (.leaf 0x6484cab) (.leaf 0x8a021bc85104ec12f)))) (.fork
      (.fork (.fork (.leaf 0x6425903) (.leaf 0x798de51)) (.fork (.leaf 0x5a24b49)
      (.leaf 0x27ce99ea11b3a38e8336e0d27))) (.fork (.fork (.leaf 0x160d231489d) (.leaf 0x8b5))
      (.fork (.leaf 0x894ce49) (.leaf 0x2f44bc82d9cb452c1c8bf))))) (.fork (.fork (.fork (.fork
      (.leaf 0x349cd25) (.leaf 0x698590d)) (.fork (.leaf 0x999ca87) (.leaf 0x3388cc4))) (.fork
      (.fork (.leaf 0x27cf0534127) (.leaf 0x4f893d84f38f2f)) (.fork (.leaf 0xa48cd23)
      (.leaf 0x3a58e8b24d0869)))) (.fork (.fork (.fork (.leaf 0x27cc9f2a7c89f1a7c4)
      (.leaf 0xa43e7c1)) (.fork (.leaf 0x2f14bbb) (.leaf 0x26743f0cdb83448bc12c18a9c251c869)))
      (.fork (.fork (.leaf 0x2283251c8f7) (.leaf 0xe8a2ee8b072a20a85252093321a0855)) (.fork
      (.leaf 0x64a4f55) (.leaf 0x4bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x241090224008fe) (.leaf 0xe3b))
      (.leaf 0x9f34fc5)) (.fork (.leaf 0x3a6ca9d) (.leaf 0x5891622588161e))) (.fork (.fork
      (.leaf 0x126b049c087) (.leaf 0x6a0192c5f616843a30a91)) (.fork (.leaf 0x16753494c9d)
      (.leaf 0x29223f10fbc3d78f4236e4ca42a28948216c12e)))) (.fork (.fork (.fork
      (.leaf 0x167459c967059b966c) (.leaf 0x6f7dbcb)) (.fork (.leaf 0x5824b49)
      (.leaf 0x3f34e8a3a0cd2721a4145))) (.fork (.fork (.leaf 0xf5d22e4869)
      (.leaf 0x3f00d182f10127)) (.fork (.leaf 0x38cce1f) (.leaf
      (words [0xd023188be215411b, 0x4b4424d88e423688, 0x184bc02ef8b642d2, 0x83d8cf4836e0c993,
      0x66c9999a8b69eda5, 0x99da])))))) (.fork (.fork (.fork (.fork (.leaf 0x3274c9b)
      (.leaf 0x69fd7d5)) (.fork (.leaf 0x8434a45) (.leaf 0x8f5c14f))) (.fork (.fork
      (.leaf 0x227905140ff) (.leaf 0xa47a7ca99d8e8b2a4893e)) (.fork (.leaf 0x34a4d15)
      (.leaf 0x9f527ca9f00fc43470d18)))) (.fork (.fork (.fork (.leaf 0x24fc93ea4f893da4f4)
      (.leaf 0x9f3e67f)) (.fork (.leaf 0x1e83) (.leaf
      (words [0x8727089a5216c127, 0x1bbe3f0cc612c1ca, 0x9f1e5474c9d28740, 0xe99b26667ee9e867,
      0x928a47a9149ef666, 0x2])))) (.fork (.fork (.leaf 0x1e7124c48d7)
      (.leaf 0xa44666f7a19e7c79b1e6a7461d163a1ce323850d152c1ca2e24cc8da2334131)) (.fork
      (.leaf 0x3d7cf4b) (.leaf 0x17c422e08ae226812f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c74b1b) (.leaf 0x6a3d693)) (.fork (.leaf 0x6494a89) (.leaf 0x5a3414d))) (.fork
      (.fork (.leaf 0x190f049c0b9) (.leaf 0x94ba3da8a1a132)) (.fork (.leaf 0x3354cc1)
      (.leaf 0x5f897ce3d30cb832b8c9926a48a4)))) (.fork (.fork (.fork (.leaf 0x69e5a75)
      (.leaf 0x843e0f9)) (.fork (.leaf 0x19052ef4b59) (.leaf
      (words [0xda234084a0514127, 0x8a242868a1624c48, 0x184bce2efcbbc28b, 0x33ee4e8736e0d293,
      0xd327401bc83f38fc, 0xae6687f11fa47a19, 0x9f567d29efa67c99, 0xa46a918])))) (.fork (.fork
      (.leaf 0x17d324dc8a7) (.leaf 0xdf)) (.fork (.leaf 0x9a04e9b)
      (.leaf 0x9998fcd3d7cf4536e4d243470b452a108a1))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a3ce8b) (.leaf 0x291f64bd91d)) (.fork (.leaf 0x2a3ca85) (.leaf 0x3cd8c8e2ce89e6)))
      (.fork (.fork (.leaf 0xb5722bc84b) (.leaf 0x7a19e7c79c8cd4)) (.fork (.leaf 0x4e4ce45)
      (.leaf 0xb642d88b462d10b07)))) (.fork (.fork (.fork (.leaf 0x234c0d7)
      (.leaf 0x27a89e027589cc)) (.fork (.leaf 0x32d4c5b) (.leaf
      (words [0xbd252c94821bc14d, 0xb0d2a70a9a2a249, 0xa28e83316cbd22f0, 0xca460fc33ee4e953,
      0x291])))) (.fork (.fork (.leaf 0x9f0c937) (.leaf 0xe8f316ca8e26bc94a252086f)) (.fork
      (.leaf 0x6a34f63) (.leaf 0x36e0d1b2d9411b))))))

/-- A part of `db6_1`. -/
def db6_1_43 : Bank ℕ :=
  .fork db6_1_41 db6_1_42

/-- A part of `db6_1`. -/
def db6_1_44 : Bank ℕ :=
  .fork db6_1_40 db6_1_43

/-- A part of `db6_1`. -/
def db6_1_45 : Bank ℕ :=
  .fork db6_1_37 db6_1_44

/-- A part of `db6_1`. -/
def db6_1_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x36e0c9824d411b))
      (.leaf 0x796cfc1)) (.fork (.leaf 0xa48c94b) (.leaf 0x29193f08db93470c5b0514124))) (.fork
      (.fork (.leaf 0x2964109) (.leaf 0x54713c849d1120)) (.fork (.leaf 0x3a6cc61)
      (.leaf 0x19345f80e942a7814d)))) (.fork (.fork (.fork (.leaf 0x3d34f49) (.leaf 0x689da09))
      (.fork (.leaf 0x2d84b07) (.leaf 0x3910b9c29208f4))) (.fork (.fork (.leaf 0x2f04851)
      (.leaf 0x99fa67499a8fb73440bbc)) (.fork (.leaf 0x54b4e8f)
      (.leaf 0x291c99f26683f10db93440d0e24e8869216c11b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d48b502d38b4c) (.leaf 0x1d1159c5615)) (.fork (.leaf 0x1a5f) (.leaf 0x647c139)))
      (.fork (.fork (.leaf 0x1a4104240c1) (.leaf 0x3f38fc43ee8db9)) (.fork (.leaf 0x7474cc9)
      (.leaf 0x6984fc03450d1232648a0)))) (.fork (.fork (.fork (.leaf 0x1bc46f09bc06ef9bbc)
      (.leaf 0x94ae283)) (.fork (.leaf 0x64ccb59) (.leaf 0xa45dd1934a414f))) (.fork (.fork
      (.leaf 0x192924ec8b1) (.leaf 0xf5)) (.fork (.leaf 0x9f5ce99)
      (.leaf 0x193464a191e5f7966e3ee4f603d78f423d00e9a3a50d1126f494a226814d)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x24f493b) (.leaf 0x86f)) (.leaf 0xa47cfd1)) (.fork
      (.leaf 0x2a4c9c3) (.leaf 0x6449910643990c))) (.fork (.fork (.leaf 0x13cf04e4091)
      (.leaf 0xa3828b8a24286899f)) (.fork (.leaf 0x32dcca3) (.leaf 0x17e25f38f4c3288b4e)))) (.fork
      (.fork (.fork (.leaf 0x17785dd97745dc9770) (.leaf 0x266b7475cfd)) (.fork (.leaf 0x58b4b49)
      (.leaf 0x3f34e83349c869))) (.fork (.fork (.leaf 0x252486f) (.leaf 0xc7f)) (.fork
      (.leaf 0x1e773a1ce29) (.leaf 0x192359f967859d88b12284855))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3314cbf) (.leaf 0x5f0d7b9)) (.fork (.leaf 0x226f2a1ca4b) (.leaf 0x14d243588e5)))
      (.fork (.fork (.leaf 0x250904c4111) (.leaf 0xa4aa7d69a08e972a7894a)) (.fork (.leaf 0x99ecd13)
      (.leaf 0xfc03468d123440c5b2f50bc0)))) (.fork (.fork (.fork (.leaf 0x99be669)
      (.leaf 0xa47e671)) (.fork (.leaf 0x2e9cb9d)
      (.leaf 0x2922a438fc43ee8e5c38f8db92f50bbe2c34851))) (.fork (.fork (.leaf 0x243c8f1)
      (.leaf 0x69c993a64e1932648991e5f997de59d8f5232b8a89252886f)) (.fork (.leaf 0x5f4cf4d)
      (.leaf 0xf40326089c))))))

/-- A part of `db6_1`. -/
def db6_1_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae) (.leaf 0x1905))
      (.leaf 0x99b4fbb)) (.fork (.leaf 0x29349af) (.leaf 0xa562950a52))) (.fork (.fork
      (.leaf 0x3f1c127) (.leaf 0x1a4063b17985910a57)) (.fork (.leaf 0x54dcc93) (.leaf 0x192d))))
      (.fork (.fork (.fork (.leaf 0x4a0527d) (.leaf 0x29236a3da6b)) (.fork (.leaf 0x44ecb21)
      (.leaf 0x26708f0a26e894ce8d3a28bc12ec89c324f490a23b4145))) (.fork (.fork (.leaf 0x38848d1)
      (.leaf 0xf2031e0b242740087)) (.fork (.leaf 0x64cce95) (.leaf 0xf5e3d04db93264bc0))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f50bd22f40bce) (.leaf 0x29215a25671)) (.fork (.leaf 0x7454a23)
      (.leaf 0x7ebc127))) (.fork (.fork (.leaf 0x1fa504740e9) (.leaf 0x899a25c8948e4529308f8))
      (.fork (.leaf 0x8eacd19) (.leaf 0x83e0e3f)))) (.fork (.fork (.fork (.leaf 0x84a6125)
      (.leaf 0x29118f063b7)) (.fork (.leaf 0x6f0cbd3) (.leaf 0xa49a9249f4a7d06a18a9d251814d)))
      (.fork (.fork (.leaf 0x6ef48c9) (.leaf 0x99f267299a0fb73a18d1521b8139)) (.fork
      (.leaf 0x58c4f41) (.leaf 0x3f38f402d14b07267c12e)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a1ca85) (.leaf 0x641565d)) (.fork (.leaf 0x5a4ca9d) (.leaf 0x49ac127))) (.fork
      (.fork (.leaf 0x177503840af) (.leaf 0x1252492123e48d0c7d)) (.fork (.leaf 0x1a5b344ccbb)
      (.leaf 0x291099ba66a99a266669a99256410fc13a04d1c3290b4426a493022e089c)))) (.fork (.fork
      (.fork (.leaf 0x64e5935) (.leaf 0x291f79fde6b)) (.fork (.leaf 0x5dc4b4f)
      (.leaf 0x27d16a1cfc33180bc726bc127))) (.fork (.fork (.leaf 0x167724c48a1) (.leaf 0xd5))
      (.fork (.leaf 0x93d4e5f) (.leaf 0x5a4167c59d8c9a3184b45228085b))))) (.fork (.fork (.fork
      (.fork (.leaf 0x38d8e3438c8e30) (.leaf 0x266d6495907)) (.fork (.leaf 0x9eeca8b)
      (.leaf 0x139c4e48c87))) (.fork (.fork (.leaf 0x2927053c131) (.leaf 0x5f917da5f40f4b3290b50))
      (.fork (.leaf 0x3a3cdbf) (.leaf 0x1a5b3470d1232ecca332648be)))) (.fork (.fork (.fork
      (.leaf 0xa44e911) (.leaf 0x9f3e7bb)) (.fork (.leaf 0x99ecbbf) (.leaf 0x125))) (.fork (.fork
      (.leaf 0x942490f) (.leaf 0x2a6ca562904947243090824088ee23a814f)) (.fork (.leaf 0x1a5d3ef4f5f)
      (.leaf 0x27be9999a7259d8fba36e4d283448bd1212c14d))))))

/-- A part of `db6_1`. -/
def db6_1_48 : Bank ℕ :=
  .fork db6_1_46 db6_1_47

/-- A part of `db6_1`. -/
def db6_1_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4ec139) (.leaf 0xfbd2ef8b07228411b))
      (.leaf 0x8984fcb)) (.fork (.leaf 0x28e49a5) (.leaf 0xfc43ef4db93470c5b))) (.fork (.fork
      (.leaf 0x32c40b9) (.leaf 0xcb832b8ca432689a9)) (.fork (.leaf 0x3214c71)
      (.leaf 0x9f11a8f69dda563ee8db922e012f)))) (.fork (.fork (.fork (.leaf 0x3ef4fb9)
      (.leaf 0x27bf69dda63)) (.fork (.leaf 0x3d5cb5b) (.leaf 0x8e8a24e3ef411b))) (.fork (.fork
      (.leaf 0xcaf22cc85b) (.leaf 0xa4a291ea450fcb3498bd2)) (.fork (.leaf 0x5f3ce83)
      (.leaf 0x3f30db83264868))))) (.fork (.fork (.fork (.fork (.leaf 0x2e7cb9d)
      (.leaf 0x26835a4d65d)) (.fork (.leaf 0x28b4a19) (.leaf 0x6efc12f))) (.fork (.fork
      (.leaf 0x1bc904e40cb) (.leaf 0x6ef1bb26ea0e17)) (.fork (.leaf 0x8454d27) (.leaf 0x9efc13b))))
      (.fork (.fork (.fork (.leaf 0x1e7679d1e7279c1e6e) (.leaf 0x942e3b7)) (.fork
      (.leaf 0x1a6d2f44b63) (.leaf 0x338cc6126bc85b))) (.fork (.fork (.leaf 0x1a7924d48bf)
      (.leaf 0x113)) (.fork (.leaf 0x11173f0cf19)
      (.leaf 0xa4729109f48e9a36e0bd42f48bce2c1ca9e2a289bc216c12f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2870a1a2860a16) (.leaf 0x5970c99)) (.leaf 0x4f853cf)) (.fork
      (.leaf 0x1659) (.leaf 0x847a11c846a118))) (.fork (.fork (.leaf 0x160b032c0a3)
      (.leaf 0x7ee9e667449bbe3f28bd1)) (.fork (.leaf 0x19113474caf)
      (.leaf 0x3d848a021bc85104ec12f)))) (.fork (.fork (.fork (.leaf 0x5f9d7e1) (.leaf 0x749dd1d))
      (.fork (.leaf 0x59ecb45) (.leaf 0x27d69f3a67a6a219325f7968c3a2ce83349c9bd))) (.fork (.fork
      (.leaf 0x54fc949) (.leaf 0xc3)) (.fork (.leaf 0x21233a2ce3b)
      (.leaf 0x1a72698cfc32f18b07267c8bf))))) (.fork (.fork (.fork (.fork (.leaf 0x3474d1b)
      (.leaf 0x5f9d7d3)) (.fork (.leaf 0x25212a44a5f) (.leaf 0x18e25e38a4d))) (.fork (.fork
      (.leaf 0x4bc125) (.leaf 0x4a3928449e8f25)) (.fork (.leaf 0xa474d25)
      (.leaf 0x1fc47a19d323a5ce8d3854c61)))) (.fork (.fork (.fork (.leaf 0x9efe7bd)
      (.leaf 0x99f6673)) (.fork (.leaf 0x25092f54bb1)
      (.leaf 0x27ce4f4927e3f34fc33edcd10316cbc12c188690534131))) (.fork (.fork (.leaf 0x898c8f5)
      (.leaf 0x2c1ca8a2a1494924cc855)) (.fork (.leaf 0x647cf53)
      (.leaf 0x9a0d6905a28fcd3f0ce822d90b462c1ca87228485b2144138))))))

/-- A part of `db6_1`. -/
def db6_1_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c08ee23b08ea) (.leaf 0xdb8))
      (.leaf 0x9f04fc5)) (.fork (.leaf 0x3a3ca93) (.leaf 0x49b926c49a9268))) (.fork (.fork
      (.leaf 0x120d032c087) (.leaf 0x69d19205f316783a00a8b)) (.fork (.leaf 0x16713494c99)
      (.leaf 0x2920a47a91c3a28a93)))) (.fork (.fork (.fork (.leaf 0x598565b) (.leaf 0x6ef5ba9))
      (.fork (.leaf 0x2d9cb49) (.leaf 0x23cc8f0a27889ba12c3a34e83396cb0d))) (.fork (.fork
      (.leaf 0xf492294869) (.leaf 0xe4e2e98a5223f8109)) (.fork (.leaf 0x6ef4e19) (.leaf
      (words [0xd023188be215411b, 0xca8e24d88e423688, 0x184b642d38b492c1, 0x66460fb736e0c993,
      0x6a2da7f69eda7])))))) (.fork (.fork (.fork (.fork (.leaf 0x3264c97) (.leaf 0x69757b5))
      (.fork (.leaf 0x297ca41) (.leaf 0x8e8411b))) (.fork (.fork (.leaf 0x224d046c0ff)
      (.leaf 0xa4527c099b0e832a20934)) (.fork (.leaf 0x2513) (.leaf 0xe8a2a3893a)))) (.fork (.fork
      (.fork (.leaf 0x23c68f123c28f023be) (.leaf 0x9f0e667)) (.fork (.leaf 0x79acbd3)
      (.leaf 0xce33378c6128d885b))) (.fork (.fork (.leaf 0x79448db) (.leaf 0x2a78a8f2a289c3))
      (.fork (.leaf 0x5a2cf3f) (.leaf 0xe8436e0b45215412f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca9d) (.leaf 0x69dd67b)) (.fork (.leaf 0x1901) (.leaf 0x59dc13b))) (.fork (.fork
      (.leaf 0x18cf03a40b9) (.leaf 0x945a3c289ba11a)) (.fork (.leaf 0x6a2ccb7)
      (.leaf 0x1a613f0cfc03444c992d108a0)))) (.fork (.fork (.fork (.leaf 0x699da63)
      (.leaf 0x8f5e12f)) (.fork (.leaf 0x62ecb59)
      (.leaf 0x2924a44290e9f40fce3f0ce863488d193168a9d2500936))) (.fork (.fork
      (.leaf 0x1773235c8a5) (.leaf 0x1629)) (.fork (.leaf 0x99ece95)
      (.leaf 0x3f34f5f2f44b4f2d149c3))))) (.fork (.fork (.fork (.fork (.leaf 0x3a1ce83)
      (.leaf 0x29116485917)) (.fork (.leaf 0xa48ca99) (.leaf 0x64e99306498f55))) (.fork (.fork
      (.leaf 0xb43226c84b) (.leaf 0x6f79bd46f28cc0)) (.fork (.leaf 0x4a3ce95)
      (.leaf 0x17c43f30f5f344cc992a709bd)))) (.fork (.fork (.fork (.leaf 0xa4ae927)
      (.leaf 0xa4a6919)) (.fork (.leaf 0xa48cbd1) (.leaf
      (words [0xae3290c9926f486f, 0x8fd13f0cfb93494c, 0xf497d05f397b059b, 0x264117e65f817de5,
      0x92ba445926649192, 0x2])))) (.fork (.fork (.leaf 0x9eec931)
      (.leaf 0xa4a29229f127c29a0267a99c8e8f3a0cc602a78a9c26b894a252014d0514124)) (.fork
      (.leaf 0x6a0cf63) (.leaf 0x3f0cf563260bc72d18b442c1c851))))))

/-- A part of `db6_1`. -/
def db6_1_51 : Bank ℕ :=
  .fork db6_1_49 db6_1_50

/-- A part of `db6_1`. -/
def db6_1_52 : Bank ℕ :=
  .fork db6_1_48 db6_1_51

/-- A part of `db6_1`. -/
def db6_1_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x161a3ef0db82ef811b))
      (.leaf 0x840cfc3)) (.fork (.leaf 0xb3b27ac9a5) (.leaf 0x290e3f14d223460d13316cbc00514127)))
      (.fork (.fork (.leaf 0x2e8c0ff) (.leaf 0x22e08ae229089a)) (.fork (.leaf 0x3d8ccb9)
      (.leaf 0x3d4cb5b)))) (.fork (.fork (.fork (.leaf 0x3d84f5f) (.leaf 0x266b69eda5d)) (.fork
      (.leaf 0x2f4cb0d) (.leaf 0x8ee23a88e8cd272eec902))) (.fork (.fork (.leaf 0x321c85b)
      (.leaf 0x9f527ca9f00fc13470bc8)) (.fork (.leaf 0x5a0ce8b) (.leaf
      (words [0xbd26bc8a4214411b, 0xdb83440ca02a489, 0xf516763f30f5e3d0, 0xe9ef9fa46ea1a725,
      0xa47290])))))) (.fork (.fork (.fork (.fork (.leaf 0x2d8cb61) (.leaf 0x266959dd65d)) (.fork
      (.leaf 0x6a14a93) (.leaf 0x69d4139))) (.fork (.fork (.leaf 0x1a8905340c1)
      (.leaf 0x5f117ba5ec08a6)) (.fork (.leaf 0x83e4d0f) (.leaf 0x5a216865a11682)))) (.fork (.fork
      (.fork (.leaf 0x1d227481d1e7471d1a) (.leaf 0x26838a16253)) (.fork (.leaf 0x1a5b2efcb65)
      (.leaf
      (words [0x1a26f4947216c84b, 0xca3828b8a242880a, 0xa5ce873184bd42a1, 0x87461d106ea0fc33,
      0x918a45de8674c9d2, 0xa496920a46a])))) (.fork (.fork (.leaf 0x69748bf) (.leaf 0x8fb)) (.fork
      (.leaf 0xa48ce97) (.leaf 0xf402f40b45216c12f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x252c947) (.leaf 0xf57)) (.leaf 0x27d54a5526d)) (.fork (.leaf 0x13d12a149db)
      (.leaf 0x69c1a6e69b1a6a))) (.fork (.fork (.leaf 0x152304ec099) (.leaf 0x18ce63118ba62c0b5b))
      (.fork (.leaf 0x5f7cca1) (.leaf 0xa43a10c3f10db93454b0d214414d)))) (.fork (.fork (.fork
      (.leaf 0x17d25f417ce5f317ca) (.leaf 0x29117475d13)) (.fork (.leaf 0x16672f1cb45)
      (.leaf 0x3edcd27))) (.fork (.fork (.leaf 0x13bb) (.leaf 0xa5)) (.fork (.leaf 0x3944e3d)
      (.leaf 0x1a8d5f997e05a4968c2c1ca9e2a70a9b))))) (.fork (.fork (.fork (.fork (.leaf 0x344cd0f)
      (.leaf 0x29115f357c3)) (.fork (.leaf 0x23c12a14a53) (.leaf 0x3d88f4436f89c3))) (.fork (.fork
      (.leaf 0x266704e411d) (.leaf 0x2a70a922a209bd)) (.fork (.leaf 0x9f3cd19)
      (.leaf 0x99c0e8f316cbc0)))) (.fork (.fork (.fork (.leaf 0x99e6677) (.leaf 0x99d6667)) (.fork
      (.leaf 0x23a52ef4ba9) (.leaf 0x3edcdb82f04b060534139))) (.fork (.fork (.leaf 0x212324ec8eb)
      (.leaf 0x69c96762a24139)) (.fork (.leaf 0x638cf53)
      (.leaf 0x2922a44267a99a0fce3ee8db93448a9e2528139))))))

/-- A part of `db6_1`. -/
def db6_1_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x231c8c5) (.leaf 0x1e65))
      (.leaf 0x99dcfbd)) (.fork (.leaf 0x2a7c9af) (.leaf 0xca43288ca0))) (.fork (.fork
      (.leaf 0x10f5042407b) (.leaf 0x69a99165f0966e)) (.fork (.leaf 0x16613454c99)
      (.leaf 0x3f14db92d10a9c2a488bf21bc12f)))) (.fork (.fork (.fork (.leaf 0x547551b)
      (.leaf 0x6a3da73)) (.fork (.leaf 0x151d2f44b3b) (.leaf
      (words [0xc24088f823c4869, 0x4a942a1c9a5251c9, 0xa0cd273450d0e2f0, 0x289e226e8990e8d3,
      0x99c25288f323c])))) (.fork (.fork (.leaf 0x3a3c93f) (.leaf 0xf6232e8b6622f80c1)) (.fork
      (.leaf 0x69d4e81) (.leaf 0x19366488f5632b0b5b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3184c5b) (.leaf 0x5a4d67f)) (.fork (.leaf 0x7edca3b) (.leaf 0x8434131))) (.fork
      (.fork (.leaf 0x44c0f5) (.leaf 0x943250293e0e5b297890a)) (.fork (.leaf 0x93d4d11)
      (.leaf 0x19366488f5532b0b58)))) (.fork (.fork (.fork (.leaf 0x227c89ea27889da274)
      (.leaf 0x942e501)) (.fork (.leaf 0x745cbd3) (.leaf
      (words [0x4424e886f053c12f, 0x4d122f48a2e28909, 0xf0cfb93a1cdb834a, 0x47ee1e7c6f21bbc3,
      0x7c89f0a7be99f5fc, 0xa4a6912a442])))) (.fork (.fork (.leaf 0x73f48cd) (.leaf 0xfc12f24127))
      (.fork (.leaf 0x16713f44f45) (.leaf 0xf402d1412e)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a4ca8f) (.leaf 0x64e568b)) (.fork (.leaf 0x5f44a8b) (.leaf 0x541c11b))) (.fork
      (.fork (.leaf 0x17cf04ec0af) (.leaf 0x24f48e8224c83e0d13)) (.fork (.leaf 0x1a6d34a4cbb)
      (.leaf 0x228086f)))) (.fork (.fork (.fork (.leaf 0x6965a57) (.leaf 0x29257f6dfb9)) (.fork
      (.leaf 0x5f2cb4d) (.leaf 0x27d164117b03f0ce862f1cb442a7412f))) (.fork (.fork
      (.leaf 0x168b252c89b) (.leaf 0x1613)) (.fork (.leaf 0x999ce87)
      (.leaf 0xf5f3d00d133274c5b2d1485b))))) (.fork (.fork (.fork (.fork (.leaf 0x3950e523940e4e)
      (.leaf 0x27bf649d913)) (.fork (.leaf 0x9f5ca9f) (.leaf 0x89a225e8950e45))) (.fork (.fork
      (.leaf 0x28ac8d7) (.leaf 0x64c99286478f57)) (.fork (.leaf 0x4884e27)
      (.leaf 0x17c459c0fcc3d7cd153448c9931849c3)))) (.fork (.fork (.fork (.leaf 0xa48691b)
      (.leaf 0xa46690f)) (.fork (.leaf 0xa43cbcf)
      (.leaf 0x99d0e963a40db83180a9c2a209bd252094624d0145))) (.fork (.fork (.leaf 0x99ac933)
      (.leaf 0xfc13474127)) (.fork (.leaf 0x1a6d3f34f5f) (.leaf 0xbc0216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_55 : Bank ℕ :=
  .fork db6_1_53 db6_1_54

/-- A part of `db6_1`. -/
def db6_1_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x216c855) (.leaf 0x228411b))
      (.leaf 0x93d4fb9)) (.fork (.leaf 0x2a6499f) (.leaf 0x8b222c08ae))) (.fork (.fork
      (.leaf 0x392c0ff) (.leaf 0x1a0462c175c5820a1b)) (.fork (.leaf 0x4a14c79)
      (.leaf 0x27be3f14d282a70a92051412f)))) (.fork (.fork (.fork (.leaf 0x3f3cfcb)
      (.leaf 0x27d36a2da63)) (.fork (.leaf 0x3f3cbd3) (.leaf 0x8e8cfcd3ef4d27))) (.fork (.fork
      (.leaf 0x240c85b) (.leaf 0x9c226b89a4)) (.fork (.leaf 0x6314e27)
      (.leaf 0xfc53d78f413970e3e36e4d143264bc02d9089a216811b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f04bbb) (.leaf 0x27d35a3d667)) (.fork (.leaf 0x1bcf2a1ca1d) (.leaf 0x74cc14f)))
      (.fork (.fork (.leaf 0x1d33053c0d7) (.leaf 0x79a9e607958e2928b88da)) (.fork (.leaf 0x226b)
      (.leaf 0x19285f50a93)))) (.fork (.fork (.fork (.leaf 0x7f6dfd9) (.leaf 0x266d8f1e3a7)) (.fork
      (.leaf 0x6a14b67) (.leaf 0x6f7ce142860947))) (.fork (.fork (.leaf 0x1a87251c8bf)
      (.leaf 0x905)) (.fork (.leaf 0x15133f0cf37) (.leaf
      (words [0x842528944228411b, 0xdb93470d182a28a, 0xd78f403a68e8e3a1, 0xa99a26665a28f603,
      0x2922a44267]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a4c2928a48)
      (.leaf 0xf41)) (.leaf 0x5f0d66f)) (.fork (.leaf 0x59fca89) (.leaf 0x946a518945a514))) (.fork
      (.fork (.leaf 0x167704ec0a3) (.leaf 0x243890423e88f021b8855)) (.fork (.leaf 0x64a4caf)
      (.leaf 0xfbc3ee4db8216c12e)))) (.fork (.fork (.fork (.leaf 0x6465917) (.leaf 0x266f79d5e57))
      (.fork (.leaf 0x5a2cb49) (.leaf 0x3f08d27))) (.fork (.fork (.leaf 0x162523648a1)
      (.leaf 0xcd)) (.fork (.leaf 0x226f3a0ce47) (.leaf 0x3d88f603d4cf4c))))) (.fork (.fork (.fork
      (.fork (.leaf 0x36fcdb9) (.leaf 0x6a05929)) (.fork (.leaf 0x99c4a91) (.leaf 0x18c462e8b5b)))
      (.fork (.fork (.leaf 0x290f04e4131) (.leaf 0x5a4168659f0f3f3268b46)) (.fork (.leaf 0x3cfcdb9)
      (.leaf 0x99d0e9636e0c602a70a8826f49482518934)))) (.fork (.fork (.fork (.leaf 0x9f4e7cf)
      (.leaf 0xa48e7d5)) (.fork (.leaf 0x999cbc1)
      (.leaf 0x29249f3a7ca9f0cfc33a60e96346cbc1252014d))) (.fork (.fork (.leaf 0x8ed4901)
      (.leaf 0x5994fc332d8bc82d0c127)) (.fork (.leaf 0x64ecf57) (.leaf 0x3448bd424f08692154138))))))

/-- A part of `db6_1`. -/
def db6_1_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90d)
      (.leaf 0x29226a31a863d20f413260bc92d68b072a208a4)) (.leaf 0xa43cfcd)) (.fork
      (.leaf 0x3d849c3) (.leaf 0x59d167259c166e))) (.fork (.fork (.leaf 0x128f0534087)
      (.leaf 0x6a3993a5f996923a68a99)) (.fork (.leaf 0x59dcc9d)
      (.leaf 0x267b3a28d222f38a9c04bc11d)))) (.fork (.fork (.fork (.leaf 0x16885a196845a09680)
      (.leaf 0x7965cfd)) (.fork (.leaf 0x5864b49) (.leaf 0x947e3a73f34e83349c869))) (.fork (.fork
      (.leaf 0x2384869) (.leaf 0x3a28a8e24e8145)) (.fork (.leaf 0x7444e1f)
      (.leaf 0x6a016843a30a92))))) (.fork (.fork (.fork (.fork (.leaf 0x3294ca3) (.leaf 0x5dc5767))
      (.fork (.leaf 0x21332a7ca41) (.leaf 0x9424131))) (.fork (.fork (.leaf 0x23af049c109)
      (.leaf 0xa4827cc99e0e8d2a50940)) (.fork (.leaf 0x999cd15)
      (.leaf 0x291c99d0e8d3a28db82a70a882520934)))) (.fork (.fork (.fork
      (.leaf 0x251a94625169452512) (.leaf 0x9f4e67b)) (.fork (.leaf 0x7efcbd3)
      (.leaf 0x7ee9e8674c9bbe3f38fca3f0cfb9346cc612f48bd12f14a87270885b))) (.fork (.fork
      (.leaf 0x7ee48e5) (.leaf 0xa4867c899d0e903a28db82a70a8821bc145)) (.fork (.leaf 0x5e64f49)
      (.leaf 0x3d00db8215412f)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cf8b3c2ce8b38)
      (.leaf 0x58ad60d)) (.fork (.leaf 0x64cca99) (.leaf 0x5f2c139))) (.fork (.fork
      (.leaf 0x192d05140b9) (.leaf 0x2f48bc82ef8b07)) (.fork (.leaf 0x6f54cc1)
      (.leaf 0x9998fc43970e3e36e4d1c2c349a904bc11d)))) (.fork (.fork (.fork
      (.leaf 0x1a846a09a8069f9a7c) (.leaf 0x843e105)) (.fork (.leaf 0x19192f44b59) (.leaf
      (words [0xda234084a053c12f, 0x4bce2f00a9d24c48, 0xf38fc33ee8e8734a, 0xa9f3a66e99a1a863,
      0xa4aa91])))) (.fork (.fork (.leaf 0x17e7252c8a7) (.leaf 0xcd9)) (.fork (.leaf 0x9f04e87)
      (.leaf 0x26663a68e983a38db93470d182a2894a251011b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a6ce95) (.leaf 0x64bd91f)) (.fork (.leaf 0x31e4b25) (.leaf 0x3d48caa2d588ae)))
      (.fork (.fork (.leaf 0x2344851) (.leaf 0x84ba1248468b94)) (.fork (.leaf 0x4f5ce87)
      (.leaf 0x168a3f30f5f3448c992a749bd)))) (.fork (.fork (.fork (.leaf 0x24dc13b)
      (.leaf 0xf383cb8f243c68869)) (.fork (.leaf 0xe37337cc61) (.leaf 0x2103))) (.fork (.fork
      (.leaf 0x9f3c94b) (.leaf 0xd1d2f10127)) (.fork (.leaf 0x6efcfcb)
      (.leaf 0x1a723f0cd183260b07267c8bf))))))

/-- A part of `db6_1`. -/
def db6_1_58 : Bank ℕ :=
  .fork db6_1_56 db6_1_57

/-- A part of `db6_1`. -/
def db6_1_59 : Bank ℕ :=
  .fork db6_1_55 db6_1_58

/-- A part of `db6_1`. -/
def db6_1_60 : Bank ℕ :=
  .fork db6_1_52 db6_1_59

/-- A part of `db6_1`. -/
def db6_1_61 : Bank ℕ :=
  .fork db6_1_45 db6_1_60

/-- A part of `db6_1`. -/
def db6_1_62 : Bank ℕ :=
  .fork db6_1_30 db6_1_61

/-- A part of `db6_1`. -/
def db6_1_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x3ef4db824d411b))
      (.leaf 0x7414fbd)) (.fork (.leaf 0xa43c933) (.leaf 0x27c33a3cc5b2a78a9c2520127))) (.fork
      (.fork (.leaf 0x275c087) (.leaf 0x14c84dd122043308db)) (.fork (.leaf 0x344cc61)
      (.leaf 0x64157ae)))) (.fork (.fork (.fork (.leaf 0x3d0cf41) (.leaf 0x64cd921)) (.fork
      (.leaf 0x32acb57) (.leaf 0x3850cc028608c4))) (.fork (.fork (.leaf 0xb9523c4851)
      (.leaf 0x8f5a3cc8f08ba8)) (.fork (.leaf 0x4f8ce95)
      (.leaf 0xa47a91ca4627d699da67499ca67099a0fc13a34e8a3a0ca9224f8930))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2d14b43) (.leaf 0x587d615)) (.fork (.leaf 0x64e4a9f) (.leaf 0x5f7c14d)))
      (.fork (.fork (.leaf 0x1a07032c0c1) (.leaf 0x3498d1c3448c5b)) (.fork (.leaf 0x1cfd3444cc9)
      (.leaf 0xfb6344c869)))) (.fork (.fork (.fork (.leaf 0x1a8e6a31a8a6a21a86)
      (.leaf 0x2913846e111)) (.fork (.leaf 0x647cb57) (.leaf
      (words [0x2428689bd214414f, 0x4bc52a1ca3828b8a, 0x959cfd3f18d29318, 0x79f566697991e587,
      0xa47e91])))) (.fork (.fork (.leaf 0x64148b1) (.leaf 0x14c9)) (.fork (.leaf 0x9f2ce8f)
      (.leaf 0xa475fba7ee1a125898dbe3184bd328e0a2e2890a1a2528947228412f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x24dc931) (.leaf 0x32648a1)) (.leaf 0xa43cfd1)) (.fork
      (.leaf 0x28fc9bd) (.leaf 0x5ed17b25ec17ae))) (.fork (.fork (.leaf 0x137f03a4091)
      (.leaf 0x1a8664c97de5a28a9d)) (.fork (.leaf 0x5a24c9d) (.leaf 0x3d70cb9)))) (.fork (.fork
      (.fork (.leaf 0x5a1d685) (.leaf 0x7f1dd1f)) (.fork (.leaf 0x588cb49)
      (.leaf 0x947cfcd3a0ce46349c869))) (.fork (.fork (.leaf 0x3ef486f) (.leaf 0x7a)) (.fork
      (.leaf 0x1d333a5ce1f) (.leaf 0xa4719183ef4e973a34d153264c612d8cb072a2093b22e08a121a4139)))))
      (.fork (.fork (.fork (.fork (.leaf 0x32bccab) (.leaf 0x26735f5d7af)) (.fork (.leaf 0x297ca4b)
      (.leaf 0x27a89cc))) (.fork (.fork (.leaf 0x23cd0514109) (.leaf 0xa49a7d299f8e952a68946))
      (.fork (.leaf 0x99c4d13) (.leaf 0x291199bde8674c8e8738c8e143454bd328b8a2424cc8da2340131))))
      (.fork (.fork (.fork (.leaf 0x9496521) (.leaf 0xa43e669)) (.fork (.leaf 0x210b2f1cb99)
      (.leaf 0x3f0cd232a7412f))) (.fork (.fork (.leaf 0x1fd124f48e3)
      (.leaf 0x27d16a21a8669c99325f796763f44db82f1ca9d2a2499f)) (.fork (.leaf 0x17c53f34f4b)
      (.leaf 0x6f2168f59e0f3f38c8e143258b472d08a9126bc89d))))))

/-- A part of `db6_1`. -/
def db6_1_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x227489b) (.leaf 0x12e))
      (.leaf 0x9424fcd)) (.fork (.leaf 0x32bc9af) (.leaf 0x8f823d88f4))) (.fork (.fork
      (.leaf 0x3a44145) (.leaf 0x68718c85dd162038a0a2d)) (.fork (.leaf 0x1513346cc8f)
      (.leaf 0x941)))) (.fork (.fork (.fork (.leaf 0x3f44fcd) (.leaf 0x291769eda6d)) (.fork
      (.leaf 0x11152f14b1b) (.leaf 0x22783a0cb9e2528948251093e23dc869))) (.fork (.fork
      (.leaf 0x348c855) (.leaf 0xdb83168b06)) (.fork (.leaf 0x647ce81)
      (.leaf 0x17b03d78f4136f8c992d9099f))))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbf)
      (.leaf 0x290f59e5671)) (.fork (.leaf 0x28aca21) (.leaf 0x799412f))) (.fork (.fork
      (.leaf 0x1e5504740e1) (.leaf 0x7ee9fb07e98e3128d08e0)) (.fork (.leaf 0x8e84d11)
      (.leaf 0x4b811a)))) (.fork (.fork (.fork (.leaf 0x8426107) (.leaf 0x26838f6e3a5)) (.fork
      (.leaf 0x6a1cb65) (.leaf 0x291aa4427ce6a18fce3f0cd222a7412f))) (.fork (.fork
      (.leaf 0x23348c3) (.leaf 0xe55)) (.fork (.leaf 0x3d54f41) (.leaf 0xf402d1485b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x295ca53) (.leaf 0x0)) (.leaf 0x5f4d677)) (.fork
      (.leaf 0x5a2ca99) (.leaf 0x449c13b))) (.fork (.fork (.leaf 0x168b053c0a3)
      (.leaf 0x2988a582938a4427089af)) (.fork (.leaf 0x64cccaf)
      (.leaf 0x99f8fc33ef0db83450bd42ef0b062520868)))) (.fork (.fork (.fork (.leaf 0x6495921)
      (.leaf 0x267d7a15e53)) (.fork (.leaf 0x5d9cb4d) (.leaf 0x27d03f10db93180a9d053412f))) (.fork
      (.fork (.leaf 0x597489d) (.leaf 0x1361)) (.fork (.leaf 0x8ed4e4f)
      (.leaf 0x3ee0f5e3d00bd22f20b62270c8bf22e811d))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3888e203878e1c) (.leaf 0x6a1d93b)) (.fork (.leaf 0x99eca9d)
      (.leaf 0x24388f021b885b))) (.fork (.fork (.leaf 0x291b050c12f) (.leaf 0x5a2968059d8f43))
      (.fork (.leaf 0x3964db9) (.leaf 0x290e3f10db93454b0d214414d)))) (.fork (.fork (.fork
      (.leaf 0x9f567d1) (.leaf 0xa49e7cf)) (.fork (.leaf 0x99d4bbd)
      (.leaf 0xa4929209f38fcd3f0ce903a0cdbf3488d1b2f48bc124d814d))) (.fork (.fork
      (.leaf 0x23d7251c901) (.leaf 0xfce3f30869)) (.fork (.leaf 0x6874f5f)
      (.leaf 0x3ee0db8344885b04e0131))))))

/-- A part of `db6_1`. -/
def db6_1_65 : Bank ℕ :=
  .fork db6_1_63 db6_1_64

/-- A part of `db6_1`. -/
def db6_1_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47411b) (.leaf 0xdb82ef811b))
      (.leaf 0x843cfcb)) (.fork (.leaf 0x2d6c9a5) (.leaf 0x2503397cb0d))) (.fork (.fork
      (.leaf 0x2f2c127) (.leaf 0xb622d60b4e2d1099f)) (.fork (.leaf 0x3ef4d13)
      (.leaf 0xf523d00b45228086f)))) (.fork (.fork (.fork (.leaf 0x3ef0fba3ee0fb6)
      (.leaf 0x26776a0da5d)) (.fork (.leaf 0x3a54b07) (.leaf 0x8e88fcd3ef4d272eec85a))) (.fork
      (.fork (.leaf 0xc99228485b) (.leaf 0x9f527ca9f00fc33470bc8)) (.fork (.leaf 0x5a2ce9b) (.leaf
      (words [0x9226f4946229012f, 0xbc62f00b642a78a, 0xd00d143440ca02f4, 0xe3f30fc43f04f5e3,
      0xa725f296765994fc, 0xa49a91c6a19])))))) (.fork (.fork (.fork (.fork (.leaf 0x2d9cb63)
      (.leaf 0x266f59ed661)) (.fork (.leaf 0x6a1ca9f) (.leaf 0x6a1c14f))) (.fork (.fork
      (.leaf 0x3ac0cd) (.leaf 0x647191264208b4)) (.fork (.leaf 0x83fcd15)
      (.leaf 0x6a11a826a01a7e)))) (.fork (.fork (.fork (.leaf 0x1d3674d1d3274c1d2e)
      (.leaf 0x27cb89ee25f)) (.fork (.leaf 0x1a5d2ef4b67) (.leaf 0x38d0cd23300a2a28608d6234084b)))
      (.fork (.fork (.leaf 0x69ac8b9) (.leaf 0xe4b)) (.fork (.leaf 0xa4ace99)
      (.leaf 0xa4713e24a38e9a3a38db82c1ca9c2a28a8821a485b)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x26b89a8) (.leaf 0x1fb9)) (.leaf 0x4a4527b)) (.fork (.leaf 0x54749e7)
      (.leaf 0x74b1d2a74a1d26))) (.fork (.fork (.leaf 0x1537053c099)
      (.leaf 0x7ed1e607431bb83f10bc5)) (.fork (.leaf 0x32d4cab) (.leaf 0xdb9228086f)))) (.fork
      (.fork (.fork (.leaf 0x5f4d7cd) (.leaf 0x291b749dd13)) (.fork (.leaf 0x166f2f3cb43)
      (.leaf 0x94a25148430e8d349c145))) (.fork (.fork (.leaf 0x4f8c947) (.leaf 0xae)) (.fork
      (.leaf 0x83e4e3d) (.leaf 0x74c9a1e685177032dccad28bc93323408bf))))) (.fork (.fork (.fork
      (.fork (.leaf 0x3454d11) (.leaf 0x292b5f957c7)) (.fork (.leaf 0x940ca5f)
      (.leaf 0x18ba5d98a25))) (.fork (.fork (.leaf 0x2675051411d) (.leaf 0x3a60e8e3a10db9)) (.fork
      (.leaf 0xa444d23) (.leaf 0x27d09f38fc534a0a9c2a4812f)))) (.fork (.fork (.fork
      (.leaf 0x9a0667d) (.leaf 0x99f6667)) (.fork (.leaf 0x23b52f44ba7) (.leaf 0x5474fcd3238bd1)))
      (.fork (.fork (.leaf 0x213125248f1) (.leaf 0x17ba3478d1832dcbca2f20bc42d14127)) (.fork
      (.leaf 0x19053ee4f55) (.leaf 0x2f0013904bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23708da23608d6) (.leaf 0xe5d))
      (.leaf 0x9a0cfbb)) (.fork (.leaf 0x3904a43) (.leaf 0xe2a38a0e26))) (.fork (.fork
      (.leaf 0x112904e407b) (.leaf 0x69d19205f316783a00a85)) (.fork (.leaf 0x165d3454c9d)
      (.leaf 0x291c8431fb86ef17d43f40fc53ef0db92a4c11b)))) (.fork (.fork (.fork
      (.leaf 0x161a58616165851612) (.leaf 0x6a25a7f)) (.fork (.leaf 0x54dcb3d)
      (.leaf 0x3940e483918e3e38f0c5b29589a9))) (.fork (.fork (.leaf 0x3a6494b)
      (.leaf 0xe263348a2a23580e1)) (.fork (.leaf 0x6a1ce97)
      (.leaf 0x16225860e9a3264b512a7893e24cc8da23408a52284869))))) (.fork (.fork (.fork (.fork
      (.leaf 0x31f8c7c31e8c78) (.leaf 0x64857cd)) (.fork (.leaf 0x7ee4a3b) (.leaf 0x893411b)))
      (.fork (.fork (.leaf 0x2103049c0f3) (.leaf 0xa4427bc99a0e812a10930)) (.fork (.leaf 0x9424d23)
      (.leaf 0x9f5a7cc9f08fc1)))) (.fork (.fork (.fork (.leaf 0x8e9e3a3) (.leaf 0x94ae517)) (.fork
      (.leaf 0x1d25) (.leaf 0x2929a46e67d7a19e5174c9d287440e8134a4a8728b8a24))) (.fork (.fork
      (.leaf 0x744c8cd) (.leaf 0x291c9f226743a34e8a24fc145)) (.fork (.leaf 0x59dcf45)
      (.leaf 0x2d14935215412f)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a6ca99)
      (.leaf 0x6835609)) (.fork (.leaf 0x5f54a91) (.leaf 0x54b4145))) (.fork (.fork
      (.leaf 0x17e3053c0af) (.leaf 0x940a3ae896a1063f08d1b)) (.fork (.leaf 0x69cccb9)
      (.leaf 0x4f8928e3a50949)))) (.fork (.fork (.fork (.leaf 0x6975a59) (.leaf 0x898e10f)) (.fork
      (.leaf 0x5f54b4d) (.leaf
      (words [0x9d2a1c9a5216c127, 0x4bc72d80b422c30a, 0x9e0fc33a00d29344, 0x399a5a7464117b05,
      0x268])))) (.fork (.fork (.leaf 0x169125248a1) (.leaf 0x1a0f)) (.fork (.leaf 0x99bce85)
      (.leaf 0x5f78f5f3d00c9b3168bd42f38b672d4085b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x396ce59) (.leaf 0x27d164cd911)) (.fork (.leaf 0xa44ca87) (.leaf 0x4a5928c4a08f21)))
      (.fork (.fork (.leaf 0x2a3c93b) (.leaf 0x6a29a8069d8f5f32d8b62)) (.fork (.leaf 0x49ece81)
      (.leaf 0x5f116703f30f5f32649c3)))) (.fork (.fork (.fork (.leaf 0x292aa4a2926a492922)
      (.leaf 0xa49690f)) (.fork (.leaf 0xa45cbd5)
      (.leaf 0x69c992259d8e8a2a70a8926f494a252094621bc14d))) (.fork (.fork (.leaf 0x99d493d)
      (.leaf 0xe8f32d8c5b2a449af21bc85b)) (.fork (.leaf 0x69ccf63) (.leaf 0x216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_68 : Bank ℕ :=
  .fork db6_1_66 db6_1_67

/-- A part of `db6_1`. -/
def db6_1_69 : Bank ℕ :=
  .fork db6_1_65 db6_1_68

/-- A part of `db6_1`. -/
def db6_1_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x3ef4db83260bbe228411b))
      (.leaf 0x7ebcfc3)) (.fork (.leaf 0x251c933) (.leaf 0x9f14145))) (.fork (.fork
      (.leaf 0x2a7c14f) (.leaf 0x54d13e04a311383a4093b)) (.fork (.leaf 0x3d14c9b)
      (.leaf 0xf603d78f423d00db9)))) (.fork (.fork (.fork (.leaf 0x3d54f53) (.leaf 0x1d1369ada11))
      (.fork (.leaf 0xe532eacb0d) (.leaf 0x25088ee210c8410fbd3900e3e38f0d273454bbb2e50a56215411b)))
      (.fork (.fork (.leaf 0x24dc851) (.leaf 0x99fa67499a8fb93440bbc)) (.fork (.leaf 0x58c4e3d)
      (.leaf 0x3d78cb622fc851))))) (.fork (.fork (.fork (.fork (.leaf 0x2d44b4f) (.leaf 0x589d621))
      (.fork (.leaf 0x69cca8b) (.leaf 0x64cc14d))) (.fork (.fork (.leaf 0x1a7304ec0c1)
      (.leaf 0x447911444289c6)) (.fork (.leaf 0x79c4cd3) (.leaf 0xbc82f18bc4)))) (.fork (.fork
      (.fork (.leaf 0x6f7dbdd) (.leaf 0x8986255)) (.fork (.leaf 0x6854b67)
      (.leaf 0x291f99add187439d067410e8738d0d293444a8728b8a1a285884b053c12f))) (.fork (.fork
      (.leaf 0x1937251c8b1) (.leaf 0x1389)) (.fork (.leaf 0xa464e8b)
      (.leaf 0x17d559b8fb93d78f403444ca026f489a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x25289482518944) (.leaf 0x868)) (.leaf 0xa4a4fcf)) (.fork (.leaf 0x44849c9)
      (.leaf 0x6859a146849a10))) (.fork (.fork (.leaf 0x14bf035c099) (.leaf 0xe3238a0e1e3850b07))
      (.fork (.leaf 0x17c53494ca3) (.leaf 0x99a8fc436e4d1004e411a)))) (.fork (.fork (.fork
      (.leaf 0x5ed57af) (.leaf 0x266f7485d03)) (.fork (.leaf 0x165f2efcb47)
      (.leaf 0x27c09a0266c94523cc8e9e2618460fb73a0cd122ef8934))) (.fork (.fork (.leaf 0x4a04935)
      (.leaf 0x8f)) (.fork (.leaf 0x7ee4e37) (.leaf 0xf563260b652c30851))))) (.fork (.fork (.fork
      (.fork (.leaf 0x3354cd3) (.leaf 0x27cb5f757bd)) (.fork (.leaf 0x2974a53) (.leaf 0x22f88a0)))
      (.fork (.fork (.leaf 0x25290534111) (.leaf 0x251893c24c8869)) (.fork (.leaf 0x348cd19)
      (.leaf 0xe983a58e8b2a209bd)))) (.fork (.fork (.fork (.leaf 0x267899da67499ca670)
      (.leaf 0xa48e67d)) (.fork (.leaf 0x22552f04b9f) (.leaf 0x27ce3f0ca9d))) (.fork (.fork
      (.leaf 0x842c8f1) (.leaf 0x17e65f917d25f40f49)) (.fork (.leaf 0x5f94f4d)
      (.leaf 0x99f165a36e0d122154851053412f))))))

/-- A part of `db6_1`. -/
def db6_1_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x20f9))
      (.leaf 0x99b4fbd)) (.fork (.leaf 0x343c9a9) (.leaf 0xb5a2d60b56))) (.fork (.fork
      (.leaf 0x24407d) (.leaf 0x69619045ec165c)) (.fork (.leaf 0x32dcc99) (.leaf 0x1e7d)))) (.fork
      (.fork (.fork (.leaf 0x13c24f013be4ef13ba) (.leaf 0x6a15a73)) (.fork (.leaf 0x4a44b25)
      (.leaf 0xfcd3a28e83349c94921a4145))) (.fork (.fork (.leaf 0x38dc8e5)
      (.leaf 0xf403260b4422700a3)) (.fork (.leaf 0x64dce97) (.leaf 0xf5e36e4c99))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f54bcf) (.leaf 0x5a2d677)) (.fork (.leaf 0x794ca2b)
      (.leaf 0x7f14139))) (.fork (.fork (.leaf 0x1fbb04bc0e9) (.leaf 0x8eea3b08e98e4f2958902))
      (.fork (.leaf 0x8ef4d27) (.leaf 0x291c99d0e8d2a4093c)))) (.fork (.fork (.fork
      (.leaf 0x894e24f) (.leaf 0x940e4f5)) (.fork (.leaf 0x73f4bc1)
      (.leaf 0x3a10e822a74a8a2a18a8424e8145))) (.fork (.fork (.leaf 0x1bd324ec8c3)
      (.leaf 0xa4427bc3ef0e863a1085104e411b)) (.fork (.leaf 0x165d3ef4f45)
      (.leaf 0x3d00b4504e412e)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a24a87)
      (.leaf 0x647d679)) (.fork (.leaf 0x17c1) (.leaf 0x4a3c14d))) (.fork (.fork
      (.leaf 0x17a304440af) (.leaf 0x17a25e6178e5e10ca5)) (.fork (.leaf 0x1a653474cbb)
      (.leaf 0x3f04e81228086f)))) (.fork (.fork (.fork (.leaf 0x1a0c6829a086819a04)
      (.leaf 0x29297a2de6b)) (.fork (.leaf 0x17bd2f24b51)
      (.leaf 0xfb93444bbd2d90b602d18b442d0811d))) (.fork (.fork (.leaf 0x167d24d48a1)
      (.leaf 0xa27)) (.fork (.leaf 0x25173a0ce5b) (.leaf 0x17c459c0fcd3d7cd13))))) (.fork (.fork
      (.fork (.fork (.leaf 0x38f4e3b) (.leaf 0x268364cd903)) (.fork (.leaf 0x9f14a8f)
      (.leaf 0x18ec6388caf))) (.fork (.fork (.leaf 0x534143) (.leaf 0x64e192e6490f5332b8b5a))
      (.fork (.leaf 0x435ce33) (.leaf
      (words [0x9e2a70a8826f0851, 0x8c612d90b462d10a, 0xf30fbc3ee8d19344, 0x65a1167059bcfd03,
      0x6667941cfc5f1168, 0x291ca43a]))))) (.fork (.fork (.fork (.leaf 0xa45e915)
      (.leaf 0x9f3e7c3)) (.fork (.leaf 0x9eecbc5) (.leaf 0xd1f))) (.fork (.fork
      (.leaf 0x252124f490b) (.leaf 0x9f2267469c96763a58db82c18a9b29589470530142)) (.fork
      (.leaf 0x1a5d3ee4f63) (.leaf 0x36e0bc0216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_72 : Bank ℕ :=
  .fork db6_1_70 db6_1_71

/-- A part of `db6_1`. -/
def db6_1_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0x2ef8b07228411b))
      (.leaf 0x8ea4fbd)) (.fork (.leaf 0xbb7297c9a5) (.leaf 0xd132f0011b))) (.fork (.fork
      (.leaf 0x345411d) (.leaf 0x3d70f523d20f3e36e09bd)) (.fork (.leaf 0x44d4c71)
      (.leaf 0xa43a10c6a3da7f69dda6c6460fb93d8cf4136e4b452a78a9c22fc851)))) (.fork (.fork (.fork
      (.leaf 0x3f0cfc1) (.leaf 0x27cd6a0da65)) (.fork (.leaf 0x3d8cb65)
      (.leaf 0x23a23f34fbd349cbc0))) (.fork (.fork (.leaf 0xcbb22ec85b)
      (.leaf 0xa4a291ea450fcd3498bd2)) (.fork (.leaf 0x5f54e8f)
      (.leaf 0x3f34f5336e4d1032acbc02d90b46267c12e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2edcbb1) (.leaf 0x27bf59ed667)) (.fork (.leaf 0x6eeca1d) (.leaf 0x73f411b))) (.fork
      (.fork (.leaf 0x1cfd046c0d7) (.leaf 0x7459d0c7408e1f28908d0)) (.fork (.leaf 0x8934d11)
      (.leaf 0xa46412f)))) (.fork (.fork (.fork (.leaf 0x1e8079f9e7c79e9e78) (.leaf 0x8eae3a7))
      (.fork (.leaf 0x1a712f44b67) (.leaf 0x93424c8855))) (.fork (.fork (.leaf 0x1a8124f48bb)
      (.leaf 0x13a7)) (.fork (.leaf 0x4924f21) (.leaf 0x5f10fb93d78f4c3444ca02d88b4c)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c0a2e28b0a2a) (.leaf 0xb0c)) (.leaf 0x5d9d617))
      (.fork (.leaf 0x59dca85) (.leaf 0x89f227a89e2276))) (.fork (.fork (.leaf 0x162903a40a3)
      (.leaf 0x7f19e727479bca)) (.fork (.leaf 0x19193494cad) (.leaf 0x64c991e3d50f5232a88ae))))
      (.fork (.fork (.fork (.leaf 0x6415903) (.leaf 0x7f3de7b)) (.fork (.leaf 0x5a14b45)
      (.leaf 0x9f3a67a846ce8e3a0cdb8349c8ec))) (.fork (.fork (.leaf 0x22fc8a1) (.leaf 0xb8)) (.fork
      (.leaf 0x396ce47) (.leaf 0x1a5a59c0fbc2f50bc022fc11b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x34a4d23) (.leaf 0x695d903)) (.fork (.leaf 0x252f2a6ca63) (.leaf 0x28e8a1c27089a5)))
      (.fork (.fork (.leaf 0x27c90514127) (.leaf 0x4fa13de4f50f2d3218b32)) (.fork (.leaf 0xa484d29)
      (.leaf 0xa9e2a289c3252893421a414d)))) (.fork (.fork (.fork (.leaf 0x9f0e7c1)
      (.leaf 0xa43e7bf)) (.fork (.leaf 0x9484bb3) (.leaf 0xfb836e0868))) (.fork (.fork
      (.leaf 0x227724ec8f5) (.leaf 0xa48a91aa43a7c499c0fc43a60d222f00bba2a149c321a014d0514124))
      (.fork (.leaf 0x64a4f53) (.leaf 0xbc004bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23e48f5) (.leaf 0xf5d))
      (.leaf 0x9f2cfc5)) (.fork (.leaf 0x3a64a9f) (.leaf 0x58696185859614))) (.fork (.fork
      (.leaf 0x12530444087) (.leaf 0x69f992a5f596823a28a91)) (.fork (.leaf 0x167134a4c9d)
      (.leaf 0x29223f3ca9d216c131)))) (.fork (.fork (.fork (.leaf 0x59ad667) (.leaf 0x29256f7dbbd))
      (.fork (.leaf 0x5844b47) (.leaf 0xfbc3ee0d15316cbd4))) (.fork (.fork (.leaf 0xf5722cc86f)
      (.leaf 0x3f18d1e2f28125)) (.fork (.leaf 0x1bdf3a5ce15) (.leaf
      (words [0xc622f8869215411b, 0xc93623908da23408, 0xd90b4e2d24b0724e, 0xd3448c993184bbe2,
      0xa8b69fda7b3a5ce8, 0x99b266a9999])))))) (.fork (.fork (.fork (.fork (.leaf 0x3274c99)
      (.leaf 0x69ed7d3)) (.fork (.leaf 0x8444a41) (.leaf 0x8f34145))) (.fork (.fork
      (.leaf 0x226f04ec0ff) (.leaf 0xa4427bc99a0e872a10930)) (.fork (.leaf 0x3494d11)
      (.leaf 0x27d49f2a7c03f04d1c)))) (.fork (.fork (.fork (.leaf 0x23da8f623d68f523d2)
      (.leaf 0x9f3e67b)) (.fork (.leaf 0x1e79) (.leaf
      (words [0xc52a1c9c2269485b, 0x8d1b3314c612f44b, 0x4a1d026ef8fca3f1, 0xa7961e567951d327,
      0x1fb])))) (.fork (.fork (.leaf 0x79948d9) (.leaf 0xcc53300c6126bc8c4)) (.fork
      (.leaf 0x3d4cf49) (.leaf 0x69e1a7269a967c59d8f402d089332280139)))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c80b1e2c70b1a) (.leaf 0x6a2d68f)) (.fork (.leaf 0x647ca8b)
      (.leaf 0x5a2c14f))) (.fork (.fork (.leaf 0x190504740b9) (.leaf 0x94aa3d68a0a12e)) (.fork
      (.leaf 0x6a3ccbb) (.leaf 0x6984fc33f00d1132648a0)))) (.fork (.fork (.fork
      (.leaf 0x1a7a69e1a7669d1a72) (.leaf 0x841e0f9)) (.fork (.leaf 0x6334b5b)
      (.leaf 0xa49291aa4427ce6a18fce3f0cd222a7412f))) (.fork (.fork (.leaf 0x17cf24cc8a7)
      (.leaf 0x1a25)) (.fork (.leaf 0x9a04e99)
      (.leaf 0xa46290e9999a7269b16603f38f4536e4d243470a8a2a1012e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a34e8b) (.leaf 0x291f64bd91b)) (.fork (.leaf 0xa4aca9f) (.leaf 0x3ca8c822cb89da)))
      (.fork (.fork (.leaf 0xb4d229484b) (.leaf 0x74c9d287478cca)) (.fork (.leaf 0x4dd4e27)
      (.leaf 0xa47290e9ef99285f517ca59d8fcc3d7cd123440ca42a78a9c26f4851)))) (.fork (.fork (.fork
      (.leaf 0x22d40b9) (.leaf 0xa48e91d)) (.fork (.leaf 0x325cc5b) (.leaf
      (words [0x8926f494b252086f, 0xc9a3258a9c2a64a, 0x494cb832d0cae329, 0xe3f44fc33ee4e953,
      0x7d45f397b059d966, 0xa993264899045f79, 0xa4ae91199bda7269])))) (.fork (.fork
      (.leaf 0x9efc933) (.leaf 0x2928a48a7c49f08e8f3a0ca9e2a7094a2520934053414504ec124)) (.fork
      (.leaf 0x6a1cf63) (.leaf 0x36e094824d011b))))))

/-- A part of `db6_1`. -/
def db6_1_75 : Bank ℕ :=
  .fork db6_1_73 db6_1_74

/-- A part of `db6_1`. -/
def db6_1_76 : Bank ℕ :=
  .fork db6_1_72 db6_1_75

/-- A part of `db6_1`. -/
def db6_1_77 : Bank ℕ :=
  .fork db6_1_69 db6_1_76

/-- A part of `db6_1`. -/
def db6_1_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x36e0bbe24d411b))
      (.leaf 0x7954fb9)) (.fork (.leaf 0xa48c947) (.leaf 0x9f0ce8f316ca9c2520127))) (.fork (.fork
      (.leaf 0x293c0ff) (.leaf 0x54493be49a9116)) (.fork (.leaf 0x3a44c61) (.leaf 0x16772a7814d))))
      (.fork (.fork (.fork (.leaf 0x3d2cf49) (.leaf 0x6885a0d)) (.fork (.leaf 0x2d0cb07)
      (.leaf 0x38f0b9429008ec))) (.fork (.fork (.leaf 0xbb7242c851)
      (.leaf 0x99f267299a0fb73438bba)) (.fork (.leaf 0x548ce83)
      (.leaf 0xa49290f9f3667c6a31a564f8928e3f10f5f3960e3a3444c992c34a9826948a0))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d24b47) (.leaf 0x1d0f599d61b)) (.fork (.leaf 0x1a55)
      (.leaf 0x6464131))) (.fork (.fork (.leaf 0x1a3703fc0c1) (.leaf 0x3f30fc23ee0db9)) (.fork
      (.leaf 0x1d1934a4ccb) (.leaf 0xfc33d78f403448cb6316c8a0)))) (.fork (.fork (.fork
      (.leaf 0x6eedbb5) (.leaf 0x946e273)) (.fork (.leaf 0x64d4b57)
      (.leaf 0x292aa46a9179f39a863f38fc33a1cd292f38a9d24c8851053c12f))) (.fork (.fork
      (.leaf 0x192b24ec8af) (.leaf 0x1a19)) (.fork (.leaf 0x9f54e9b)
      (.leaf 0x1fb959dcfcb3a5ce8e3a10d223370c612f38a1826f4947216c12f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0x8be)) (.leaf 0xa484fcf)) (.fork
      (.leaf 0x2a249c3) (.leaf 0x64219066411902))) (.fork (.fork (.leaf 0x13c904c4091)
      (.leaf 0x8e423688d0231884b)) (.fork (.leaf 0x32acca1)
      (.leaf 0x6a19a805f517b03f10f6136e4cb62d10a9c2a108b821bc84b)))) (.fork (.fork (.fork
      (.leaf 0x176e5db176a5da1766) (.leaf 0x2669747dcfd)) (.fork (.leaf 0x589cb49)
      (.leaf 0xfcd3a0ce46349c869))) (.fork (.fork (.leaf 0x24fc86f) (.leaf 0xb2b)) (.fork
      (.leaf 0x7994e29) (.leaf 0xa470fbd3a5ce8d3264c612d8cb07270c93b21a4139))))) (.fork (.fork
      (.fork (.fork (.leaf 0x32eccb7) (.leaf 0x26815f957b5)) (.fork (.leaf 0x226d2a14a49)
      (.leaf 0x137448808db))) (.fork (.fork (.leaf 0x24ff049c111) (.leaf 0xa4a27d49a00e972a70948))
      (.fork (.leaf 0x99fcd11) (.leaf 0xd1832dcbc82f10b45)))) (.fork (.fork (.fork
      (.leaf 0x99b6669) (.leaf 0xa46e671)) (.fork (.leaf 0x8494b95) (.leaf 0xe972a7414d))) (.fork
      (.fork (.leaf 0x242c8ed) (.leaf 0x1a8869c99395a316763a50a9e2a70a89)) (.fork (.leaf 0x5f44f4d)
      (.leaf 0x99f165a36e0b07267c851053412f))))))

/-- A part of `db6_1`. -/
def db6_1_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x229c8a5) (.leaf 0x17b1))
      (.leaf 0x999cfb9)) (.fork (.leaf 0x290c9af) (.leaf 0xa4c2928a48))) (.fork (.fork
      (.leaf 0x3ef411d) (.leaf 0x1a36638978e58e8a4d)) (.fork (.leaf 0x54ecc8f) (.leaf 0x17d9))))
      (.fork (.fork (.fork (.leaf 0x12824a0127e49f127a) (.leaf 0x291d6a05a6d)) (.fork
      (.leaf 0x44ecb1f) (.leaf 0x94b23c23a68e8d3a28e833940c5b2e789a5252894623dc8ed21a4145))) (.fork
      (.fork (.leaf 0x38648c7) (.leaf 0xf1831c0b1c272007b)) (.fork (.leaf 0x64a4e8f)
      (.leaf 0xf5e3d70b65))))) (.fork (.fork (.fork (.fork (.leaf 0x2f24bc7) (.leaf 0x29195a1d671))
      (.fork (.leaf 0x741ca21) (.leaf 0x7e9411d))) (.fork (.fork (.leaf 0x1e87053c0e1)
      (.leaf 0x843210283e0e3f)) (.fork (.leaf 0x8ea4d13) (.leaf 0x191864108b0)))) (.fork (.fork
      (.fork (.leaf 0x8496123) (.leaf 0x29158f063b5)) (.fork (.leaf 0x6ef4bd5)
      (.leaf 0xa49a91ba45a910a43a7d03f44fc33440bba2a7412f))) (.fork (.fork (.leaf 0x6ef48c7)
      (.leaf 0x1a41)) (.fork (.leaf 0x589cf41)
      (.leaf 0x6460fb83d7cf4032a8c982f20b5b2d40b07267c8a4)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a28a882a18a84) (.leaf 0x5f9568b)) (.fork (.leaf 0x5a44a9f) (.leaf 0x44f414d)))
      (.fork (.fork (.leaf 0x176b035c0af) (.leaf 0x3978e543928e4036f8c5b)) (.fork
      (.leaf 0x1a593454cbb) (.leaf 0xa45291099ace812a20a8424d0930)))) (.fork (.fork (.fork
      (.leaf 0x193a64e193664d1932) (.leaf 0x291779d5e6b)) (.fork (.leaf 0x5dc4b4d)
      (.leaf 0x27d03f10c5b2a7412f))) (.fork (.fork (.leaf 0x59bc89b) (.leaf 0x1a07)) (.fork
      (.leaf 0x23d93a6ce53) (.leaf 0x2922a46169059c0f5f32b0b452a2894a21a4131))))) (.fork (.fork
      (.fork (.fork (.leaf 0x38ace29) (.leaf 0x26696485903)) (.fork (.leaf 0x9eeca89)
      (.leaf 0x124848f8c7d))) (.fork (.fork (.leaf 0x29230534131) (.leaf 0x5f897d85f38f4b3288b4e))
      (.fork (.leaf 0x3a14dbf) (.leaf 0x17c459c0fcc3d7cc99270c8bf)))) (.fork (.fork (.fork
      (.leaf 0xa44690f) (.leaf 0x9f167c3)) (.fork (.leaf 0x99ecbbd)
      (.leaf 0x9f20e8a36e0bc02c34a9c2a2094821a0139))) (.fork (.fork (.leaf 0x942490d)
      (.leaf 0x69c992259d8e9636e0a9b26bc94a24e88680534145)) (.fork (.leaf 0x1a593ee4f5f)
      (.leaf 0x9999a7259d8fcc36e4c612f4484b))))))

/-- A part of `db6_1`. -/
def db6_1_80 : Bank ℕ :=
  .fork db6_1_78 db6_1_79

/-- A part of `db6_1`. -/
def db6_1_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138)
      (.leaf 0x29239ef0fc33a10d1a2f1811b)) (.leaf 0x895cfc5)) (.fork (.leaf 0x28bc9a5)
      (.leaf 0x2f50bc52f00b0d))) (.fork (.fork (.leaf 0x329c0af) (.leaf 0x32d0caa3280c9631689a9))
      (.fork (.leaf 0x3f44d27) (.leaf 0x69fd65c3ee8db922e011a)))) (.fork (.fork (.fork
      (.leaf 0x3eecfb9) (.leaf 0x27bf69cda61)) (.fork (.leaf 0x3d34b51)
      (.leaf 0x895224f349cb9c29308f4))) (.fork (.fork (.leaf 0xcab22bc855)
      (.leaf 0xa49a91ca448fcb3490bd0)) (.fork (.leaf 0x5f2ce81) (.leaf 0xb662d20b0c))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2e88ba02e78b9c) (.leaf 0x267d5a2d65d)) (.fork (.leaf 0x2884a17)
      (.leaf 0x6ef4131))) (.fork (.fork (.leaf 0x1bbf04bc0cb) (.leaf 0x6ef9bb46ea8e1328588c2))
      (.fork (.leaf 0x844cd27) (.leaf 0x9eec139)))) (.fork (.fork (.fork (.leaf 0x79ade67)
      (.leaf 0x93d63a7)) (.fork (.leaf 0x1a672f1cb67)
      (.leaf 0x2925a46a9109f39a863f38fc33a1cd292a7412f))) (.fork (.fork (.leaf 0x1a7724dc8bf)
      (.leaf 0x1a37)) (.fork (.leaf 0x3a54e8b) (.leaf 0xa49e9103f38fcd3a10e823488bd22f38a8e))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5) (.leaf 0xbbf))
      (.leaf 0x27d54fa53c3)) (.fork (.leaf 0x58b4a3b) (.leaf 0x7a29e887a19e84))) (.fork (.fork
      (.leaf 0x30c0a5) (.leaf 0x1fae7969d066ec8bc9)) (.fork (.leaf 0x190d3464cab)
      (.leaf 0x1a7464817cc59e0e802a28a88)))) (.fork (.fork (.fork (.leaf 0x5f957e1)
      (.leaf 0x292974ddd17)) (.fork (.leaf 0x16752f44b49)
      (.leaf 0xa49252894523c289ba12c3a38e8a3a0cd272a189bd))) (.fork (.fork (.leaf 0x54f4949)
      (.leaf 0xf4f)) (.fork (.leaf 0x211b3a0ce3d)
      (.leaf 0x1a785f4d7af5a496832d90b5b2d30b452c1c9c3267c8af))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3474d19) (.leaf 0x5f7d7d3)) (.fork (.leaf 0x25172a1ca5f) (.leaf 0x1a2c58c0a43)))
      (.fork (.fork (.leaf 0x267f053c11d) (.leaf 0x4a5128a4a00f2331f0b28)) (.fork (.leaf 0xa464d23)
      (.leaf 0x2926a4927d06a18d1c343cbc02a74946)))) (.fork (.fork (.fork
      (.leaf 0x27c29f027be9ef27ba) (.leaf 0x9a06671)) (.fork (.leaf 0x25072f1cbb7)
      (.leaf 0x99fa67c5474fcd3f0cfb734a0d10316cbc12c1893a))) (.fork (.fork (.leaf 0x89448f7)
      (.leaf 0x54913ea4fa13d64a3d1283a00a8524cc851)) (.fork (.leaf 0x191d3f44f55)
      (.leaf 0x9efa67c5968db83448bbe267c851053412f))))))

/-- A part of `db6_1`. -/
def db6_1_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23948e3) (.leaf 0x36e086f))
      (.leaf 0x9eecfc3)) (.fork (.leaf 0x3a1ca89) (.leaf 0xf563d50f52))) (.fork (.fork
      (.leaf 0x26c087) (.leaf 0x69d19205f316783a00a89)) (.fork (.leaf 0x16693474c9d)
      (.leaf 0x17d53d788ba)))) (.fork (.fork (.fork (.leaf 0x597565b) (.leaf 0x7ee5bbd)) (.fork
      (.leaf 0x2d8cb45) (.leaf 0x9a0e2783f34e9b3a0ce47349ca9e2908948251c94424f8869))) (.fork (.fork
      (.leaf 0xf45227486f) (.leaf 0xe442e70a4823d00ff)) (.fork (.leaf 0x38cce15) (.leaf
      (words [0xd023188be215411b, 0xca8e24d88e423688, 0x184b642d38b492c1, 0x83edce8a36e0c993,
      0xa8b69fda7b69d991, 0x1])))))) (.fork (.fork (.fork (.fork (.leaf 0x3270c9a3260c96)
      (.leaf 0x69657b1)) (.fork (.leaf 0x2954a41) (.leaf 0x8a0c14f))) (.fork (.fork
      (.leaf 0x44c0ff) (.leaf 0xa44a7be99a8e832a18932)) (.fork (.leaf 0x9444d27)
      (.leaf 0xfc03460bc4)))) (.fork (.fork (.fork (.leaf 0x8ef63b7) (.leaf 0x9efe667)) (.fork
      (.leaf 0x7964bbf) (.leaf 0x7f11e8679f1d3274a0e14286094724f485b))) (.fork (.fork
      (.leaf 0x23848d7) (.leaf 0x15133f0cd1b2ce89e6)) (.fork (.leaf 0x5a1cf45)
      (.leaf 0xdb83448b062a70855)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b)
      (.leaf 0x69c5675)) (.fork (.leaf 0x5f9ca9d) (.leaf 0x59bc12f))) (.fork (.fork
      (.leaf 0x18c903840b9) (.leaf 0x94523c089b2118)) (.fork (.leaf 0x6a1ccb5)
      (.leaf 0x3f10fc036e4d283468d112694869)))) (.fork (.fork (.fork (.leaf 0x699da61)
      (.leaf 0x8f1e11f)) (.fork (.leaf 0x2d84b57) (.leaf 0xe863488d123438a9d24d885b))) (.fork
      (.fork (.leaf 0x176923348a5) (.leaf 0x137f)) (.fork (.leaf 0x99e4e8f)
      (.leaf 0xf603d70f4a3d08f3e36e0c9a26f49a9))))) (.fork (.fork (.fork (.fork (.leaf 0x3a14e83)
      (.leaf 0x27d564e5913)) (.fork (.leaf 0xa474a91) (.leaf 0x64e99306498f53))) (.fork (.fork
      (.leaf 0x2ccc851) (.leaf 0x6f71bd26f20cbe)) (.fork (.leaf 0x4a14e8f)
      (.leaf 0x64d17d45f497d03a60e963a50b5026bc14d)))) (.fork (.fork (.fork (.leaf 0xa4a6927)
      (.leaf 0xa49e919)) (.fork (.leaf 0xa494bcf) (.leaf
      (words [0x962a64a8926f486f, 0xcb432b8ca43268c, 0xf0cfb93a68d2532e, 0xe5ec167659b8fd13,
      0x9045f997e05f797c, 0xc9a6a64e99326489, 0xa4ae9119a0666f69])))) (.fork (.fork
      (.leaf 0x9a0c94b) (.leaf 0x2928a48a7c49f08e8f3a0ca9e2a70a8f2a2814d0514124)) (.fork
      (.leaf 0x69f4f63) (.leaf 0xdb8053411b))))))

/-- A part of `db6_1`. -/
def db6_1_83 : Bank ℕ :=
  .fork db6_1_81 db6_1_82

/-- A part of `db6_1`. -/
def db6_1_84 : Bank ℕ :=
  .fork db6_1_80 db6_1_83

/-- A part of `db6_1`. -/
def db6_1_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x36e0c982ef811b))
      (.leaf 0x83e4fbd)) (.fork (.leaf 0xb1d27349a5) (.leaf 0x9424d26))) (.fork (.fork
      (.leaf 0x2d740b9) (.leaf 0x15364f8928e44e8949)) (.fork (.leaf 0x3d84cbb)
      (.leaf 0x3d00cad32608b1228086f)))) (.fork (.fork (.fork (.leaf 0x3d7cf5d)
      (.leaf 0x266b69dda59)) (.fork (.leaf 0x2f24b0d) (.leaf 0xfcd3ef4d273444bbb26bc90223e011b)))
      (.fork (.fork (.leaf 0x31f485b) (.leaf 0x99f267299a0fbd3438bba)) (.fork (.leaf 0x59dce87)
      (.leaf 0x69c97ca5ec56763f30fb93d78f4036e0bc02a489bd))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2d98b642d88b60) (.leaf 0x59c565d)) (.fork (.leaf 0x6a0ca93) (.leaf 0x69cc13b)))
      (.fork (.fork (.leaf 0x1a87053c0c1) (.leaf 0x59d166a59808a0)) (.fork (.leaf 0x7f44cdf)
      (.leaf 0xfc43f08fc0)))) (.fork (.fork (.fork (.leaf 0x745dd13) (.leaf 0x26838a1e251)) (.fork
      (.leaf 0x1a592ef4b63) (.leaf 0xa495e8674c9bb26ea0e9738d0e1d3378c612c1ca36251c8d0216c84b)))
      (.fork (.fork (.leaf 0x69648bb) (.leaf 0xfe)) (.fork (.leaf 0xa48ce95)
      (.leaf 0x29185a28f603d78f4036e4a9f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2524947) (.leaf 0xf4d)) (.leaf 0x4f8d28f)) (.fork (.leaf 0x12912a649d1)
      (.leaf 0x6999a646989a60))) (.fork (.fork (.leaf 0x1507046c099) (.leaf 0x177a5dc17665d70b51))
      (.fork (.leaf 0x5f54ca5)
      (.leaf 0xa43a66a8431a7a69c96763f10fbc3d78f423a18db934a0d102d109362144139)))) (.fork (.fork
      (.fork (.leaf 0x5f257c3) (.leaf 0x27d574d5d0f)) (.fork (.leaf 0x16652f14b43)
      (.leaf 0x3f34d27))) (.fork (.fork (.leaf 0x4a5c949) (.leaf 0xc89)) (.fork (.leaf 0x3914e3b)
      (.leaf 0x64619162f4cb5b))))) (.fork (.fork (.fork (.fork (.leaf 0x3444d0f)
      (.leaf 0x27d55f957bf)) (.fork (.leaf 0x8ed4a57) (.leaf 0x3d88f4436f89bd))) (.fork (.fork
      (.leaf 0x266904e411b) (.leaf 0x2a68a902a189bd)) (.fork (.leaf 0x9f24d1b) (.leaf 0x3474bc4))))
      (.fork (.fork (.fork (.leaf 0x99e6675) (.leaf 0x99c6667)) (.fork (.leaf 0x23a32eecba7)
      (.leaf 0xe963a2c93421a4145))) (.fork (.fork (.leaf 0x211b24cc8ed)
      (.leaf 0x1a8869c993a5a316763d4ce9432b8a9e2a70a89)) (.fork (.leaf 0x6314f53)
      (.leaf 0xa4427bf9ef26683a109322154139))))))

/-- A part of `db6_1`. -/
def db6_1_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23148c3) (.leaf 0x1d11))
      (.leaf 0x99c4fbd)) (.fork (.leaf 0x2a549af) (.leaf 0xc863210c82))) (.fork (.fork
      (.leaf 0x10eb03fc07b) (.leaf 0x69999125ef966a)) (.fork (.leaf 0x165d3444c99)
      (.leaf 0x27c769a97d43ef0b442a4c8b8)))) (.fork (.fork (.fork (.leaf 0x13ea4fa13e64f913e2)
      (.leaf 0x6a35a73)) (.fork (.leaf 0x15112f14b39)
      (.leaf 0xa47267c3edce8d3a28e8336e0d0e2ee89c3252014504e411b))) (.fork (.fork (.leaf 0x3a1c935)
      (.leaf 0xf5e32d8b6222e80c1)) (.fork (.leaf 0x69cce83)
      (.leaf 0x64d99225f10fb73d58cac2f4cb642d1899f229411b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3180c5a) (.leaf 0x5a3d67b)) (.fork (.leaf 0x1e732a1ca2d) (.leaf 0x840c127))) (.fork
      (.fork (.leaf 0x4240f5) (.leaf 0x8ed23aa8e80e53)) (.fork (.leaf 0x93d4d0f)
      (.leaf 0x168a59d8f43)))) (.fork (.fork (.fork (.leaf 0x89be26d) (.leaf 0x267594864f9)) (.fork
      (.leaf 0x741cbc7) (.leaf 0xa4a5d3274c1d17))) (.fork (.fork (.leaf 0x238c8cf)
      (.leaf 0x1fb87941cfc6ef0fd03f38fb92f20b07)) (.fork (.leaf 0x16713f34f41)
      (.leaf 0x2a7893421a4138)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a44a8f)
      (.leaf 0x64dd68f)) (.fork (.leaf 0x5f44a89) (.leaf 0x4f8c14d))) (.fork (.fork
      (.leaf 0x17cb04e40af) (.leaf 0x93da3a2893a0fa3ed8d11)) (.fork (.leaf 0x1a7134a4cb7)
      (.leaf 0x695d65c)))) (.fork (.fork (.fork (.leaf 0x1a5c6969a586959a54) (.leaf 0x291d7f45fbd))
      (.fork (.leaf 0x17c92f4cb51) (.leaf 0xa4427bc99b4e843a08a8a2a10139))) (.fork (.fork
      (.leaf 0x168724fc8a1) (.leaf 0x14bf)) (.fork (.leaf 0x999ce83)
      (.leaf 0x26783f30e8d3440d0e2f44869216c11b))))) (.fork (.fork (.fork (.fork (.leaf 0x3924e45)
      (.leaf 0x27c16495911)) (.fork (.leaf 0x9f4ca9b) (.leaf 0x79b1e627960e27))) (.fork (.fork
      (.leaf 0x28848cd) (.leaf 0x64e99306498f5532c0b5c)) (.fork (.leaf 0x485ce1d)
      (.leaf 0x3f3cfcc3f08fbc38f8d183454855)))) (.fork (.fork (.fork (.leaf 0xa47e91b)
      (.leaf 0x9f3e7cd)) (.fork (.leaf 0x9f3cbc9) (.leaf 0x2675316cbc02ef8145))) (.fork (.fork
      (.leaf 0x999c935) (.leaf 0x2924a46a9103f40fce3488bce)) (.fork (.leaf 0x1a673f0cf63)
      (.leaf 0x290e3f3cd23))))))

/-- A part of `db6_1`. -/
def db6_1_87 : Bank ℕ :=
  .fork db6_1_85 db6_1_86

/-- A part of `db6_1`. -/
def db6_1_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2168854) (.leaf 0x3f3411b))
      (.leaf 0x8ee4fcd)) (.fork (.leaf 0x2a549a5) (.leaf 0x8a822988a4))) (.fork (.fork
      (.leaf 0x38b40e1) (.leaf 0x3d88f583d38f4436f89c3)) (.fork (.leaf 0x49f4c79)
      (.leaf 0xb45228086f)))) (.fork (.fork (.fork (.leaf 0x3f40fce3f30fca) (.leaf 0x27d16a1da63))
      (.fork (.leaf 0x3f14bc9)
      (.leaf 0x267a99e267699c266e99b26668eacd272e9ca8a252894421a48540514127))) (.fork (.fork
      (.leaf 0x23e485b) (.leaf 0x86e2168850)) (.fork (.leaf 0x5f9ce9b)
      (.leaf 0x1a6a6958fc03450d1232648a0))))) (.fork (.fork (.fork (.fork (.leaf 0x2efcbbb)
      (.leaf 0x27d15a2d667)) (.fork (.leaf 0x1bcd2a24a1d) (.leaf 0x74a4145))) (.fork (.fork
      (.leaf 0x1d2905140d7) (.leaf 0x79b1e627960e2728c08dc)) (.fork (.leaf 0x89a4d27)
      (.leaf 0x6a016843a30a91)))) (.fork (.fork (.fork (.leaf 0x7f45fcf) (.leaf 0x266d8f163a7))
      (.fork (.leaf 0x6a04b63) (.leaf 0xa496920a468fce3f0ce8a3314a9d212c12f))) (.fork (.fork
      (.leaf 0x1a8725148bf) (.leaf 0x108)) (.fork (.leaf 0x4f3cf2d) (.leaf 0x3d00b45216c12f))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2910a422900a3e) (.leaf 0x1919))
      (.leaf 0x5ee5665)) (.fork (.leaf 0x59f4a8b) (.leaf 0x8f6a3d88f5a3d4))) (.fork (.fork
      (.leaf 0x166f04bc0a3) (.leaf 0x90c24088f823b8855)) (.fork (.leaf 0x64a4cab)
      (.leaf 0x8a021bc851)))) (.fork (.fork (.fork (.leaf 0x191c64699186459914)
      (.leaf 0x266979c5e53)) (.fork (.leaf 0x5a2cb47) (.leaf 0x3a0cd27))) (.fork (.fork
      (.leaf 0x161b233c8a1) (.leaf 0xf59)) (.fork (.leaf 0x8984e47)
      (.leaf 0x59c0bd02d9cb4522fc12f))))) (.fork (.fork (.fork (.fork (.leaf 0x36f8db8)
      (.leaf 0x69ed91f)) (.fork (.leaf 0x99a4a85) (.leaf 0x17705d98b51))) (.fork (.fork
      (.leaf 0x291104e412f) (.leaf 0x5a3968459e8f3f3260b44)) (.fork (.leaf 0xa4acd29)
      (.leaf 0x99d4c5b2f00bbe)))) (.fork (.fork (.fork (.leaf 0x9f467cf) (.leaf 0xa48e7d3)) (.fork
      (.leaf 0x99acbbd) (.leaf 0x27ce8430fc336e0bc12c18131))) (.fork (.fork (.leaf 0x8edc8ff)
      (.leaf 0x3f38fcc3f04db83448bbe)) (.fork (.leaf 0x64e4f57) (.leaf 0xbc0216c85104e011b))))))

/-- A part of `db6_1`. -/
def db6_1_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90b) (.leaf 0xc992c1c8a1))
      (.leaf 0x9f5cfc5)) (.fork (.leaf 0x3d5c9c3) (.leaf 0x59a96685999664))) (.fork (.fork
      (.leaf 0x12890514087) (.leaf 0x6a219345f8168c3a50a99)) (.fork (.leaf 0x59dcc9b)
      (.leaf 0x9998fbb3a28bd22c1c84b04bc11d)))) (.fork (.fork (.fork (.leaf 0x59f5679)
      (.leaf 0x795dcfd)) (.fork (.leaf 0x586cb47)
      (.leaf 0x27be94a23c289b8fcd3a6ce8b3a0ce3d36e0d2724c086e))) (.fork (.fork (.leaf 0x230c869)
      (.leaf 0x3a40a942500143)) (.fork (.leaf 0x743ce21) (.leaf
      (words [0xd022c48a52284869, 0xb462a7899f23688, 0xa34e8a3264bc02d9, 0x658896183ef4e9a3,
      0x68299ea67899c193, 0xa472])))))) (.fork (.fork (.fork (.fork (.leaf 0x3294ca1)
      (.leaf 0x6a3d7e7)) (.fork (.leaf 0x212f2a6ca41) (.leaf 0x93fc127))) (.fork (.fork
      (.leaf 0x23a1046c109) (.leaf 0xa47a7ca99d8e8d2a4893e)) (.fork (.leaf 0x999cd13)
      (.leaf 0x291c99d0e8d3a2893f)))) (.fork (.fork (.fork (.leaf 0x2510943a50c942a508)
      (.leaf 0x9f4667d)) (.fork (.leaf 0x7ee4bd5) (.leaf 0x29109f39a863f0cd222a7412f))) (.fork
      (.fork (.leaf 0x7ee48e3) (.leaf 0xfd13f04db83448bbe)) (.fork (.leaf 0x5e3cf49)
      (.leaf 0x36e0c9922fc855)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cccb2f)
      (.leaf 0x589d609)) (.fork (.leaf 0x64a4a91) (.leaf 0x5f14131))) (.fork (.fork
      (.leaf 0x192304ec0b9) (.leaf 0x2f40bc62ef0b07)) (.fork (.leaf 0x1bbd34a4cbf)
      (.leaf 0xfb83ed8bbf)))) (.fork (.fork (.fork (.leaf 0x69eda77) (.leaf 0x267584960fd)) (.fork
      (.leaf 0x19172f3cb57) (.leaf 0xa47e7cb99ade587959cfd34a4a2e2890931236814f))) (.fork (.fork
      (.leaf 0x17e3251c8a7) (.leaf 0xa31)) (.fork (.leaf 0x9f04e85)
      (.leaf 0x291c99fa66669c96763f30e9a36e4d1c2a1094a212c12f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a5ce95) (.leaf 0x292964e591d)) (.fork (.leaf 0x316cb07) (.leaf 0x3d20ca02d308a4)))
      (.fork (.fork (.leaf 0x231c851) (.leaf 0x84b21228460b92)) (.fork (.leaf 0x4f4ce83)
      (.leaf 0x5f10fcc3d7cc992a709bd)))) (.fork (.fork (.fork (.leaf 0x2414109)
      (.leaf 0xf363cb0f223c60869)) (.fork (.leaf 0xe33338cc61) (.leaf 0x1faf))) (.fork (.fork
      (.leaf 0x9f3c949) (.leaf 0x9f5a7d09f38a9e2a7094a252014d)) (.fork (.leaf 0x6ef4fcd)
      (.leaf 0x99bcdb8343cbd3228411b))))))

/-- A part of `db6_1`. -/
def db6_1_90 : Bank ℕ :=
  .fork db6_1_88 db6_1_89

/-- A part of `db6_1`. -/
def db6_1_91 : Bank ℕ :=
  .fork db6_1_87 db6_1_90

/-- A part of `db6_1`. -/
def db6_1_92 : Bank ℕ :=
  .fork db6_1_84 db6_1_91

/-- A part of `db6_1`. -/
def db6_1_93 : Bank ℕ :=
  .fork db6_1_77 db6_1_92

/-- A part of `db6_1`. -/
def db6_1_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x3ef0db82f24bbd228411b))
      (.leaf 0x7444fcb)) (.fork (.leaf 0xa46493d) (.leaf 0x64b17d85a40e8c32dcc602a449a924d485b)))
      (.fork (.fork (.leaf 0x289c0d7) (.leaf 0x14e64e4923e43a88f9)) (.fork (.leaf 0x349cc61)
      (.leaf 0x64eca9e22c414d)))) (.fork (.fork (.fork (.leaf 0x3d14f43) (.leaf 0x64cd929)) (.fork
      (.leaf 0x3464bc5) (.leaf 0x3898cd228a88d6))) (.fork (.fork (.leaf 0xb9d23d484b)
      (.leaf 0x94aa5209458bb2)) (.fork (.leaf 0x52d4e15) (.leaf 0x17c53f30c99))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2d1cb45) (.leaf 0x58ad617)) (.fork (.leaf 0x685ca25)
      (.leaf 0x641411d))) (.fork (.fork (.leaf 0x1a1903840c1) (.leaf 0x3490d1a3440c61)) (.fork
      (.leaf 0x1d073464ccb) (.leaf 0x1a5c695965c3454c99)))) (.fork (.fork (.fork (.leaf 0x6a35a89)
      (.leaf 0x8f56281)) (.fork (.leaf 0x647cb5b) (.leaf 0x29177479d1c7431d023a1ce1f28908d0)))
      (.fork (.fork (.leaf 0x192324cc8b1) (.leaf 0x1775)) (.fork (.leaf 0x9f3ce95)
      (.leaf 0x3d00e3636e4b452c1ca8428a8a1d28608d621bc85b)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x24dc933) (.leaf 0x267c8a1)) (.leaf 0xa464fcd)) (.fork (.leaf 0x3edc9bd)
      (.leaf 0x5f217c65f117c2))) (.fork (.fork (.leaf 0x13a70444091)
      (.leaf 0x6a219345f8168c3a50a9f)) (.fork (.leaf 0x5a2cc9d)
      (.leaf 0x6a19a805a296883f10f5e3d08db93290b4421bc84b)))) (.fork (.fork (.fork
      (.leaf 0x5a3d68d) (.leaf 0x743dcfd)) (.fork (.leaf 0x58b4b47)
      (.leaf 0x3f34e833968e46349c869))) (.fork (.fork (.leaf 0x3f2c869) (.leaf 0x86)) (.fork
      (.leaf 0x7944e29) (.leaf 0x64657c2))))) (.fork (.fork (.fork (.fork (.leaf 0x32e8cb832d8cb4)
      (.leaf 0x26835f7d7af)) (.fork (.leaf 0x895ca49) (.leaf 0x14b442e08c7))) (.fork (.fork
      (.leaf 0x24f50474111) (.leaf 0xa4927d099f0e972a60944)) (.fork (.leaf 0x99e4d15)
      (.leaf 0x29219f2a67699d0e8d3a2893e)))) (.fork (.fork (.fork (.leaf 0x266e99b266a99a2666)
      (.leaf 0xa45e66f)) (.fork (.leaf 0x21112f44b95) (.leaf 0x9f38fc32a7412f))) (.fork (.fork
      (.leaf 0x23d48eb) (.leaf 0x9f55939643990c)) (.fork (.leaf 0x5f2cf49) (.leaf
      (words [0x472d10a9c2274855, 0xcdb83438c983258b, 0xf317af5994f633cf, 0x69e9a7264d17ce5,
      0x66a99a1a8a6a11a8, 0x9efa7bc99d2])))))))

/-- A part of `db6_1`. -/
def db6_1_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489d) (.leaf 0xd15))
      (.leaf 0x3f34fb9)) (.fork (.leaf 0xcc528649af) (.leaf 0xa242888a20))) (.fork (.fork
      (.leaf 0x3d3c0af) (.leaf 0x1a22633977a5898a39)) (.fork (.leaf 0x54c4c8f) (.leaf 0xe91))))
      (.fork (.fork (.fork (.leaf 0x448511f) (.leaf 0x291969fda6d)) (.fork (.leaf 0x44d4b1d)
      (.leaf 0xfcd3ef4d27))) (.fork (.fork (.leaf 0x250485b) (.leaf 0xdb826f0868)) (.fork
      (.leaf 0x649ce87) (.leaf 0xf5e3d04db93448c992f00b64))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f1cbc5) (.leaf 0x291b5a0d66f)) (.fork (.leaf 0x73fca21) (.leaf 0x79f4145))) (.fork
      (.fork (.leaf 0x1e6904c40e1) (.leaf 0x843a10483e8e3b28f88ea)) (.fork (.leaf 0x8e9cd13)
      (.leaf 0xfd03ef0dbf270886e)))) (.fork (.fork (.fork (.leaf 0x211e847211a8462116)
      (.leaf 0x8ed63b1)) (.fork (.leaf 0x6ef4bcf) (.leaf 0xa4929109f40fc334a0d222f50a9d250012f)))
      (.fork (.fork (.leaf 0x239c8c9) (.leaf 0x14f1)) (.fork (.leaf 0x3d8cf45)
      (.leaf 0x15364f9929244e8e8a3a10e822c1ca8a21a4855)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2984a5f) (.leaf 0x5f8568d)) (.fork (.leaf 0x5a2ca9f) (.leaf 0x44c4145))) (.fork
      (.fork (.leaf 0x30c0af) (.leaf 0x3960e4e3910e3a36e0c5b)) (.fork (.leaf 0x1a1d3354cb7)
      (.leaf 0x19212d68b562a748ae)))) (.fork (.fork (.fork (.leaf 0x6495923) (.leaf 0x27d57a25e63))
      (.fork (.leaf 0x5db4b51) (.leaf 0xc5b2a7414f))) (.fork (.fork (.leaf 0x599c89d)
      (.leaf 0x175d)) (.fork (.leaf 0x23c33a0ce51)
      (.leaf 0x27be5a4167c59d96713444c9a2f50b45228012f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3884e1d) (.leaf 0x63158bb)) (.fork (.leaf 0x99f4a99) (.leaf 0x2ed8b98))) (.fork
      (.fork (.leaf 0x2923053c12f) (.leaf 0x5f917da5f40f493290b50)) (.fork (.leaf 0x3f14dbf)
      (.leaf 0x6984dbe3448c99316cbd42f488a0)))) (.fork (.fork (.fork (.leaf 0x9f5e7d5)
      (.leaf 0xa4ae7cf)) (.fork (.leaf 0x99e4bc1) (.leaf 0x9f3a10c3f0cdb82f04b06))) (.fork (.fork
      (.leaf 0x940c90b) (.leaf 0x9f4cd152a6094a)) (.fork (.leaf 0x68b4f5f)
      (.leaf 0x36e085b04e0131))))))

/-- A part of `db6_1`. -/
def db6_1_96 : Bank ℕ :=
  .fork db6_1_94 db6_1_95

/-- A part of `db6_1`. -/
def db6_1_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x49c125) (.leaf 0xc99270c11b))
      (.leaf 0x8954fbd)) (.fork (.leaf 0x286c9a5) (.leaf 0x8e8224c3f08dbe346cd13316c127))) (.fork
      (.fork (.leaf 0x31fc087) (.leaf 0x2d98b5c2d48b482c3099f)) (.fork (.leaf 0x3f3cd27)
      (.leaf 0x3d48b45228086f)))) (.fork (.fork (.fork (.leaf 0x3eecfb7) (.leaf 0x27bb69dda61))
      (.fork (.leaf 0x3d0cb49) (.leaf 0x8ee23a88e8cd272f3ca56))) (.fork (.fork (.leaf 0xca12294855)
      (.leaf 0x9f3a7c49ee8fc5)) (.fork (.leaf 0x5e3ce45) (.leaf
      (words [0xaf22f88ba229c86f, 0xcab2f00b6326f49, 0x9d8fc03ee4f5e36e, 0x269c1a6c5f397b85,
      0x291ca461a7])))))) (.fork (.fork (.fork (.fork (.leaf 0x2e64b93) (.leaf 0x26775a1d661))
      (.fork (.leaf 0x6a34a9f) (.leaf 0x6ea411d))) (.fork (.fork (.leaf 0x1bb3049c0cb)
      (.leaf 0x69b1a6269608ba)) (.fork (.leaf 0x8434d25) (.leaf 0x99c411b)))) (.fork (.fork (.fork
      (.leaf 0x798de61) (.leaf 0x291189b6263)) (.fork (.leaf 0x1a632f1cb63)
      (.leaf 0xa495fae7e91e8674c8e9738d4cc028608da234084b))) (.fork (.fork (.leaf 0x1a7324c48bf)
      (.leaf 0x14e7)) (.fork (.leaf 0x3a5ce83) (.leaf 0x9f38fb836e0bd42c18869)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x270c9bd) (.leaf 0xbd3)) (.leaf 0x54453bd)) (.fork
      (.leaf 0x15372a7c9e5) (.leaf 0x79d9e7479c9e70))) (.fork (.fork (.leaf 0x2b40a3)
      (.leaf 0x7ed1e607431bb83f10bc7)) (.fork (.leaf 0x1903343ccab)
      (.leaf 0xa45a91499a4e832a28a8824d8934)))) (.fork (.fork (.fork (.leaf 0x5f757db)
      (.leaf 0x291f74b5d17)) (.fork (.leaf 0x16752f54b45) (.leaf 0x25143a60e8e3a0cdb8349ca88)))
      (.fork (.fork (.leaf 0x4fac949) (.leaf 0xb53)) (.fork (.leaf 0x8424e41)
      (.leaf 0x9efa66a3a04b072a60a8621a485504ec131))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3478d1c3468d18) (.leaf 0x5f957cb)) (.fork (.leaf 0x9434a5f) (.leaf 0x18c45dc0a2f)))
      (.fork (.fork (.leaf 0x267d053411b) (.leaf 0x4a5128a4a00f2131f0b28)) (.fork (.leaf 0xa43cd27)
      (.leaf 0xa470fc43a2cdb9316c11b)))) (.fork (.fork (.fork (.leaf 0x9a0667f) (.leaf 0x99ee66f))
      (.fork (.leaf 0x23b52f44bab)
      (.leaf 0x9f393d64f513d24a011213f34fc334a0d10316cbc12c18a91251c93b21a414d))) (.fork (.fork
      (.leaf 0x23fc8f5) (.leaf 0x27c869c9a633f0cd1a2f18b482c30a9e2a7099f24d893022fc127)) (.fork
      (.leaf 0x190d3f04f53) (.leaf 0x5968fc536e485504e012f))))))

/-- A part of `db6_1`. -/
def db6_1_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23988e423888e0)
      (.leaf 0x9f4da8c6a197e45f88fc33260b642d40b462d10b07)) (.leaf 0x9a04fbd)) (.fork
      (.leaf 0x3a14a89) (.leaf 0xe523940e4e))) (.fork (.fork (.leaf 0x113b053c07b)
      (.leaf 0x69d99225f3967a3a08a87)) (.fork (.leaf 0x16653464c97)
      (.leaf 0x27d69f527d03f08dbe3470a9c2a2086f216c11b)))) (.fork (.fork (.fork
      (.leaf 0x162e58b162a58a1626) (.leaf 0x7945bab)) (.fork (.leaf 0x2d34b43)
      (.leaf 0x3f34e8a3a0cd272a7ca8a269493221a4145))) (.fork (.fork (.leaf 0xf3f226c869)
      (.leaf 0xe3c2e50a4023b00f3)) (.fork (.leaf 0x6a24e95)
      (.leaf 0x1e8659ed61b3850b492a1ca2424cc8da23408a1))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3248c903238c8c) (.leaf 0x64957cb)) (.fork (.leaf 0x1fd12a44a37) (.leaf 0x89bc13b)))
      (.fork (.fork (.leaf 0x211904e40f3) (.leaf 0xa4527c099b0e812a20934)) (.fork (.leaf 0x9424d29)
      (.leaf 0x27ce9ee8fc5)))) (.fork (.fork (.fork (.leaf 0x23bc8eea3b88eda3b4) (.leaf 0x9eee66d))
      (.fork (.leaf 0x7944bc1) (.leaf 0x1fc47a19e7c74c9d283850cc0286094724f485b))) (.fork (.fork
      (.leaf 0x1d1d24c48cd) (.leaf 0x1fb87941cfc6ef0fd03f38fc13ef0fba2c1c127)) (.fork
      (.leaf 0x5a1cf43)
      (.leaf 0x9f0a7ba649992464797d05f397ca3ee0f4c3a1cca42f48bd02d1493322fc12f)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a7ca99) (.leaf 0x698d667)) (.fork (.leaf 0x5f94a9d)
      (.leaf 0x54e414d))) (.fork (.fork (.leaf 0x18b1032c0b9) (.leaf 0x24fe8eaa2568408d1d)) (.fork
      (.leaf 0x6a04cb7) (.leaf 0x6984fc33f00d243264b44267c8a0)))) (.fork (.fork (.fork
      (.leaf 0x1a666991a626981a5e) (.leaf 0x8e960fd)) (.fork (.leaf 0x5f84b4d)
      (.leaf 0xa49291aa440fce3488bce))) (.fork (.fork (.leaf 0x22bc8a5) (.leaf 0xe8)) (.fork
      (.leaf 0x99c4e8d) (.leaf 0x3d70f4a3d20f3e36e0c9a26f49a9))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a18e843a08e80) (.leaf 0x27d764e5911)) (.fork (.leaf 0xa464a8f)
      (.leaf 0x5f997dc5f48f49))) (.fork (.fork (.leaf 0x215484b) (.leaf 0x6a19a7c69c8f61)) (.fork
      (.leaf 0x4a0ce87) (.leaf 0x6a0992e5f696863a38a92)))) (.fork (.fork (.fork (.leaf 0xa4a6925)
      (.leaf 0xa4ae917)) (.fork (.leaf 0xa474bd1) (.leaf
      (words [0x9a3258a8926f486f, 0x4cb832d0cae3284c, 0xec0fd13f0cfb9349, 0xa64c992264117ce5,
      0x92ba44668169a993, 0x2])))) (.fork (.fork (.leaf 0x99ec94b)
      (.leaf 0x2922a46a7d49f126723f10e953a3ce83316ca9e2a7094a2520124)) (.fork (.leaf 0x6a0cf61)
      (.leaf 0x36e0934053411b))))))

/-- A part of `db6_1`. -/
def db6_1_99 : Bank ℕ :=
  .fork db6_1_97 db6_1_98

/-- A part of `db6_1`. -/
def db6_1_100 : Bank ℕ :=
  .fork db6_1_96 db6_1_99

/-- A part of `db6_1`. -/
def db6_1_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0xdb83260bbe228411b))
      (.leaf 0x7eecfcb)) (.fork (.leaf 0x251493b) (.leaf 0x25083f14d27346cc5b04bc127))) (.fork
      (.fork (.leaf 0x2cd4091) (.leaf 0x152c4f6128444c093f)) (.fork (.leaf 0x3d5ccaf)
      (.leaf 0x19345a4968059d96743d08f4032b4b4522c48a021bc14d)))) (.fork (.fork (.fork
      (.leaf 0x3d5cf55) (.leaf 0x69b5a59)) (.fork (.leaf 0xe5f2eccb0d)
      (.leaf 0x94223b884321043ef4e4038f8e3c349cd152eeca56216811b))) (.fork (.fork (.leaf 0x251484b)
      (.leaf 0x9a0a67899b8fb93450bc0)) (.fork (.leaf 0x59dce83) (.leaf 0xfcc3264b62))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2d6cb57) (.leaf 0x1fc759ed62b)) (.fork (.leaf 0x69e4a8b)
      (.leaf 0x695c11b))) (.fork (.fork (.leaf 0x1a7d05140c1) (.leaf 0x59b9664596889a)) (.fork
      (.leaf 0x1fb7346cce3) (.leaf 0xd283490d22)))) (.fork (.fork (.fork (.leaf 0x743dd0d)
      (.leaf 0x267789ee253)) (.fork (.leaf 0x688cb67) (.leaf 0xcc828808d1))) (.fork (.fork
      (.leaf 0x1a17233c8bf) (.leaf 0x18d9)) (.fork (.leaf 0xa47ce8f)
      (.leaf 0x1ba83f2cf5e38d0db82f40b4528d8a2023308a121a085b053012f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2524945) (.leaf 0xfcc)) (.leaf 0xa4a4fd1)) (.fork
      (.leaf 0x113b2a7c9c7) (.leaf 0x68a9a286899a22))) (.fork (.fork (.leaf 0x14e703fc099)
      (.leaf 0x38d8e2c3888e1836f8b07)) (.fork (.leaf 0x5f2cca3)
      (.leaf 0x290e69e9a7259d8fc43ef0f5e3d08e8638f8db934a0b4424d885104e411b)))) (.fork (.fork
      (.fork (.leaf 0x17c85f197c45f097c0) (.leaf 0x267d74c5cff)) (.fork (.leaf 0x165d2f04b49)
      (.leaf 0xfcd38f4d27))) (.fork (.fork (.leaf 0x4a3c947) (.leaf 0x9e1)) (.fork
      (.leaf 0x1fd13a34e33) (.leaf 0x8ae229089d))))) (.fork (.fork (.fork (.fork (.leaf 0x338ccdf)
      (.leaf 0x27d55f957bd)) (.fork (.leaf 0x8eaca53) (.leaf 0x2d98b482c309a5))) (.fork (.fork
      (.leaf 0x4c411d) (.leaf 0x251093a24c086f215084a)) (.fork (.leaf 0x9eecd1b)
      (.leaf 0x9f5a7cc9f08fc4)))) (.fork (.fork (.fork (.leaf 0x99de673) (.leaf 0xa4ae67b)) (.fork
      (.leaf 0x22612f44ba1) (.leaf 0x210c3f40fc33ef0db82f04b062a7014f))) (.fork (.fork
      (.leaf 0x84348ef) (.leaf 0x6a21a7264e993264897e65f7968c59d8e9432b8a9e2a70a89252886f)) (.fork
      (.leaf 0x3d74f53) (.leaf 0x851053413904bc11b))))))

/-- A part of `db6_1`. -/
def db6_1_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb) (.leaf 0x2675))
      (.leaf 0x99dcfbb)) (.fork (.leaf 0x34a49af) (.leaf 0xbaa2ea0ba6))) (.fork (.fork
      (.leaf 0x10c3035c07b) (.leaf 0x698190c5ee1664)) (.fork (.leaf 0x1617332cc99)
      (.leaf 0x27c9)))) (.fork (.fork (.fork (.leaf 0x4f553d1) (.leaf 0x6a1da73)) (.fork
      (.leaf 0x4f64b2f) (.leaf
      (words [0x92269490223f88ec, 0xd0e2e98b942a50a, 0xa34e833918d27345, 0x8945e3cc8ea22783,
      0x267899c252])))) (.fork (.fork (.leaf 0x3a14935) (.leaf 0xf483280b4c22900af)) (.fork
      (.leaf 0x68b4e3d) (.leaf 0xfbc3d8cf5e3448c99216812f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f54bd1) (.leaf 0x5a4d677)) (.fork (.leaf 0x796ca2b) (.leaf 0x83e411d))) (.fork
      (.fork (.leaf 0x1fd905340e9) (.leaf 0x8eea3b08e98e512958902)) (.fork (.leaf 0x23c9)
      (.leaf 0x291899c0e8f)))) (.fork (.fork (.fork (.leaf 0x2268899a264898a260)
      (.leaf 0x266d94664fb)) (.fork (.leaf 0x7414bbf)
      (.leaf 0x292999f666b7f11e5174c9d187441d067411d027401bc828b8a2424c48d0))) (.fork (.fork
      (.leaf 0x1bdf251c8c5) (.leaf 0x9f527ca9f00fc13470127)) (.fork (.leaf 0x16653f04f3f)
      (.leaf 0x2a3893f)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a2ca89)
      (.leaf 0x649d67f)) (.fork (.leaf 0x5f2ca87) (.leaf 0x4f24131))) (.fork (.fork
      (.leaf 0x17bb049c0af) (.leaf 0x1a4a6901a3668b0cb9)) (.fork (.leaf 0x1a6b348ccb5)
      (.leaf 0x599cfc33260b44)))) (.fork (.fork (.fork (.leaf 0x1a206879a1c6869a18)
      (.leaf 0x7a2de77)) (.fork (.leaf 0x17c52f44b4f)
      (.leaf 0x99dda8669f0fc334a4bc72d14b0c2a749a5216c127))) (.fork (.fork (.leaf 0x168324ec89b)
      (.leaf 0xe23)) (.fork (.leaf 0x25213a34e5b) (.leaf 0xfb9344cc5b2f509bc))))) (.fork (.fork
      (.fork (.fork (.leaf 0x3928e483918e44) (.leaf 0x268164e5909)) (.fork (.leaf 0x9f3ca9d)
      (.leaf 0x7461d0e7410e1d))) (.fork (.fork (.leaf 0x26a4855) (.leaf 0x64d992c6488f5532b0b58))
      (.fork (.leaf 0x44c4e8f) (.leaf
      (words [0x8826f09302268851, 0x8b442a78a9c2a48a, 0x464d153448c612d1, 0x3f30fbc3d7cd283,
      0x7c45a1968459c0fd, 0x291ca439]))))) (.fork (.fork (.fork (.leaf 0xa46e919)
      (.leaf 0x9f5e7c5)) (.fork (.leaf 0x9f44bc5) (.leaf 0x190f))) (.fork (.fork
      (.leaf 0x252d252490f) (.leaf 0x27c899d1a7259d8e9636e0b062a6ca5626f094824d09320530142)) (.fork
      (.leaf 0x1a633f0cf5f) (.leaf 0xdb8216c11b))))))

/-- A part of `db6_1`. -/
def db6_1_103 : Bank ℕ :=
  .fork db6_1_101 db6_1_102

/-- A part of `db6_1`. -/
def db6_1_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214084a) (.leaf 0xbbe2c1c11b))
      (.leaf 0x8eacfc5)) (.fork (.leaf 0x2f549a5) (.leaf 0x23b58410fbd38ecd152eec11b))) (.fork
      (.fork (.leaf 0x34a4131) (.leaf 0xf603d58f4c3d089bd)) (.fork (.leaf 0x44ecc75)
      (.leaf 0x99a8fce3f10fbc3a28db934a0d222f00a9c2a48142)))) (.fork (.fork (.fork
      (.leaf 0x3f14fc3) (.leaf 0x27d36a1da61)) (.fork (.leaf 0x3eecbc1)
      (.leaf 0x23a88e98e4f349c902))) (.fork (.fork (.leaf 0xce3238c85b) (.leaf 0xa48a918a438fcf))
      (.fork (.leaf 0x5f7ce9b) (.leaf 0xf5e3d04db93264bc0228412e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f00bbe2ef0bba) (.leaf 0x27d15a35665)) (.fork (.leaf 0x6ef4a1d) (.leaf 0x744412f)))
      (.fork (.fork (.leaf 0x1d1104bc0d7) (.leaf 0x7441d0673f0e21)) (.fork (.leaf 0x894cd13)
      (.leaf 0x6989666)))) (.fork (.fork (.fork (.leaf 0x7eddfb1) (.leaf 0x8ed63a7)) (.fork
      (.leaf 0x69ccb67) (.leaf 0x2925a48291a3f38fc338c8cde3314a9d212c12f))) (.fork (.fork
      (.leaf 0x1a8324fc8bf) (.leaf 0x18f7)) (.fork (.leaf 0x4e4cf2b) (.leaf
      (words [0x9e2a2889a216c12f, 0x8bce2d88b4c2c1ca, 0x6e0caa3260bd42f4, 0x43d80f5e3d00e9a3,
      0x92864797de5f297c, 0xa4729109f49]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e8a3828d8a34) (.leaf 0x17c5)) (.leaf 0x5da5615)) (.fork (.leaf 0x59dca8b)
      (.leaf 0x8f1a3c48f0a3c0))) (.fork (.fork (.leaf 0x164504240a3) (.leaf 0x7f41e7c74a1bd4))
      (.fork (.leaf 0x647ccad) (.leaf 0x1a725f30f533d30f4236e0cae2d889bd24d8139)))) (.fork (.fork
      (.fork (.leaf 0x6425905) (.leaf 0x799de51)) (.fork (.leaf 0x5a34b43)
      (.leaf 0x3f0cfba3a0cd27))) (.fork (.fork (.leaf 0x161123148a1) (.leaf 0xb5d)) (.fork
      (.leaf 0x895ce45) (.leaf 0x16702f50bd02d9cb4522fc12f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x34a4d25) (.leaf 0x69ad917)) (.fork (.leaf 0x999ca89) (.leaf 0x38d8e1836f8b07)))
      (.fork (.fork (.leaf 0x27d3053c127) (.leaf 0x54d952c5488f39)) (.fork (.leaf 0xa49cd25)
      (.leaf 0x541910a3f34fc0316cbd1252485b0534131)))) (.fork (.fork (.fork (.leaf 0x9f367cb)
      (.leaf 0xa43e7c3)) (.fork (.leaf 0x2f44bbd) (.leaf 0x99d0fc33ef4db82f04b062a70869))) (.fork
      (.fork (.leaf 0x8e94901) (.leaf 0x2ee8b072a149bd252c93321a014d)) (.fork (.leaf 0x64ccf53)
      (.leaf 0xdb8344885104e0131))))))

/-- A part of `db6_1`. -/
def db6_1_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x240c8ff) (.leaf 0xe59))
      (.leaf 0x9f3cfc3)) (.fork (.leaf 0x3d0c9c3) (.leaf 0x58b962c58a9626))) (.fork (.fork
      (.leaf 0x127504c4087) (.leaf 0x6a0992e5f696863a38a91)) (.fork (.leaf 0x59e4c97)
      (.leaf 0x3eecdbe316cbd4)))) (.fork (.fork (.fork (.leaf 0x59c566f) (.leaf 0x7945cfd)) (.fork
      (.leaf 0x583cb49) (.leaf 0xe963a50949))) (.fork (.fork (.leaf 0xf5f22fc86f)
      (.leaf 0x3f40d282f5012f)) (.fork (.leaf 0x73f4e1f) (.leaf 0xdb83448c5b2f00bbe2a70855)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3298ca43288ca0) (.leaf 0x6a0d7d5)) (.fork
      (.leaf 0x211b2a1ca41) (.leaf 0x93d411d))) (.fork (.fork (.leaf 0x2283053c0ff)
      (.leaf 0xa4827cc99e0e8b2a50940)) (.fork (.leaf 0x99a4d0f) (.leaf 0x3f04bc9)))) (.fork (.fork
      (.fork (.leaf 0x2506941250294024fe) (.leaf 0x9f3e681)) (.fork (.leaf 0x7ee4bcf) (.leaf
      (words [0x2e28a899e212812f, 0xccd22f44bc82c1ca, 0xe91bba6ea0fc3338, 0xea4527d29f227be7,
      0xa4a291])))) (.fork (.fork (.leaf 0x1e7324cc8d9)
      (.leaf 0x291199bde8679f1d3274a0e8738c8e143454bd328b8a2424cc8da2340131)) (.fork
      (.leaf 0x5d9cf49) (.leaf 0xdb821a0851)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca8b282c98b24) (.leaf 0x585d609)) (.fork (.leaf 0x6494a8b) (.leaf 0x5ec411d)))
      (.fork (.fork (.leaf 0x191904c40b9) (.leaf 0x12e049011a)) (.fork (.leaf 0x1ba93444cc5)
      (.leaf 0x1a613f14d1132648a0)))) (.fork (.fork (.fork (.leaf 0x69eda75) (.leaf 0x266d84760ff))
      (.fork (.leaf 0x19112f24b5b) (.leaf
      (words [0xda234084a051412f, 0x8bc02a7494a24c48, 0xee8e973a1cd292f3, 0x26f21a863f38fc33,
      0x66b99a1fc47a19d3, 0xaa91a9f5a7d29f3a, 0xa4])))) (.fork (.fork (.leaf 0x17cb24cc8a9)
      (.leaf 0xe0)) (.fork (.leaf 0x9a0ce99)
      (.leaf 0x291c99fa66669c96763a68e9936e4d1c2a1094a212c12f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a3ce8d) (.leaf 0x292964e591b)) (.fork (.leaf 0x2a6ca87) (.leaf 0x3d00c982d1089c)))
      (.fork (.fork (.leaf 0xb6322fc851) (.leaf 0x7f61fce7f10cdc)) (.fork (.leaf 0x4e74e4f)
      (.leaf 0xa4717d53ef0fb63440b642d10851)))) (.fork (.fork (.fork (.leaf 0x23740e1)
      (.leaf 0x2ce0b2e2c90b1a2c1884b)) (.fork (.leaf 0xe153314c61) (.leaf 0xfc7))) (.fork (.fork
      (.leaf 0x9f1493b) (.leaf 0x2922a46a7d49f127c299ea6723f10e983a58e8f316ca9e2a7094a2520124))
      (.fork (.leaf 0x6ea4fb9) (.leaf 0xfc336e0d1b3260bd3228411b))))))

/-- A part of `db6_1`. -/
def db6_1_106 : Bank ℕ :=
  .fork db6_1_104 db6_1_105

/-- A part of `db6_1`. -/
def db6_1_107 : Bank ℕ :=
  .fork db6_1_103 db6_1_106

/-- A part of `db6_1`. -/
def db6_1_108 : Bank ℕ :=
  .fork db6_1_100 db6_1_107

/-- A part of `db6_1`. -/
def db6_1_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0xdb824d411b))
      (.leaf 0x7994fcb)) (.fork (.leaf 0xa494945) (.leaf 0x26713f08db93470c5b0514124))) (.fork
      (.fork (.leaf 0x2a2c13b) (.leaf 0x54913d049f11283a00933)) (.fork (.leaf 0x3d0cc9b)
      (.leaf 0xc98228489c21bc851)))) (.fork (.fork (.fork (.leaf 0x3d34f4b) (.leaf 0x686da11))
      (.fork (.leaf 0xe3d2e64b0d) (.leaf 0x3938ba629488fe))) (.fork (.fork (.leaf 0x2f2c851)
      (.leaf 0x9a0267699b0fb73448bbe)) (.fork (.leaf 0x54dce97) (.leaf 0xfcc3d7cc99))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2d3cb4d) (.leaf 0x1d1359bd615)) (.fork (.leaf 0x1a69)
      (.leaf 0x648c13b))) (.fork (.fork (.leaf 0x1a57046c0c1) (.leaf 0x3f30fc23ee0dbf)) (.fork
      (.leaf 0x1e593454cd5) (.leaf 0x93e24f093a)))) (.fork (.fork (.fork
      (.leaf 0x1bce6f31bca6f21bc6) (.leaf 0x898624f)) (.fork (.leaf 0x6814b67)
      (.leaf 0xcd228a88db))) (.fork (.fork (.leaf 0x193525148af) (.leaf 0xf2)) (.fork
      (.leaf 0xa43ce83) (.leaf 0x7ee4f402f4cb45216c12f)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x24fc93b) (.leaf 0x8b9)) (.leaf 0xa48cfcb)) (.fork (.leaf 0x2a749c3)
      (.leaf 0x647191a6461916))) (.fork (.fork (.leaf 0x13dd0514091)
      (.leaf 0x28e8a302898a1c27089a5)) (.fork (.leaf 0x17b13444ca3)
      (.leaf 0xa488fc436e4bd42f38a9c21bc85b04e411b)))) (.fork (.fork (.fork
      (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x266b748dcfd)) (.fork (.leaf 0x165d2ef4b45)
      (.leaf 0x3f34e3c349c869))) (.fork (.fork (.leaf 0x44ec94b) (.leaf 0x9b)) (.fork
      (.leaf 0x1e873a5ce29) (.leaf 0x19365f116783edccac3280bd32d8cb0c2a2c11b))))) (.fork (.fork
      (.fork (.fork (.leaf 0x3314cc1) (.leaf 0x27c15f4d7bd)) (.fork (.leaf 0x22812a64a49)
      (.leaf 0x139248f88f9))) (.fork (.fork (.leaf 0x250b04bc111) (.leaf 0xa48a7ce99e8e99)) (.fork
      (.leaf 0x99ecd15) (.leaf 0x1a72698cfc33468bc62d20b0c2a78a9c267c93624c08bf)))) (.fork (.fork
      (.fork (.leaf 0x99b666b) (.leaf 0xa486671)) (.fork (.leaf 0x2eccb9f)
      (.leaf 0x2922a438fc338f8d152f50bbe2c18851))) (.fork (.fork (.leaf 0x84048f1)
      (.leaf 0x1a8864d17e05a30e942a78a9c)) (.fork (.leaf 0x5f54f49) (.leaf 0x21bc85b))))))

/-- A part of `db6_1`. -/
def db6_1_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c48af) (.leaf 0x1ba9))
      (.leaf 0x99bcfbb)) (.fork (.leaf 0x295c9af) (.leaf 0xb282c98b24))) (.fork (.fork
      (.leaf 0x3f44131) (.leaf 0x1a4a63d97a25938a61)) (.fork (.leaf 0x3284c97) (.leaf 0x1a7d))))
      (.fork (.fork (.fork (.leaf 0x4a3528b) (.leaf 0x29276a2da6d)) (.fork (.leaf 0x2cbcb25)
      (.leaf 0x3f34e8a3a0cd2725248f421a4145))) (.fork (.fork (.leaf 0x38ac8db)
      (.leaf 0xf2a3208b2e2768091)) (.fork (.leaf 0x64cce99) (.leaf 0x3d78f4136e4c99))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f44bcf) (.leaf 0x29275a3d671)) (.fork (.leaf 0x1d1f2a1ca23)
      (.leaf 0x7ee4131))) (.fork (.fork (.leaf 0x1faf049c0e9) (.leaf 0x89a225e8950e4529388fa))
      (.fork (.leaf 0x8eacd1b) (.leaf 0x93d0e5d)))) (.fork (.fork (.fork
      (.leaf 0x213284c212e84b212a) (.leaf 0x8f2e3c1)) (.fork (.leaf 0x6f14bd3)
      (.leaf 0xa49a9249f41a863478d1c343cbc02a74946))) (.fork (.fork (.leaf 0x1bcb24cc8c5)
      (.leaf 0x9f4a7c89ef8fc336e0d263448bd22f14bbe)) (.fork (.leaf 0x593cf41)
      (.leaf 0xf402d14b07267c12e)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a24a85)
      (.leaf 0x6425661)) (.fork (.leaf 0x17ad) (.leaf 0x49d4131))) (.fork (.fork
      (.leaf 0x177b03a40af) (.leaf 0x13a64e713924e20c87)) (.fork (.leaf 0x1a613464cb5) (.leaf
      (words [0x8a26a493422e012f, 0xb5a2d58b442a74a, 0xa28fd13f04e97347, 0x29999a8664619045,
      0x291]))))) (.fork (.fork (.fork (.leaf 0x64ed935) (.leaf 0x291f7a05e6b)) (.fork
      (.leaf 0x5ddcb51) (.leaf 0x3f0cc5b2a7412f))) (.fork (.fork (.leaf 0x167724cc8a1)
      (.leaf 0xd6)) (.fork (.leaf 0x9414e5f) (.leaf 0xf5f3450d1232ecc99316c8a0))))) (.fork (.fork
      (.fork (.fork (.leaf 0x38dce33) (.leaf 0x266d6495909)) (.fork (.leaf 0x9efca87)
      (.leaf 0x164e58c0c9b))) (.fork (.fork (.leaf 0x50c139) (.leaf 0x5f997dc5f48f4b3298b52))
      (.fork (.leaf 0x3a64dbf) (.leaf 0x291ca439a6d5a1968459bcfcf2d90b462d10b07)))) (.fork (.fork
      (.fork (.leaf 0xa456911) (.leaf 0x9f467bb)) (.fork (.leaf 0x99ecbc1) (.leaf 0x126))) (.fork
      (.fork (.leaf 0x251724cc90b) (.leaf 0xb0d2a6c94723c08ea21b885b214414f)) (.fork
      (.leaf 0x1a593ef4f63) (.leaf 0xfce04e011b))))))

/-- A part of `db6_1`. -/
def db6_1_111 : Bank ℕ :=
  .fork db6_1_109 db6_1_110

/-- A part of `db6_1`. -/
def db6_1_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x326411b))
      (.leaf 0x8994fcd)) (.fork (.leaf 0xb9529149a5) (.leaf 0x3f10db93470c5b2f0011b))) (.fork
      (.fork (.leaf 0x333c0d7) (.leaf 0x32e8cb03298c9c31809a9)) (.fork (.leaf 0x1117346cc71)
      (.leaf 0x9f11a8f69dda613ee8f4136e4bd42f40b45)))) (.fork (.fork (.fork (.leaf 0x3ef4fbb)
      (.leaf 0x27bf69eda67)) (.fork (.leaf 0x3d84b65) (.leaf 0xfcd3ef4d272f0085a))) (.fork (.fork
      (.leaf 0xcb522e4855) (.leaf 0xa49291aa440fcd3488bce)) (.fork (.leaf 0x5f4ce87)
      (.leaf 0xfcc3264868))))) (.fork (.fork (.fork (.fork (.leaf 0x2eb0baa2ea0ba6)
      (.leaf 0x26815a4d65f)) (.fork (.leaf 0x28dca19) (.leaf 0x6f24139))) (.fork (.fork
      (.leaf 0x1bdd05340cb) (.leaf 0x7459d0c7408e1d28908d0)) (.fork (.leaf 0x2117)
      (.leaf 0x9f3c14d)))) (.fork (.fork (.fork (.leaf 0x79cde71) (.leaf 0x94363b5)) (.fork
      (.leaf 0x1a6d2f54b67) (.leaf 0xc6126bc85b))) (.fork (.fork (.leaf 0x1a7b24cc8bf)
      (.leaf 0x110)) (.fork (.leaf 0x11213f34f19) (.leaf 0x5f5566e3ee4f5e3d00d1126f489a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2874a19) (.leaf 0xc99)) (.leaf 0x4f953cf))
      (.fork (.leaf 0x1663) (.leaf 0x84ca13084ba12c))) (.fork (.fork (.leaf 0x1613035c0a3)
      (.leaf 0x1fb87991d106ef0bd3)) (.fork (.leaf 0x19133474caf) (.leaf 0x1a873d80f5e)))) (.fork
      (.fork (.fork (.leaf 0x18cc63298c863198c4) (.leaf 0x74ddd23)) (.fork (.leaf 0x59dcb49)
      (.leaf 0x2a78a982a28a8824c414d))) (.fork (.fork (.leaf 0x229489b) (.leaf 0xc0)) (.fork
      (.leaf 0x21253a34e3d) (.leaf 0x3f08bc9))))) (.fork (.fork (.fork (.fork
      (.leaf 0x34a0d263490d22) (.leaf 0x684d8bb)) (.fork (.leaf 0x252b2a6ca5f)
      (.leaf 0x18ec5e60a57))) (.fork (.fork (.leaf 0x27bb04e4127) (.leaf 0x4fa13de4f50f2b3218b32))
      (.fork (.leaf 0xa464d27) (.leaf 0x7f11e8674c8e14286094724f485b)))) (.fork (.fork (.fork
      (.leaf 0x9f067bd) (.leaf 0x99ee675)) (.fork (.leaf 0x250d2f44bb3)
      (.leaf 0x9f38fc33edcdb82f04b060534131))) (.fork (.fork (.leaf 0x89848f7)
      (.leaf 0x2c1ca982a2893321a4855)) (.fork (.leaf 0x647cf55)
      (.leaf 0x26835a4168a3f34fc33a08b642d18b072a1c85b2144138))))))

/-- A part of `db6_1`. -/
def db6_1_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23c48ed) (.leaf 0xdbf))
      (.leaf 0x9f0cfc5)) (.fork (.leaf 0x3a3ca95) (.leaf 0x4f093c04ef93bc))) (.fork (.fork
      (.leaf 0x122b03a4087) (.leaf 0x6a0192c5f616843a30a8f)) (.fork (.leaf 0x167534a4c99)
      (.leaf 0x2920a47a91c3d78f423a28db93290a9c2a289c3252085b)))) (.fork (.fork (.fork
      (.leaf 0x166a59a16665991662) (.leaf 0x27d56f8dbb9)) (.fork (.leaf 0x5824b45)
      (.leaf 0x9a0e3cc8f08fcd3a6ce51349ca9e2980a56251c869))) (.fork (.fork (.leaf 0xf4d22a486f)
      (.leaf 0xe5a2ec8a5e2428111)) (.fork (.leaf 0x1bcf3a1ce15)
      (.leaf 0x3ef0f633d78f3f3264bc02d9085a))))) (.fork (.fork (.fork (.fork (.leaf 0x3274c97)
      (.leaf 0x69cd7d3)) (.fork (.leaf 0x298ca45) (.leaf 0x8ebc127))) (.fork (.fork
      (.leaf 0x225b049c0ff) (.leaf 0xa45a7c299b8e832a28936)) (.fork (.leaf 0x2527)
      (.leaf 0x9f4a7be3f0cdb83448bd22f14bbe)))) (.fork (.fork (.fork (.leaf 0x8f0e3c1)
      (.leaf 0x9f1e673)) (.fork (.leaf 0x79b4bd3) (.leaf 0x1e8679f1d3274a1bc832f894724f48e3)))
      (.fork (.fork (.leaf 0x796c8d7) (.leaf 0x942210c3f40fce3ee4d1c316c11b)) (.fork
      (.leaf 0x5a2cf45) (.leaf 0x266a3f38fc436e4d102f00139)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c30b06) (.leaf 0x69ed67f)) (.fork (.leaf 0x190b) (.leaf 0x59e4139))) (.fork (.fork
      (.leaf 0x18d903cc0b9) (.leaf 0x947a3ca89da122)) (.fork (.leaf 0x6a1ccb9)
      (.leaf 0xe983a58d193448bc6)))) (.fork (.fork (.fork (.leaf 0x1a7069b9a6c69a9a68)
      (.leaf 0x9486125)) (.fork (.leaf 0x6314b59)
      (.leaf 0xa4427bc3f38fc33a1cd223438bd42f48bd02a74936215412f))) (.fork (.fork (.leaf 0x5ec48a7)
      (.leaf 0x177b)) (.fork (.leaf 0x99ece97) (.leaf 0x7ee1bbc2f4c12f))))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a1ce85) (.leaf 0x2911647d919)) (.fork (.leaf 0xa48ca9d)
      (.leaf 0x3c60c702c709c8))) (.fork (.fork (.leaf 0xb452284851) (.leaf 0x6f89bd86f38cc4))
      (.fork (.leaf 0x4a4ce97) (.leaf 0xa4727be3f30fb93a54e8336fcd122f00a9c2a249bd252c14d))))
      (.fork (.fork (.fork (.leaf 0xa4ae929) (.leaf 0xa4ae919)) (.fork (.leaf 0x31bcc5b) (.leaf
      (words [0x992a249bd252086f, 0x8ca43268c962a70a, 0xa54d2532e0cb432b, 0x659b8fd13f0cfb93,
      0x7e05f797ce5ec167, 0xe993264899045f99, 0xa44666f69c9a6a64, 0x292b])))) (.fork (.fork
      (.leaf 0x9eec935) (.leaf 0xe8324d4139)) (.fork (.leaf 0x6a1cf5d)
      (.leaf 0x36e0bc72efc933228411b))))))

/-- A part of `db6_1`. -/
def db6_1_114 : Bank ℕ :=
  .fork db6_1_112 db6_1_113

/-- A part of `db6_1`. -/
def db6_1_115 : Bank ℕ :=
  .fork db6_1_111 db6_1_114

/-- A part of `db6_1`. -/
def db6_1_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0x3ef0db82ef811b))
      (.leaf 0x8414fc1)) (.fork (.leaf 0x2d1c9a5) (.leaf 0x9f427ce9f10fc534a0a9c2a4812f))) (.fork
      (.fork (.leaf 0x2eb4109) (.leaf 0x22f88b422a88a0)) (.fork (.leaf 0x3eecd13)
      (.leaf 0x19183ef0f5e3d08caa2f00b582d58868)))) (.fork (.fork (.fork (.leaf 0x3d8cf5f)
      (.leaf 0x267169fda59)) (.fork (.leaf 0x3a1cb0d) (.leaf 0x8e88fcd3ef4d273444bbb26bc902)))
      (.fork (.fork (.leaf 0x324485b) (.leaf 0x9f5a7cc9f08fc13478bca)) (.fork (.leaf 0x5a2ce97)
      (.leaf
      (words [0x9226f49af229c86f, 0xdb83280bc62f00a, 0x9d8fc33ee4f5e3d0, 0xe69c97d45f397b85,
      0x291ca4627c])))))) (.fork (.fork (.fork (.fork (.leaf 0x2d9cb61) (.leaf 0x266f59fd65d))
      (.fork (.leaf 0x6a1ca99) (.leaf 0x69f4145))) (.fork (.fork (.leaf 0x3540cb)
      (.leaf 0x645990c64088ae)) (.fork (.leaf 0x83e4d11) (.leaf 0x17be5ef17b8)))) (.fork (.fork
      (.fork (.leaf 0x747dd1d) (.leaf 0x8986257)) (.fork (.leaf 0x1a5d2efcb65)
      (.leaf 0x1e647940e343880e1c3858cd23300b0728a8a18234084b))) (.fork (.fork (.leaf 0x698c8bb)
      (.leaf 0xa4f)) (.fork (.leaf 0xa48ce9b) (.leaf
      (words [0xbd251089a216c14d, 0xc982f50bce2d309, 0x9b8f603d78f4036e, 0x864797de5f1168a5,
      0x1a8664d192]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c949)
      (.leaf 0xfd1)) (.leaf 0x27d54a5526f)) (.fork (.leaf 0x13e52a649db) (.leaf 0x6f39bcc6f29bc8)))
      (.fork (.fork (.leaf 0x152504e4099) (.leaf 0x1a226861a0e6810b65)) (.fork (.leaf 0x5f8cca3)
      (.leaf
      (words [0xc02d8499f22b8868, 0x4d283488caa3288b, 0xd80f5e3d08e8236e, 0x45f38fce3f10fbc3,
      0x99a9a8a64617d]))))) (.fork (.fork (.fork (.leaf 0x5f3d7cd) (.leaf 0x29177485d17)) (.fork
      (.leaf 0x16692f24b49) (.leaf 0x349c131))) (.fork (.fork (.leaf 0x4f54935) (.leaf 0xa2))
      (.fork (.leaf 0x396ce3d) (.leaf 0x1a722f24b5b2d14b072a7099f))))) (.fork (.fork (.fork (.fork
      (.leaf 0x3454d0f) (.leaf 0x29115f2d7c5)) (.fork (.leaf 0x23d52a64a53) (.leaf 0x1a045820a1b)))
      (.fork (.fork (.leaf 0x266b04ec11d) (.leaf 0x3a50e8a3a00db93168b06)) (.fork (.leaf 0x9f4cd1b)
      (.leaf 0x3a3cc5b2a70948)))) (.fork (.fork (.fork (.leaf 0x26829a0267e99f267a)
      (.leaf 0x99ce669)) (.fork (.leaf 0x23a92f04ba9) (.leaf 0x4484fcd31c0bd1))) (.fork (.fork
      (.leaf 0x212524f48ed) (.leaf 0x64e993532b8caa2a248ae)) (.fork (.leaf 0x63b4f53)
      (.leaf 0x165a36e0d12215412f))))))

/-- A part of `db6_1`. -/
def db6_1_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23488d023388cc) (.leaf 0xfcf))
      (.leaf 0x99ecfb9)) (.fork (.leaf 0x385ca1d) (.leaf 0xcae32b0caa))) (.fork (.fork
      (.leaf 0x110b046c07b) (.leaf 0x69b19185f11670)) (.fork (.leaf 0x165f344cc9b)
      (.leaf 0x3f14dbe2d10a9d22fc86f)))) (.fork (.fork (.fork (.leaf 0x153e54f153a54e1536)
      (.leaf 0x6a1da75)) (.fork (.leaf 0x54c4b3b) (.leaf 0xe503918e3e38f0e3a316ca5629309a9)))
      (.fork (.fork (.leaf 0x3a3c941) (.leaf 0xe143300a1823100cb)) (.fork (.leaf 0x69f4e8f) (.leaf
      (words [0x9e2a3c9c3228411b, 0xbd02d90b632c1ca, 0x440d0e3280c992f5, 0x43f0cfb73cfce9a3,
      0xa5d64d993264817c, 0x1a8e6a21a7869c9])))))) (.fork (.fork (.fork (.fork
      (.leaf 0x31d0c7231c0c6e) (.leaf 0x5a35683)) (.fork (.leaf 0x7ee4a35) (.leaf 0x8464139)))
      (.fork (.fork (.leaf 0x20f904740f3) (.leaf 0x943a50493e8e5b298090c)) (.fork (.leaf 0x93d4d15)
      (.leaf 0x1d327478cca)))) (.fork (.fork (.fork (.leaf 0x22868a122828a0227e) (.leaf 0x9426503))
      (.fork (.leaf 0x7464bd3) (.leaf 0xa4a667d7a19e7c7991e5473f4e3434a4a8728b8a24234084b))) (.fork
      (.fork (.leaf 0x73f48d1) (.leaf 0xa440fbc3a18e8434a0d263464d1204e411b)) (.fork
      (.leaf 0x16753f34f45) (.leaf 0x93521a485504e012f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a4ca91) (.leaf 0x64ed693)) (.fork (.leaf 0x5f4ca89) (.leaf 0x548c13b))) (.fork
      (.fork (.leaf 0x17d905140af) (.leaf 0x93da3a2893a0fa3ed8d15)) (.fork (.leaf 0x1a713494cbb)
      (.leaf 0x291c99d16865a10db83184b462d10a8a270c948)))) (.fork (.fork (.fork (.leaf 0x696da57)
      (.leaf 0x894e0f9)) (.fork (.leaf 0x5f3cb4f) (.leaf 0x9f459045ec0fc33a18bc72a7412f))) (.fork
      (.fork (.leaf 0x168b25148a1) (.leaf 0x176b)) (.fork (.leaf 0x99b4e85)
      (.leaf 0x3d7cf403274c5b2d1485b))))) (.fork (.fork (.fork (.fork (.leaf 0x3944e4f)
      (.leaf 0x27c16495913)) (.fork (.leaf 0xa43ca89) (.leaf 0x8ef23b28ea0e4f))) (.fork (.fork
      (.leaf 0x294c8ff) (.leaf 0x6a31a8269e0f5d32e0b64)) (.fork (.leaf 0x48fce45)
      (.leaf 0x5f116703f30f5f3448c9931849c3)))) (.fork (.fork (.fork (.leaf 0xa48691d)
      (.leaf 0xa46e911)) (.fork (.leaf 0xa44cbd1) (.leaf 0xd24318085a))) (.fork (.fork
      (.leaf 0x99bc937) (.leaf 0x192c5f60e8c32dcc602a3c9af21bc85b)) (.fork (.leaf 0x1a713f34f63)
      (.leaf 0xa8a24d4139))))))

/-- A part of `db6_1`. -/
def db6_1_118 : Bank ℕ :=
  .fork db6_1_116 db6_1_117

/-- A part of `db6_1`. -/
def db6_1_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21b8868) (.leaf 0x11b))
      (.leaf 0x93d4fbd)) (.fork (.leaf 0x326c9af) (.leaf 0x8d023388cc))) (.fork (.fork
      (.leaf 0x3954109) (.leaf 0x68498be5da96163878a23)) (.fork (.leaf 0x4f44c83) (.leaf 0x143))))
      (.fork (.fork (.fork (.leaf 0x3f44fcb) (.leaf 0x27d76a3da63)) (.fork (.leaf 0x3f3cbd5)
      (.leaf 0xa4727c899d0e903a38e8a3a0cdb82e78a8e24c88f721a4145))) (.fork (.fork (.leaf 0x243485b)
      (.leaf 0xb0c2690850)) (.fork (.leaf 0x638ce45)
      (.leaf 0x6958fc53d78f4136e4d143448c992f00b64))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2efcbbd) (.leaf 0x27d75a4d667)) (.fork (.leaf 0x1bd52a44a19) (.leaf 0x794411b)))
      (.fork (.fork (.leaf 0x3a40df) (.leaf 0x79b1e627960e2928c08dc)) (.fork (.leaf 0x2275)
      (.leaf 0x1e5a7418bc9)))) (.fork (.fork (.fork (.leaf 0x210083fa0fc83ea0f8)
      (.leaf 0x26778f3e3a7)) (.fork (.leaf 0x6a24b61) (.leaf 0xa47de7c79e9e6b))) (.fork (.fork
      (.leaf 0x1a8b252c8bf) (.leaf 0xa59)) (.fork (.leaf 0x151d3f34f37)
      (.leaf 0x5a28f603d78f403168a9e2a28944228485b04c411b)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2934a49) (.leaf 0x8b0)) (.leaf 0x5f2d677)) (.fork (.leaf 0x5a1ca93)
      (.leaf 0x94ba52c94aa528))) (.fork (.fork (.leaf 0x167904e40a3)
      (.leaf 0x243890423e88f021b885b)) (.fork (.leaf 0x64cccab)
      (.leaf 0x69859225f50e983a10d1a3280c962c1ca9c26f485b)))) (.fork (.fork (.fork
      (.leaf 0x6475919) (.leaf 0x267d7a25e51)) (.fork (.leaf 0x2d5cb4d) (.leaf 0xd27))) (.fork
      (.fork (.leaf 0x162b238c89d) (.leaf 0xca)) (.fork (.leaf 0x22873a6ce47)
      (.leaf 0x1a615984d1126bc8a0))))) (.fork (.fork (.fork (.fork (.leaf 0x3860e163850e12)
      (.leaf 0x6a1d937)) (.fork (.leaf 0x99cca8f) (.leaf 0x1a226810b65))) (.fork (.fork
      (.leaf 0x291304ec131) (.leaf 0x5a3168259e0f413258b42)) (.fork (.leaf 0x3d74db9)
      (.leaf 0x1a8f69dda613ee8f4136e4bd42f40b45)))) (.fork (.fork (.fork (.leaf 0x9f5e7cf)
      (.leaf 0xa48e7d7)) (.fork (.leaf 0x99bcbc1)
      (.leaf 0xa4929209f38fcd3f0ce903a28e8336fcd22346cbd22f0494824d814d))) (.fork (.fork
      (.leaf 0x8ed4903) (.leaf 0x59bcbd22f40b43)) (.fork (.leaf 0x6814f5f)
      (.leaf 0x29223f3cd122f508552144138))))))

/-- A part of `db6_1`. -/
def db6_1_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930) (.leaf 0x3ee0bbf))
      (.leaf 0xa454fcf)) (.fork (.leaf 0x285c9bd) (.leaf 0x5db976c5da1766))) (.fork (.fork
      (.leaf 0x26408f) (.leaf 0x6a219345f8168c3a50a9b)) (.fork (.leaf 0x5a14c99)
      (.leaf 0xa470fc43a28db92a7084b04bc11d)))) (.fork (.fork (.fork (.leaf 0x5a15683)
      (.leaf 0x7a15d31)) (.fork (.leaf 0x588cb47) (.leaf 0x23cc8f0a3a88e9a3a0393894724088fe)))
      (.fork (.fork (.leaf 0x23ac869) (.leaf 0x3a68a9e252814d)) (.fork (.leaf 0x1d1d3a04e1d)
      (.leaf 0x3a50e843a0893e21a4138))))) (.fork (.fork (.fork (.fork (.leaf 0x32c0cae32b0caa)
      (.leaf 0x5ee57af)) (.fork (.leaf 0x21332a6ca45) (.leaf 0x9454139))) (.fork (.fork
      (.leaf 0x23b504bc109) (.leaf 0xa4627c499c0e8f)) (.fork (.leaf 0x99c4d0f)
      (.leaf 0x7ee1e5073f1bbc3f40fce3f04fbc3ee8b07)))) (.fork (.fork (.fork (.leaf 0x945e515)
      (.leaf 0x9f5667b)) (.fork (.leaf 0x7f04bd3) (.leaf 0xfbb2ef0bba))) (.fork (.fork
      (.leaf 0x7ee48e7) (.leaf 0x29219f226743a40db82a70a8826f4145)) (.fork (.leaf 0x17af3edcf49)
      (.leaf
      (words [0x9c24f489d21b8139, 0x8d153260b442a78a, 0xedcf3f3a50e8a3a1, 0x86a219345ebd67a3,
      0x266]))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cecb39) (.leaf 0x1bd55a0d609))
      (.fork (.leaf 0x64cca9b) (.leaf 0x5f3c13b))) (.fork (.fork (.leaf 0x193305340b9)
      (.leaf 0x3488d183438c5b26a0854)) (.fork (.leaf 0x6f7ccc1) (.leaf 0x6984d1132648a0)))) (.fork
      (.fork (.fork (.leaf 0x6a0da7f) (.leaf 0x8436107)) (.fork (.leaf 0x191b2f4cb5b)
      (.leaf 0xa47e91774d1d2a7479d1c745c14f))) (.fork (.fork (.leaf 0x22e48af) (.leaf 0xe2d))
      (.fork (.leaf 0x9f0ce85) (.leaf 0x267e9999a7259d8fcc3a68db93490d1c2f44a84252884b))))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a6ce97) (.leaf 0x64d591f)) (.fork (.leaf 0x320cb2f)
      (.leaf 0x3d78cb62d888ba))) (.fork (.fork (.leaf 0x236c851) (.leaf 0x84ca1288478b98)) (.fork
      (.leaf 0x4f64e8b) (.leaf 0x3f30f5f3448c992a749bd)))) (.fork (.fork (.fork (.leaf 0x2504145)
      (.leaf 0x14b44d8120c42e08c7)) (.fork (.leaf 0x38fcc61) (.leaf 0x24ff))) (.fork (.fork
      (.leaf 0x9f4c947) (.leaf 0x9f126703a3cc5b2f00127)) (.fork (.leaf 0x73f4fb7)
      (.leaf 0x3f34f4122fc11b))))))

/-- A part of `db6_1`. -/
def db6_1_121 : Bank ℕ :=
  .fork db6_1_119 db6_1_120

/-- A part of `db6_1`. -/
def db6_1_122 : Bank ℕ :=
  .fork db6_1_118 db6_1_121

/-- A part of `db6_1`. -/
def db6_1_123 : Bank ℕ :=
  .fork db6_1_115 db6_1_122

/-- A part of `db6_1`. -/
def db6_1_124 : Bank ℕ :=
  .fork db6_1_108 db6_1_123

/-- A part of `db6_1`. -/
def db6_1_125 : Bank ℕ :=
  .fork db6_1_93 db6_1_124

/-- A part of `db6_1`. -/
def db6_1_126 : Bank ℕ :=
  .fork db6_1_62 db6_1_125

/-- The clauses of the refutation of the board 6_1. -/
def db6_1 : Bank ℕ :=
  db6_1_126

end RACatalog.S4N0.RA2963
