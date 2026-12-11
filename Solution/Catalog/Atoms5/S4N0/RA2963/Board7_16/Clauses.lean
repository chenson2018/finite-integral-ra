/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 7_16 of $2963_{3013}$

The board of the chart 16 of the far graphs on 7 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db7_16.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 7_16. -/
def board7_16 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc6318c6318c6318d, 0x828318c6318c6318, 0x7bd6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7bd6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7bd6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7bd6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7bd6,
        0xd0f7bdef7bdef7bd, 0x10892252106d6b5a, 0x7bdef7bdef7bde42, 0xb5ad01109ef78442,
        0x8f7bc89225208ad6, 0x8417bdef7bdef210, 0xad6b5ad02105ef78, 0x7bdef7bd24484194,
        0x213def7bdef21084, 0x294ad6b5ad0f7bc2, 0xdef7bdef7bd24482, 0xbc420bdef210847b,
        0x652422d6b5ad0f7, 0xf7bdef0884110829, 0xf7bdef790847bde, 0xd20c90894ad6b5ad,
        0x8841088417bdef7b, 0x5ad0f7bc8423def0, 0x2104190a52422d6b, 0xef7bdef7bdef1082,
        0xdef7bc64211ef7bd, 0xfff20822f13def23, 0xffffffffffffffff, 0xf23def7bc6ffffff,
        0xffffff10444f13de, 0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffff08884f0,
        0xffffffffffffffff, 0x2f13de47bdef7bc6, 0xffffffff9041fffe, 0xbc6fffffffffffff,
        0xffe4f13de47bdef7, 0xfffffffffff8822f, 0xef7bc6ffffffffff, 0x44fffe4f0bde47bd,
        0xffffffffffffff84, 0x7bdef7bc6fffffff, 0xffffffffe17bc8f, 0xffffffffffff9082,
        0xc8f7bdef7bc6ffff, 0x4117fffffffe27b, 0xfffffffffffffff9, 0x27bc8f7bdef7bc6f,
        0xff882227fffffffe, 0xc6ffffffffffffff, 0xffe17bc8f7bdef7b, 0xfffff844427fffff,
        0xf7bc6fffffffffff, 0xfffffe1791ef7bde, 0xfff90820ffffffff, 0xbdef7bc6ffffffff,
        0xffffffffe2791ef7, 0xffffff904117ffff, 0xef7bdef7bc6fffff, 0xfffffffffffe2791,
        0xfffffffff882227f, 0x791ef7bdef7bc6ff, 0x27ffffffffffffe1, 0x6fffffffffff8444,
        0xfef23de113def7bc, 0xffffffffffffffff, 0x7bc6fffffffc820f, 0xffffef23de213def,
        0x117fffffffffffff, 0xdef7bc6fffffffc4, 0xfffffffef23de20b, 0xfc2227ffffffffff,
        0xf7bdef7bc6ffffff, 0xffffffffffe47844, 0xe4107fffffffffff, 0x884f7bdef7bc6fff,
        0xfffffffffffffe47, 0xfffe208bffffffff, 0xe47882f7bdef7bc6, 0xffffffffffffffff,
        0xbc6fffe1113fffff, 0xffe8f7bde113def7, 0xffffffffffffffff, 0xef7bc62083ffffff,
        0xfffffe8f7bde213d, 0xffffffffffffffff, 0xbdef7bc61045fff, 0xffffffffe8f7bde2,
        0xffffffffffffffff, 0x889]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xf400000000000, 0x0, 0x0, 0x71400000000, 0x0, 0x0, 0x780800000, 0x0, 0x0,
        0x7800800, 0x0, 0xc00000000000000, 0x38000, 0x0, 0x3000000000000, 0x1c0, 0x0,
        0xe000000c00000000])⟩

/-- A part of `db7_16`. -/
def db7_16_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084)
      (.leaf 0x139f4e6d0c83d98d2d3258c8e2f28a630534085)) (.leaf 0x2ce34e65381)) (.fork (.fork
      (.leaf 0x15c52fb4bd9) (.leaf 0x18fa5e7179231a0bf02f948c3)) (.leaf 0x2e51b3a674b9c9108d)))
      (.fork (.fork (.fork (.leaf 0x1a7504940b7) (.leaf 0x16674058e812380084))
      (.leaf 0x2b8b9d56725)) (.fork (.leaf 0x2e613dc4f53) (.leaf 0x167d59bcca63288c972f70bda))))
      (.fork (.fork (.fork (.fork (.leaf 0x5925647) (.leaf 0x574c084)) (.leaf 0x2e5f59e5661))
      (.fork (.fork (.leaf 0x17cf37dcd4d) (.leaf 0x1389))
      (.leaf 0xa86aa18a2c275548290d243210c6423cf6a37e8df63738d233238c5d))) (.fork (.fork (.fork
      (.leaf 0xbdf29cca31) (.leaf 0x29ff6fa0f403b48d6f3488a2a24cc8c2))
      (.leaf 0x59814f84e412283d609b3)) (.fork (.leaf 0x4dfd21b) (.leaf
      (words [0x2f044c0b702bc099, 0xa76293c9ac24641, 0xd30e862f70b202c3, 0x848a121447e90923,
      0x9f6a29273c643565, 0x2])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bd0ef23bc0eee)
      (.leaf 0xa80d4e7436c9ad)) (.leaf 0x5445507)) (.fork (.fork (.leaf 0xb95cc97) (.leaf
      (words [0xa2299ca48050c085, 0xd0953fc8e813828c, 0x4d97da5f417aa47c, 0xcb3ee8b6a24a72f6,
      0xb3facf]))) (.leaf 0x17d8434503140a901e3804d5a3560c9a3258bf2))) (.fork (.fork (.fork
      (.leaf 0x4dfc9ab) (.leaf 0x11fa47d90923d88dcd3290c683150111)) (.leaf 0x2b95a8b69fd)) (.fork
      (.leaf 0x17e7436d021) (.leaf 0x59613884df92143a00bde2f6cb202920a3126b09a404bc099)))) (.fork
      (.fork (.fork (.fork (.leaf 0xae2eb85) (.leaf 0x11a335bcd22)) (.leaf 0x2e596515931)) (.fork
      (.leaf 0x4ebcf77) (.leaf 0x2cf748a12243248bdc2c30a77269012f))) (.fork (.fork (.fork
      (.leaf 0x9cbcb13) (.leaf 0x47d8ba6230c085)) (.leaf 0x4e293804dd900334b0bc4)) (.fork
      (.leaf 0x541d39f) (.leaf 0x9d69a7769857e247dcc572fbcbbb04440b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f9cbe3) (.leaf 0x3bd0ed63a18ba7)) (.leaf 0x273f53c54c1))
      (.fork (.fork (.leaf 0x6a44bfd) (.leaf 0x27363fc8f633d54f443a009a3))
      (.leaf 0x2e67b976e51b3f2b94ae290de3dc4f563d30c8e2eecb142c289b426888e0))) (.fork (.fork (.fork
      (.leaf 0x2b8f0584131) (.leaf 0x2cfab3daa02a7fa75b9cdc9a9)) (.leaf 0xa28688f)) (.fork
      (.leaf 0x539500b) (.leaf
      (words [0xf503040b7028c085, 0x414304bc12504440, 0x6e91f73a1ca49053, 0x4596964658f16285,
      0xcf69d61ab059e166, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x6aadaa9)
      (.leaf 0x3594d22)) (.leaf 0x5f057bf)) (.fork (.leaf 0xa234dc5)
      (.leaf 0xae5ab8c9d2e729484908f26b09aa))) (.fork (.fork (.fork (.leaf 0x14ef2c4ca6d)
      (.leaf 0x47d908e3a04d0e315cb1b)) (.leaf 0x25e491f231486b0e03)) (.fork (.leaf 0x9d0d1f1)
      (.leaf 0x25e5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4895223)
      (.leaf 0x2a26a86675c9d2da9e69d9a6669915124ea91fb3d80f5e26b4111)) (.leaf 0x28b3599d639))
      (.fork (.fork (.leaf 0x139537d4d2d) (.leaf 0xadf90c93830df634389b8))
      (.leaf 0x165653b93863d389ab))) (.fork (.fork (.fork (.leaf 0x1a8726ac927)
      (.leaf 0xb93ecf7a7ed2252c709b6)) (.leaf 0xae3eb8d)) (.fork (.leaf 0x9ce508b)
      (.leaf 0xa7d12053d0cc6a2eb412f)))) (.fork (.fork (.fork (.fork (.leaf 0x1327037c085)
      (.leaf 0x4ebcf62)) (.leaf 0x2e4d6a75a93)) (.fork (.leaf 0x9ce4f53)
      (.leaf 0x2cf76a09a7e69f1652592d0113508bda268892d))) (.fork (.fork (.fork (.leaf 0x40a4bf1)
      (.leaf 0x9cd921c48511f6423108b3ff4f4c3a04b2029209b40444085)) (.leaf 0x43710d24320ff3)) (.fork
      (.leaf 0x27294de535b) (.leaf 0x103440c101c29208e0))))))

/-- A part of `db7_16`. -/
def db7_16_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b3) (.leaf 0x18ed))
      (.leaf 0x17dd542d457)) (.fork (.fork (.leaf 0x179d3174be5) (.leaf 0x3d0c12f))
      (.leaf 0xb3eacf0b39a7369cd272e486cb11))) (.fork (.fork (.fork (.leaf 0x22fb04ec0f5)
      (.leaf 0x13884850ff32c4cb0c2920085)) (.leaf 0x2e539d2e73d)) (.fork (.leaf 0x1367425d003)
      (.leaf
      (words [0x2f04940b7028c099, 0x8a4f232414d050c1, 0xd611f73a04d152fe, 0x5e416284df936c4,
      0x9cb9a6]))))) (.fork (.fork (.fork (.fork (.leaf 0x18fe63f18fa63e18f6) (.leaf 0x536d1f6))
      (.leaf 0x288d5ed579d)) (.fork (.fork (.leaf 0x1aa93804d61) (.leaf 0x2a084278b10))
      (.leaf 0x167a59b951254193943ff4f663d8cdf837d8d3234b8c96))) (.fork (.fork (.fork
      (.leaf 0x4874b15) (.leaf
      (words [0x3426d49a32384084, 0x8d23315ca5f2920a, 0xfc8f563d4cd50350, 0xc591136448510143,
      0xe5ab952e50b931a9, 0x2]))) (.leaf 0x69f19145eb0b0b)) (.fork (.leaf 0x6465211)
      (.leaf 0x9cfa7389c9579d5e450213a18dbe36f0d4429d89b62464099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x40cd02f) (.leaf 0x145d4be0d5834dcd33)) (.leaf 0x1a97597d5d5)) (.fork (.fork
      (.leaf 0x352cd23) (.leaf 0x27243fc8d232920085)) (.leaf 0x8092022808201e))) (.fork (.fork
      (.fork (.leaf 0x59649b9) (.leaf 0x1a6d58d546a5199302297c915)) (.leaf 0xb38eb7f)) (.fork
      (.leaf 0x6a45031) (.leaf 0x2a06a7fa7369cb921b425cff9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2c84145) (.leaf 0x2c3412e)) (.leaf 0x2a0d6a55a77)) (.fork (.leaf 0x6474f45)
      (.leaf 0x16524e0921a3d289ab))) (.fork (.fork (.fork (.leaf 0xb3dcb15)
      (.leaf 0x9d2566e58ac085)) (.leaf 0x9ce272e9c9108d)) (.fork (.leaf 0x17e54eb52f1)
      (.leaf 0x12ee40a50032f98bcb2974a2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3514d43) (.leaf 0x24669192460)) (.leaf 0x539d4e1)) (.fork (.fork (.leaf 0xa244c5d)
      (.leaf 0x9ce12293fc8f63)) (.leaf 0x2e67b976e51b3fe7339cb92142eb49aa))) (.fork (.fork (.fork
      (.leaf 0x267c8cd) (.leaf 0x2cf5b39967159956524371017)) (.leaf 0x2e4fa2ce8a9)) (.fork
      (.leaf 0x593d017) (.leaf
      (words [0x4f28c49222324143, 0xdbc2ff0bf62f6ca, 0x22101d4008ffc3d6, 0x4df9374428108c4,
      0x7385f117c25e9179, 0x9cea]))))) (.fork (.fork (.fork (.fork (.leaf 0xa24e891)
      (.leaf 0x24640a2)) (.leaf 0x28a564c5909)) (.fork (.leaf 0xb94cdfb) (.leaf
      (words [0x729c09a50534099, 0x8bdd2f68bce2c20b, 0xd8cf5636e8d42323, 0x147c10c54024ff83,
      0x4d64db936448a521, 0xa15d257215be53a1, 0x59c965e595162e58, 0x4ab3deb929ca567c, 0xb93ae]))))
      (.fork (.fork (.fork (.leaf 0x5f04b21) (.leaf 0x47d8e80315c084))
      (.leaf 0xa81a89e9cd8f492c589ae)) (.fork (.leaf 0x4895211) (.leaf
      (words [0x4f26e09a404bc099, 0x12143a04b202c30a, 0x9615bd4e21376486, 0x49ce272e6a5192c5,
      0x29f])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x518d461)
      (.leaf 0x14d74db536947d908f4048f773838dba34c8bca2c309b6)) (.leaf 0x2b8b59d564b)) (.fork
      (.fork (.leaf 0x1643374cd43) (.leaf 0x36f8db834388cd))
      (.leaf 0xb99d5124e20f723d8cc8c2f449b7230c145))) (.fork (.fork (.fork (.leaf 0x28bf)
      (.leaf 0x6a11a7e48a4b0d)) (.leaf 0x2f60bce2f10bba2e988c9)) (.fork (.leaf 0x2a2f437d09f)
      (.leaf 0x9cb93624d6121447dce873748bad2c30a4f26dc12f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x165304ec09b) (.leaf 0x1a9f05300b6)) (.leaf 0xa29e739)) (.fork (.leaf 0x2b7b3d8cf41)
      (.leaf 0x10173d7cbdb29dc0b7))) (.fork (.fork (.fork (.leaf 0x137131a4bc9)
      (.leaf 0x1a824ded3044c092f14848f422c24a5f)) (.leaf 0xb992e5ab9412252c789b6)) (.fork
      (.leaf 0x29fb4ded371) (.leaf 0x2b8f3ddcf5d3a1cc92))))))

/-- A part of `db7_16`. -/
def db7_16_2 : Bank ℕ :=
  .fork db7_16_0 db7_16_1

/-- A part of `db7_16`. -/
def db7_16_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912) (.leaf 0xd150264085))
      (.leaf 0x58a54c1)) (.fork (.fork (.leaf 0x593cbdf) (.leaf 0x16443fc8f6226dc084))
      (.leaf 0x2b96ae56b8cae22b86ae0a9fca7ea9f4a23e72a9c9121247dc14d))) (.fork (.fork (.fork
      (.leaf 0x1d5104c40cd) (.leaf 0x289e4e0137e4dc521c47d908e3d30b202c30a4826d01430444085))
      (.leaf 0x2ce99d26735)) (.fork (.leaf 0x4374ff9) (.leaf 0x3510d4234b48cd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e7579b) (.leaf 0x24d48c2)) (.leaf 0x6acd7e3)) (.fork (.fork
      (.leaf 0x68f4d63) (.leaf 0xb94ab88ae02a04a2da8a9a24d21b47ed1f6431cf4c3808dfa37e09a8)) (.leaf
      (words [0xca2c4ca3126d49ab, 0xd443508d3a34c8b, 0x590023d58f4e3d3, 0x4489921c47c108f4,
      0x4f853c14ee53994e, 0x9e729596164e5921, 0xa2])))) (.fork (.fork (.fork (.leaf 0x3d0cb0d)
      (.leaf 0x59114dc4e3c9b826a49a4)) (.leaf 0x4c092f84bb8a5f)) (.fork (.leaf 0x591520f)
      (.leaf 0x14964d612143a1811003d40cd02dc0a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3da4f67) (.leaf 0x9cfe7389cca72e9ca121447dcff936e8c52)) (.leaf 0x1931597d5c9))
      (.fork (.fork (.leaf 0xf73383cd15) (.leaf 0x2a0ea24e7384378ff23d04d222c34a48))
      (.leaf 0x150c5429506))) (.fork (.fork (.fork (.leaf 0x53bc9ad)
      (.leaf 0xae497ac3d10b0b269091d05300b7)) (.leaf 0x2cfba8bea07)) (.fork (.leaf 0x19494365025)
      (.leaf 0xae3963c47d91f447c8ff33ddca4f05141110264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb946e4d) (.leaf 0x57ac084)) (.leaf 0x69d5a6b)) (.fork (.leaf 0x5964f59)
      (.leaf 0xb3dca49))) (.fork (.fork (.fork (.leaf 0xa824b1b)
      (.leaf 0x2a0869b566653f93a94db522648491f63d889a00534084)) (.leaf 0x64b992464690253560bf0))
      (.fork (.leaf 0x4c152f1) (.leaf
      (words [0x1d23240a30264085, 0xbca2eb4a6229749, 0x58f713d8cdce34b, 0xf572d3af4dcd35d4,
      0x28c559ed63]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3244c8d)
      (.leaf 0x5d7c0a3)) (.leaf 0x28bb54354cf)) (.fork (.fork (.leaf 0x8634c2f)
      (.leaf 0xa839097404cff23d8ce8131a0c542f28143)) (.leaf 0x2e67b976e51b3fcf572c4c9aa))) (.fork
      (.fork (.fork (.leaf 0xbe524648c9) (.leaf 0x2e4b9d2273b)) (.leaf 0xa296897)) (.fork
      (.leaf 0x57fd013) (.leaf 0x58414d050c12f049411103d40c102dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x9cb6727) (.leaf 0x3d14ba6)) (.leaf 0x6a75935)) (.fork (.leaf 0x2a1937e4dd3)
      (.leaf 0xb976b8b64b57dc5f3165f595d50b4c090c5423ce8737d4d623568d5826d4914))) (.fork (.fork
      (.fork (.leaf 0x164f2c4ca77) (.leaf 0x11f736f4d0f315c143)) (.leaf 0x5e9979c5e48914)) (.fork
      (.leaf 0x29fd4855207) (.leaf 0x9d2d7d243790a2423903440c502a40a101e4059002353cd15))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x4df537b) (.leaf 0x2e649d511f732849ad))
      (.leaf 0x2a2f59fd63f)) (.fork (.fork (.leaf 0x539cd3b) (.leaf 0x10c92ee8084))
      (.leaf 0x47e90923708c5a))) (.fork (.fork (.fork (.leaf 0x9c9499f)
      (.leaf 0x16663d78f5c323cbc82f18a2b0534084)) (.leaf 0xb3decf3)) (.fork (.leaf 0xa2a5097)
      (.leaf
      (words [0x4f26d89ac246412f, 0xce813748c6a2eb4a, 0x6f521447ed1f7427, 0x9ce272e59196445,
      0xa8228a]))))) (.fork (.fork (.fork (.fork (.leaf 0x14c3044c091) (.leaf 0x2a0d0508124))
      (.leaf 0x29ff80ae015)) (.fork (.leaf 0xa2ecf6b) (.leaf 0x166658b96284d6935847d8f630264085)))
      (.fork (.fork (.fork (.leaf 0x488cbbb) (.leaf
      (words [0xf82c78b1d2924926, 0x90303d58f4c3580b, 0xe7122648711f640c, 0x464797c05ed97ac5,
      0xa8e6a19a8069f1a7, 0xae4e8a76ac1]))) (.leaf 0xa31a8bca2c91fd)) (.fork (.leaf 0x27594ea5359)
      (.leaf 0xa88e8bca2d8f6a))))))

/-- A part of `db7_16`. -/
def db7_16_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c54b11) (.leaf 0xbf02fb8bec))
      (.leaf 0x1a8953a5467)) (.fork (.fork (.leaf 0x64acbed) (.leaf 0x27253d1012f))
      (.leaf 0x9d28f63))) (.fork (.fork (.fork (.leaf 0x275b058c113) (.leaf 0x4c1ca99))
      (.leaf 0xa7d6893)) (.fork (.leaf 0x139f433cffd) (.leaf
      (words [0x626b08c3050c12f, 0xdcc36e8c522c24b, 0x23908c4008ff33d1, 0xc48151f742890a04,
      0x64659113784dd921, 0x2a9f659e16645939, 0xb93ae4cae42b7ca8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a666991a626981a5e) (.leaf 0x374ca34)) (.leaf 0x2a0f5f257a9)) (.fork
      (.leaf 0x96e4dd3) (.leaf 0xb976b96ae0ea029cb50db423cf623d34f44328899e))) (.fork (.fork (.fork
      (.leaf 0x13872c4ca63) (.leaf 0x121b43650d23d2cf443a00d0e3288c572c189a9))
      (.leaf 0x524148651f14724020bd1)) (.fork (.leaf 0x47ed1f1)
      (.leaf 0x1a6c641120b47ed0203a00a4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x43750d9)
      (.leaf 0x2b7c9d2e72653fd4e5530c9a1)) (.leaf 0x2741598562b)) (.fork (.fork (.leaf 0x4d24d33)
      (.leaf 0xb992cfc59e5374436cf633d10ca4268c12f)) (.leaf 0x59c409b))) (.fork (.fork (.fork
      (.leaf 0x17c126d4919) (.leaf 0x135b4230ff23a00b0c29749b604bc084)) (.leaf 0xb966b89)) (.fork
      (.leaf 0x859d08b) (.leaf 0x2a0a59114d54df9374482d0164040f57293c14303d4099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3c4c0ff) (.leaf 0x53d4142)) (.leaf 0x2b8d6aa5a85)) (.fork
      (.leaf 0x6f84ed7) (.leaf 0xb3dd1fb47d8a77))) (.fork (.fork (.fork (.leaf 0x2f64ba7)
      (.leaf 0xa85da9f69b1a62)) (.leaf 0xb972cf4ae310cf3810c9c)) (.fork (.leaf 0x1a854df5301)
      (.leaf 0xa8be8c49d71ab0698967e59e15d54ead36e4c04928)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x373cdcd) (.leaf 0x29fea7d17a4482d0a13fe4d623560d4e2c800b9))
      (.leaf 0x2ce3540d4ed)) (.fork (.fork (.leaf 0x2a2f329cc67) (.leaf 0x29fb4de13764dd1371))
      (.leaf 0x29fe9cb91fd3d34b1026a013b))) (.fork (.fork (.fork (.leaf 0x432c8e7)
      (.leaf 0xb952ce2ae1272d489921247d90dc4320f4426dc8e1)) (.leaf 0xa8269f5)) (.fork
      (.leaf 0x1791422501b)
      (.leaf 0x6ac190e59e15ba53593a84db12fe482d0204008d152eb4a3b2470143028c085)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa81e9ff) (.leaf 0x1a9526e4918)) (.leaf 0x2a2f653d90f)) (.fork
      (.leaf 0x10cf3d9ce81) (.leaf 0x2cf79ca50883d008e1))) (.fork (.fork (.fork (.leaf 0x1a73)
      (.leaf 0x53914e25370c572f68bbb2c1c085)) (.leaf 0xa8ba8c69d78f77)) (.fork (.leaf 0xb92d223)
      (.leaf 0x69d9a6c643990458a95bd47dca72))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x150254014fe53f14fa) (.leaf 0x11f6423cf77)) (.leaf 0x2cf559cd655)) (.fork (.fork
      (.leaf 0x5ddcd4f) (.leaf 0xae2e7539ca27269c911f6))
      (.leaf 0x2e67b9767549d0109f423cf6336fcc5226dc145))) (.fork (.fork (.fork (.leaf 0x26cc9a9)
      (.leaf 0x17c85f013904e212e8488cf55)) (.leaf 0x579147c4c511ac3b7093d)) (.fork
      (.leaf 0xb3f50dd) (.leaf
      (words [0xb7248814302dc099, 0x8be82f28a66293c9, 0x590103588c68317, 0x6591135847ed0344,
      0x1a6]))))) (.fork (.fork (.fork (.fork (.leaf 0x17d905640a5) (.leaf 0x59e0f703d8c084))
      (.leaf 0x9cbe725)) (.fork (.leaf 0x2ce73d7cf4b) (.leaf 0x53f9397405cf5e29dc8e7))) (.fork
      (.fork (.fork (.leaf 0x13af3294bc9) (.leaf 0xb3b5aac40d4bbb)) (.leaf 0x10ce3d98dfe3258159))
      (.fork (.leaf 0x4dfd37d) (.leaf 0xb962e54434cf673d60f563d10f42))))))

/-- A part of `db7_16`. -/
def db7_16_5 : Bank ℕ :=
  .fork db7_16_3 db7_16_4

/-- A part of `db7_16`. -/
def db7_16_6 : Bank ℕ :=
  .fork db7_16_2 db7_16_5

/-- A part of `db7_16`. -/
def db7_16_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x58b96284d6c1110294085))
      (.leaf 0x2e514e65391)) (.fork (.fork (.leaf 0x1633316cbd9)
      (.leaf 0x1a6d59612153fc8f563d088c2)) (.leaf 0x1201))) (.fork (.fork (.fork
      (.leaf 0x1ab3058c0b9) (.leaf 0xf623d74ca33248c90)) (.leaf 0x2b8f9d7672d)) (.fork
      (.leaf 0x40acff9) (.leaf
      (words [0x443238bdc2f68099, 0x8f583d10df636f0d, 0x3790dd3fe0f713d9, 0x659ed66f59796584,
      0x2cf]))))) (.fork (.fork (.fork (.fork (.leaf 0x59ad667) (.leaf 0x315c110))
      (.leaf 0x64fd7d7)) (.fork (.fork (.leaf 0x18fb36ecd57) (.leaf 0x2cf3a88a898a25a735))
      (.leaf 0xb3eacf6a89aa02a7fa75b9cdc9a9))) (.fork (.fork (.fork (.leaf 0xd4129c4a35)
      (.leaf 0x29ff343cbbb28a88cd)) (.leaf 0x9262470912)) (.fork (.leaf 0x5385211)
      (.leaf 0x29fe9cb921447ece812c309ac238412f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d34f49) (.leaf 0xae0ab7a9d2e724593d4e55358b202c68b0c293c9a1))
      (.leaf 0x17d959c55bd)) (.fork (.fork (.leaf 0xedb35ccd0f)
      (.leaf 0xa28673747d8ff23d5cc9a2c50b0d)) (.leaf 0x12f04bb92e8))) (.fork (.fork (.fork
      (.leaf 0x51d4935) (.leaf 0x47d90dd3fccf62)) (.leaf 0x2cf5a87e9ff)) (.fork (.leaf 0x646d029)
      (.leaf 0x11f7051412f049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb3a6ce7) (.leaf 0xd6f2a6ca34)) (.leaf 0x272d6a0da65)) (.fork (.leaf 0x540cf63)
      (.leaf 0xb3deb7f48a10c53248b1e26d89a2))) (.fork (.fork (.fork (.leaf 0xa25cb15)
      (.leaf 0x6474b0c269012f)) (.leaf 0x597965459290133510bdc)) (.fork (.leaf 0x5935375)
      (.leaf 0xa86aa1864dd90f04940af)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3154c53) (.leaf 0x4ce4085)) (.leaf 0x275b544d4c3)) (.fork (.fork (.leaf 0x1bf9)
      (.leaf 0x3fc8f633d54f44)) (.leaf 0xb99ecff3ddcf583d58f4c))) (.fork (.fork (.fork
      (.leaf 0x2e5f0584145) (.leaf 0x2cfba8b2a07)) (.leaf 0x2b8ba2d688f)) (.fork
      (.leaf 0x1513436d009) (.leaf
      (words [0x1103d40cd02dc099, 0x891c058414304bc1, 0x7d8e812e9ca4f248, 0x58f137e4db13584,
      0x90e5f097ae5e9179, 0x29fea7d9]))))) (.fork (.fork (.fork (.fork (.leaf 0x201a80620168052012)
      (.leaf 0x4284e80)) (.leaf 0x2e675f8d7c9)) (.fork (.leaf 0xa7dcdcd)
      (.leaf 0x122848992194851212))) (.fork (.fork (.fork (.leaf 0x58e4a77)
      (.leaf 0xb3a2b8ca81e9fba28537d47ed1f743790ca3fc8e0e343cca62c50085)) (.leaf 0x42810964230e81))
      (.fork (.leaf 0x289b486d1fd) (.leaf 0xe1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4d6d359) (.leaf 0x29749ad)) (.leaf 0x2a0b596d63d)) (.fork (.fork
      (.leaf 0x1453352cd37) (.leaf 0x53f9396323cbdc2e9c084)) (.leaf 0x53e14ee5391007))) (.fork
      (.fork (.fork (.leaf 0x6f3c937) (.leaf 0x2cf79c912252688084)) (.leaf 0xb98ecf7)) (.fork
      (.leaf 0x275b436d08b) (.leaf
      (words [0x2f049c0b7028c099, 0xcbc129209ac23841, 0x8512063fe4f403a1, 0x659616284e212284,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x138b050c085) (.leaf 0x3544d0e))
      (.leaf 0x80adbf3)) (.fork (.leaf 0xa24cf45) (.leaf 0xb3dd01729dc8e0))) (.fork (.fork (.fork
      (.leaf 0x4374ca7) (.leaf 0x11f63ff4ff23a00dd3319cbbb0440084)) (.leaf 0x652994064d891e))
      (.fork (.leaf 0x273b4e2d359) (.leaf 0x163e57314d64c0520b02dc099))))))

/-- A part of `db7_16`. -/
def db7_16_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a67)
      (.leaf 0x2b8b9d52752423cf443d089a2)) (.leaf 0x192b53cd45d)) (.fork (.fork
      (.leaf 0x17d3324cbe5) (.leaf 0x1a8464717b43d10b09)) (.leaf 0x2e67b976b9548a0f43))) (.fork
      (.fork (.fork (.leaf 0x49c113) (.leaf 0x9ccc9a8)) (.leaf 0x2e5b9d4e741)) (.fork
      (.leaf 0x4dfcfff) (.leaf
      (words [0x4304bc111028c085, 0x4a4824708c905341, 0xbf920b3a00d4e345, 0x8599164e4ea136c4,
      0xb3daa17643967]))))) (.fork (.fork (.fork (.fork (.leaf 0x6495921) (.leaf 0x11f6427cff2))
      (.leaf 0x28b35f4d79d)) (.fork (.fork (.leaf 0x20113714d8d) (.leaf 0xa2a))
      (.leaf 0xb9767549cb521b47dd08f3da0f633d50c532f209b2))) (.fork (.fork (.fork (.leaf 0x4dbca5f)
      (.leaf 0x47dcf413438c57)) (.leaf 0x6a619305f212283d60b1d)) (.fork (.leaf 0x6a05211)
      (.leaf 0x272e48511fb3a04b14292414304bc110))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x427d09d) (.leaf 0xa8b28c447dcf76)) (.leaf 0x2729592562b)) (.fork (.fork
      (.leaf 0x380cd29) (.leaf 0xf672e9c084)) (.leaf 0x51bc0c1))) (.fork (.fork (.fork
      (.leaf 0x5e94913) (.leaf 0x165947dca2a2308142)) (.leaf 0xb3eeb8f)) (.fork (.leaf 0x700d0c7)
      (.leaf
      (words [0x3526dc9b2050c085, 0xcf443738bca293ca, 0x7dd0a0422902a3fc, 0xa6a497c248a11fa4,
      0xa82a73]))))) (.fork (.fork (.fork (.fork (.leaf 0x34f4091) (.leaf 0x164904b8085))
      (.leaf 0x6a45a7f)) (.fork (.leaf 0x69fcf3f) (.leaf 0x4860f482c409a8))) (.fork (.fork (.fork
      (.leaf 0x348cbbb) (.leaf 0x47d8f630440084)) (.leaf 0xa842a06a7f109f3748c6a)) (.fork
      (.leaf 0x19254e152f9) (.leaf 0x4d6d08e4070e8029748e0)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35bcd69) (.leaf
      (words [0xad2c808c304bc111, 0x908e40d10163d60b, 0x8491f643290c8427, 0x5f0122848992144,
      0xa08a81a9fea7d9a9, 0x2]))) (.leaf 0x2b8b541d4dd)) (.fork (.fork (.leaf 0xa7f4c6b)
      (.leaf 0x2a08a2827389cb92283a049a3)) (.leaf 0x437108c4228ff23ddce80))) (.fork (.fork (.fork
      (.leaf 0x40048e7) (.leaf 0xb996a0f)) (.leaf 0x2e65a3168a7)) (.fork (.leaf 0x16794365011)
      (.leaf 0xa28288c47dce81374cbbb)))) (.fork (.fork (.fork (.fork (.leaf 0xa2c68ad)
      (.leaf 0x4c0c918)) (.leaf 0x2a03647d911)) (.fork (.leaf 0x4084e87) (.leaf
      (words [0x729c09b62694099, 0xbf92f68b1e2c20b, 0x740dbc3508d322ff, 0x540450093d60e873,
      0x3a04c050dd431503, 0x495c856f94674ea9, 0x6a61a895f6164857, 0x5db93acf79cda729, 0x2e]))))
      (.fork (.fork (.fork (.leaf 0x649cb15) (.leaf
      (words [0xb6268891805800b7, 0xe8037d8c572e989, 0x3190c54238ff33d1, 0x86a59a906a09a7c4,
      0xb3aaa1]))) (.leaf 0xa86a8b29d28f5d)) (.fork (.leaf 0xae3d215)
      (.leaf 0x4850e8104440a30264085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x535d4d5)
      (.leaf 0x47d908f28a8143)) (.leaf 0x5965655)) (.fork (.fork (.leaf 0x5964d47)
      (.leaf 0x11f340a4db82474084)) (.leaf 0xb99ee5d9d5273d489508f3d8cc5326dc145))) (.fork (.fork
      (.fork (.leaf 0x26d49a1) (.leaf 0x12243d10a3526888c304bc084)) (.leaf 0x57014584bc0915))
      (.fork (.leaf 0xae550dd) (.leaf
      (words [0xc62998a4f28ec099, 0xd3231a8bf92f78b, 0xa04dd23740d50351, 0xc4229031404d0003,
      0x6584bf9214481508, 0x2a086439]))))) (.fork (.fork (.fork (.fork (.leaf 0x177103d40a3)
      (.leaf 0x16653d78084)) (.leaf 0xa80e733)) (.fork (.leaf 0x2b8f3dc4f41)
      (.leaf 0x3510d4234dc8cd))) (.fork (.fork (.fork (.leaf 0x4e24bc9)
      (.leaf 0x121547dd0ca4048e802f48b1d2c50b12299c084)) (.leaf 0x100c34f0bd429b008f)) (.fork
      (.leaf 0x2a0f4e3d373) (.leaf 0x1aa8599ce0d3238bce0264085))))))

/-- A part of `db7_16`. -/
def db7_16_9 : Bank ℕ :=
  .fork db7_16_7 db7_16_8

/-- A part of `db7_16`. -/
def db7_16_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e)
      (.leaf 0x166743290c44040ff9)) (.leaf 0x179d5345459)) (.fork (.fork (.leaf 0x167d3294bdd)
      (.leaf 0x3d8cdf828d4084)) (.leaf 0x28ba9d5520b))) (.fork (.fork (.fork (.leaf 0x201f04bc0df)
      (.leaf 0x43750933d88e803740dbc31a0c54)) (.leaf 0x2cff9d6e72f)) (.fork (.leaf 0x4c54fff)
      (.leaf 0x163c58a120a3748bbb28c48c904bc1250444085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f257c3) (.leaf 0x31aca2a)) (.leaf 0x27415f25793)) (.fork (.fork (.leaf 0x69f4d61)
      (.leaf 0xa82289547d90a33a00b15)) (.leaf
      (words [0x2d2f18b1626d89a1, 0x4dd23730d4e350cd, 0x27d08f4080ff93d2, 0xe59314d64e412f14,
      0xb9768b0598165])))) (.fork (.fork (.fork (.leaf 0x101529d4a4f) (.leaf 0x2e514891222))
      (.leaf 0x69818f85e411f0)) (.fork (.leaf 0x5eb5215)
      (.leaf 0x1a7a69d164258f14d64bf91fc425508e423101d40490023ff0a5d239c0a3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x402d007) (.leaf 0x27253158c52)) (.leaf 0x1a83592d5d3)) (.fork
      (.fork (.leaf 0x4234dbf) (.leaf 0xa8197b647d8f563d24b0d2330085)) (.leaf 0x5f997e45f897e0)))
      (.fork (.fork (.fork (.leaf 0x57ec953) (.leaf 0x13ab4dbc084)) (.leaf 0x2e55a87ea11)) (.fork
      (.leaf 0x1a67422d035) (.leaf 0x12f049411103d40c102dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb996e63) (.leaf 0xb3deb80adfd22543149a22380084)) (.leaf 0x28c76acda71))
      (.fork (.leaf 0x5f04f53) (.leaf 0x6a1c0b7))) (.fork (.fork (.fork (.leaf 0xae14b0b)
      (.leaf 0x2e5db3face9a2ee8b3a29921c4258e02348cc5e)) (.leaf 0x6a61a8e6a110353590bfc)) (.fork
      (.leaf 0x17bd4e152f1) (.leaf 0x4e5cf63323cbdc2f28bc829dca5d)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3450d0e) (.leaf 0x4c24085)) (.leaf 0x2a0953dd4d7)) (.fork (.fork
      (.leaf 0x9cecc51) (.leaf 0x14dc48a11f73fc8f443d08a35268c085))
      (.leaf 0x19413804d5a3560c992fc8bf0))) (.fork (.fork (.fork (.leaf 0x34c48d3)
      (.leaf 0x27559d20ca2315cbbb)) (.leaf 0x2cf5a2f689b)) (.fork (.leaf 0x16414285015)
      (.leaf 0x48211f73d8ce81232414d050c12f049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x9cfe73d) (.leaf 0x326cbba)) (.leaf 0x273964bd8f9)) (.fork (.leaf 0xae44e09)
      (.leaf 0xb97508f))) (.fork (.fork (.fork (.leaf 0x59fca77) (.leaf 0x47e90923a04dc7315c9b5))
      (.leaf 0x8b8a2d88b38f07)) (.fork (.leaf 0x2a09488d207)
      (.leaf 0x59114d54df920b3d30e812c34a4f050c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e6d397) (.leaf 0x53c14e047d908f4018dba2f38a6928eca2a26d8099)) (.leaf 0x596564b))
      (.fork (.fork (.leaf 0x15d53584d47) (.leaf 0xbdd)) (.leaf 0x2e6748a49b826c814d))) (.fork
      (.fork (.fork (.leaf 0x2757) (.leaf 0xadf9a85645122947d900a3fccf623d58b1d2c34a342688084))
      (.leaf 0xb97ee51)) (.fork (.leaf 0xa81d0a1) (.leaf 0x64a191440a4d5424700af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15eb035c099) (.leaf 0x653cf62)) (.leaf 0xa23672d)) (.fork
      (.leaf 0xa824f59) (.leaf 0xb956cebae0674947d91f4423908c36f0c54))) (.fork (.fork (.fork
      (.leaf 0x4c34bc9) (.leaf 0x5ed921547d8ff23d58b1e)) (.leaf 0xae5ab8cae092152c309a4)) (.fork
      (.leaf 0x28a54e35365) (.leaf 0x2a186aa1667590d35804941110264085))))))

/-- A part of `db7_16`. -/
def db7_16_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc5) (.leaf 0x7544131))
      (.leaf 0x272553954c3)) (.fork (.fork (.leaf 0x1a6d3174bf9) (.leaf 0x122848911f73fc8a49))
      (.leaf 0x2e67b976cfcb3cab943d9cf633d58f4c3a0412f))) (.fork (.fork (.fork
      (.leaf 0x2a09050c127) (.leaf 0x2ce59d2272f)) (.leaf 0xa8268a7)) (.fork (.leaf 0x51e5007)
      (.leaf 0x28a0a2311f64238e8131a8bc1230c111)))) (.fork (.fork (.fork (.fork (.leaf 0x6a0da81)
      (.leaf 0x437c160)) (.leaf 0x5edd7b1)) (.fork (.leaf 0x9ce4db9)
      (.leaf 0xb976b96ae5275c9d6e72d423c9a2))) (.fork (.fork (.fork (.leaf 0x4eaca5f)
      (.leaf 0x43790d83ffcff33d88f4b3a00c572ee8b1e)) (.leaf 0x3130c4230e0c2e)) (.fork
      (.leaf 0x272f48651f3) (.leaf 0x3a40c102dc0a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x47fd1fd) (.leaf 0x272658b521448491f726d09ad)) (.leaf 0x58f5633)) (.fork (.fork
      (.leaf 0x13713744d33) (.leaf 0x4874f63)) (.leaf 0xa244131))) (.fork (.fork (.fork
      (.leaf 0x192926d491d) (.leaf 0x146a5174bfd2fb4bd2)) (.leaf 0xae16b81)) (.fork
      (.leaf 0x424d089) (.leaf 0xa82a9f49c91a86643521447f51f64280ff93d30e81292414304440a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x432c14f) (.leaf 0x13892c74085)) (.leaf 0x2ce36a75a8d))
      (.fork (.leaf 0x3c3cefb) (.leaf 0x2cf79d5566a58a93a029dca5d))) (.fork (.fork (.fork
      (.leaf 0xf63323cbad) (.leaf 0x11f63d8cdfb3488085)) (.leaf 0x160055814c)) (.fork
      (.leaf 0x1bdf4dbd30b) (.leaf 0xa88d943643990c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x380ce01) (.leaf 0x2733539d1f728ac9ad)) (.leaf 0x2e4b53f54f9)) (.fork (.fork
      (.leaf 0xb38cc91) (.leaf 0x17c45ee97b0407901c3530be4)) (.leaf 0x100d))) (.fork (.fork (.fork
      (.leaf 0x4c34935) (.leaf 0x122648511f6436d0c83d8c8e1)) (.leaf 0x2b87a87e9f7)) (.fork
      (.leaf 0x5edd01d) (.leaf 0x4e2137e48510023ff0bdb293ca31269012f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a24a88aa20a87aa1c) (.leaf 0x138d2c84085)) (.leaf 0x2b89651591d)) (.fork
      (.leaf 0x4dd4f3f) (.leaf 0x2cf79ca51f7))) (.fork (.fork (.fork (.leaf 0x6a64b1f)
      (.leaf 0x10c8427909540d10163a00ca431a4c663140a2a23808c2)) (.leaf 0x3d60f4e3d10e873450bac))
      (.fork (.leaf 0xb97d229) (.leaf 0x27424e6535d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x162e58b162a58a1626) (.leaf 0x10132920084)) (.leaf 0x2e5159a5661)) (.fork (.fork
      (.leaf 0x17ab3744d4f) (.leaf 0x428c084)) (.leaf 0x2e67b942e4ab38ab7c9d2e7419c990c4423c9b4)))
      (.fork (.fork (.fork (.leaf 0xb9549b3) (.leaf 0x29ff36f0d6f34389a5))
      (.leaf 0x59214e04de12103d009a1)) (.fork (.leaf 0xb9950dd) (.leaf
      (words [0x4f26d89ac2384085, 0x8f5436e8b0c29dca, 0x7dd0a2428108c400, 0x14dd122848511fb4,
      0xa8228a059114c]))))) (.fork (.fork (.fork (.fork (.leaf 0x192d05140af)
      (.leaf 0x2cf7405c084)) (.leaf 0x9d0672d)) (.fork (.leaf 0x2e4b3d74f55) (.leaf 0xb3b4f66)))
      (.fork (.fork (.fork (.leaf 0x14db31acbd1) (.leaf 0x530cc502f38ba6))
      (.leaf 0xae2ea25a7fe8904828ff9)) (.fork (.leaf 0x2b8b4e8d37b) (.leaf 0x43241430264085))))))

/-- A part of `db7_16`. -/
def db7_16_12 : Bank ℕ :=
  .fork db7_16_10 db7_16_11

/-- A part of `db7_16`. -/
def db7_16_13 : Bank ℕ :=
  .fork db7_16_9 db7_16_12

/-- A part of `db7_16`. -/
def db7_16_14 : Bank ℕ :=
  .fork db7_16_6 db7_16_13

/-- A part of `db7_16`. -/
def db7_16_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4)
      (.leaf 0x6a74d3234b0c923238bf829c4a35)) (.leaf 0x2cef4e7d381)) (.fork (.fork
      (.leaf 0x57c4bdd) (.leaf 0x48551f63fccb08)) (.leaf 0xb946ce99d0a73c9cca72d487121448491f7)))
      (.fork (.fork (.fork (.leaf 0x1a9105140b7) (.leaf 0x3fc8a4824608e0)) (.leaf 0x2b919d6e725))
      (.fork (.leaf 0x3d9cf5d) (.leaf 0x2cecae4167d59bd667405cf623d60dfa3504ca029dc9b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1660597965c5969658) (.leaf 0x9d4a74847d8f62))
      (.leaf 0x64557b1)) (.fork (.fork (.leaf 0x17e5383cd4f)
      (.leaf 0x2b94a28a72a47d909d3a00dd128d091d))
      (.leaf 0xb9768b4a25a7529cc5229434508f3d9cf4c3808dfe32589ac))) (.fork (.fork (.fork
      (.leaf 0x2c34a31) (.leaf 0xa7fe72c47e89a4)) (.leaf 0x59a95024e68f62)) (.fork
      (.leaf 0x51cd1a3) (.leaf 0x47c4dd23454b1f050c113))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d04f3f) (.leaf 0xa7d137e482c9ad)) (.leaf 0x17a758fd5bd)) (.fork (.fork
      (.leaf 0x3284c97) (.leaf 0x28a6a28288f47ecff23d54dc63488085)) (.leaf 0xdc63710dc2))) (.fork
      (.fork (.fork (.leaf 0x4e449b7) (.leaf 0x11fa47d90dd4248ff33d88a34)) (.leaf 0xa826a07))
      (.fork (.leaf 0x18ff423d027) (.leaf 0x14ca317cbd3)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae56b91) (.leaf 0x132535b8d2d)) (.leaf 0x218d6a0da3d)) (.fork (.leaf 0x5374f45)
      (.leaf 0xb3de8bc9ce1225482d1fa4274dbf2c78b0c2690111))) (.fork (.fork (.fork (.leaf 0x2745)
      (.leaf 0x11f6422cff20444084)) (.leaf 0x53d94ec538900934e8bd2)) (.fork (.leaf 0x58bd35f)
      (.leaf 0x5f3d1f704440a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fecbf7) (.leaf 0x4d0c085)) (.leaf 0x273f53e54c5)) (.fork (.fork
      (.leaf 0x1aa93264bf9) (.leaf 0x9cf11f74224d0e31489b826d89a22334085))
      (.leaf 0xb99ee5db93aa18a2f28a69cfa73d48951fc3da8f583d589b6))) (.fork (.fork (.fork
      (.leaf 0x2e4b053c143) (.leaf 0x2ce99d22735)) (.leaf 0x2b81a2c6893)) (.fork (.leaf 0x53e500b)
      (.leaf
      (words [0x2503340b7028c099, 0xc161053414304bc1, 0xd611f73a04ba7293, 0x84ea13944df936c4,
      0x75b9cb9a605e4162, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x1bf66fd1bf26fc1bee)
      (.leaf 0x545cf62)) (.leaf 0x2cfb5f8d7bb)) (.fork (.leaf 0x28b137e4dc7)
      (.leaf 0x2e5db3c908f3fccf77))) (.fork (.fork (.fork (.leaf 0x544ca69)
      (.leaf 0x47dd08f3a04d0f315cb1b)) (.leaf 0x31a8c603158bad28c08c8)) (.fork (.leaf 0x48151fb)
      (.leaf 0xcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12fa4be12f64bd12f2)
      (.leaf 0x27554e5d35b48151fd47dc087)) (.leaf 0x29f5591d63f)) (.fork (.fork
      (.leaf 0x13a93824d2d) (.leaf
      (words [0xd22c248e0233012e, 0xf443a00d602fe0b, 0x84903240c0f583d2, 0x84dd122848952184,
      0x91e5e71792572137, 0x29a8469e9a746481, 0xa83da926a]))) (.leaf 0xc6a3158ba728c08c8))) (.fork
      (.fork (.fork (.leaf 0x1a9926d492d) (.leaf 0x2cf759609b7)) (.leaf 0xb956cf3)) (.fork
      (.leaf 0x274b432508d) (.leaf 0x6999a6063e562e58a14c148150a23a1ca4823800af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x136f049c087) (.leaf 0x3d64d0e)) (.leaf 0x2e636acda95)) (.fork
      (.leaf 0x9d0cf63) (.leaf 0x2cf7a8b101729dc8e0))) (.fork (.fork (.fork (.leaf 0x4284c69)
      (.leaf 0x47d8ff23d8c085)) (.leaf 0x545950c5408a6c)) (.fork (.leaf 0x27314e05359)
      (.leaf 0x3fc8a4824b48e7))))))

/-- A part of `db7_16`. -/
def db7_16_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a48)
      (.leaf 0x10de43290a2428109e40d10204059002)) (.leaf 0x191d5375461)) (.fork (.fork
      (.leaf 0x5eb4be9) (.leaf 0x273b9cd908f)) (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2d204))) (.fork
      (.fork (.fork (.leaf 0x248705840ff) (.leaf 0x2a029cc8f492c489a9)) (.leaf 0x2e5d9d4e739))
      (.fork (.leaf 0x1373427d003) (.leaf 0x3a00d4d34b0d15323cbad2920a3b028c085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x643d90d) (.leaf 0x2a09489d1f6)) (.leaf 0x28a35f0579d)) (.fork (.fork
      (.leaf 0x1bd7371cd6f) (.leaf 0x1374)) (.leaf 0xb97672d423cf49))) (.fork (.fork (.fork
      (.leaf 0x4ba4a63) (.leaf 0x5f01648591921c486101f3d20f412c78a4926a0084))
      (.leaf 0x6a1991e5ed8b15)) (.fork (.leaf 0x64c5229) (.leaf
      (words [0x2f04400b70264085, 0x4d3029c4a4f050c1, 0x8511fb404cf563a0, 0x469dd37a4dd13654,
      0x29f])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x423508b)
      (.leaf 0x1a82646964a53893784dd12123d08b09298c9a22680085)) (.leaf 0x1ab559f55d5)) (.fork
      (.fork (.leaf 0x11fb370cd23) (.leaf 0xb94ae4eb92a7499cfa73c9ce0b1b)) (.leaf 0x28b2a2c28ac)))
      (.fork (.fork (.fork (.leaf 0x24b4919) (.leaf 0x162b53c508f04bc084)) (.leaf 0xb3b6b8b))
      (.fork (.leaf 0x1aa14325035) (.leaf 0x69d17a45e4163c4db13584bf91fb47dc922)))) (.fork (.fork
      (.fork (.fork (.leaf 0x310c0ff) (.leaf 0xa24412e)) (.leaf 0x2a2f6adda77)) (.fork
      (.leaf 0x64c4f59) (.leaf 0x50812e))) (.fork (.fork (.fork (.leaf 0xb954b1f)
      (.leaf 0xb972a2ca8228a8a29a8a448a122647ed1f33d7cf592c809b8)) (.leaf 0xa282896a231097)) (.fork
      (.leaf 0x190d4db52f5) (.leaf 0x24a40a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3564d55) (.leaf 0xede3b70eda)) (.leaf 0x53c54e5)) (.fork (.fork
      (.leaf 0x28b1324cc5f) (.leaf 0x47dcd2f348c085)) (.leaf 0x272f26a89a8))) (.fork (.fork (.fork
      (.leaf 0x3d0c9a5) (.leaf 0x16444054ba7)) (.leaf 0x2e5ba2ee8a7)) (.fork (.leaf 0x16654315011)
      (.leaf
      (words [0x443a04c8e2f2812f, 0x90c440510003d8cf, 0xdb120643790dc432, 0x657a95e053f94d64,
      0xa178139ed275a9c1, 0xa8be]))))) (.fork (.fork (.fork (.fork (.leaf 0x28a8a29a8a4a28a8a0)
      (.leaf 0x179304400a2)) (.leaf 0x29fd645590d)) (.fork (.leaf 0xb99ce0f)
      (.leaf 0xae3e75e9d6a729))) (.fork (.fork (.fork (.leaf 0x1901) (.leaf 0xe80315c085))
      (.leaf 0xa83a8a69cf8f532c789b6)) (.fork (.leaf 0xae1520f)
      (.leaf 0xb932e4a9d7966658f14c147dd0dc43690d2423501331449b605841430444099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x530d4c1) (.leaf 0x47d908f28a89b6)) (.leaf 0x2b9559f564d))
      (.fork (.fork (.leaf 0x593cd41) (.leaf 0x2cfaa809a9047cd03040a101e36e0b1004b8084))
      (.leaf 0xb99ee5d9d5273b423cf6326dc145))) (.fork (.fork (.fork (.leaf 0xa8249b5)
      (.leaf 0x48a122448511f73fc8a49)) (.leaf 0x40490083ff88e1)) (.fork (.leaf 0xae0d0c9) (.leaf
      (words [0xa2232012f0264085, 0x8bc42eb4a4f26dc9, 0x2290003a1cdba351, 0x853913884d6120e4,
      0xae02b7a9d2e72]))))) (.fork (.fork (.fork (.fork (.leaf 0x16790584099) (.leaf 0x64dc14c))
      (.leaf 0xa7de725)) (.fork (.leaf 0x2b873d9cf3f)
      (.leaf 0x2cf659e5654594164e59296444374ff33838d412f70bda))) (.fork (.fork (.fork
      (.leaf 0x4df4bcb) (.leaf 0x2e58b952ce248550dc43250353fccf673d609b826d89a8246014c)) (.leaf
      (words [0x9458b14c44d70111, 0x1d346f31a6463f17, 0xf22d485b20047a7, 0x89cfa7349caa5a49,
      0x275c9d4a74]))) (.fork (.leaf 0x2a054dfd373) (.leaf 0x6aa16673824d153240a2b0264085))))))

/-- A part of `db7_16`. -/
def db7_16_17 : Bank ℕ :=
  .fork db7_16_15 db7_16_16

/-- A part of `db7_16`. -/
def db7_16_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4927) (.leaf 0x59a50c44054ff9))
      (.leaf 0x59754f1)) (.fork (.fork (.leaf 0x1669324cbdd) (.leaf 0x2cfab3a2a05a27cff23a008e1))
      (.leaf 0xb9467559d2d0d4434908f))) (.fork (.fork (.fork (.leaf 0x1eb904c40d7)
      (.leaf 0x17e24db8f6204400b7028c085)) (.leaf 0x2cef9d3e731)) (.fork (.leaf 0x12fb409d003)
      (.leaf
      (words [0x63268891423348c9, 0xd4734c8c6a2f18a, 0xff8dd036f0db8354, 0xc4db135848450003,
      0x72a9c9a7245e7163, 0xa7ea9f6a7d2]))))) (.fork (.fork (.fork (.fork (.leaf 0x5ed57b3)
      (.leaf 0x16650534084)) (.leaf 0x272f5eed791)) (.fork (.fork (.leaf 0x1a6d3714d61)
      (.leaf 0x2a0ea82aa08a7ea8a8a29a8a0a23d1f63d50f443cf8e80)) (.leaf 0x2e5d48a508f))) (.fork
      (.fork (.fork (.leaf 0xffd2974a49) (.leaf 0xa8629ffa2b4dc3)) (.leaf 0x519145a5140a6b)) (.fork
      (.leaf 0x5965229) (.leaf 0x1aac6a9967059b93013da0a77))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3fe4ff3) (.leaf 0xb3ba9fca7ea8a7a262892a2327384df920f4238f633a1cba726b49a1))
      (.leaf 0x1a6358bd5d5)) (.fork (.fork (.leaf 0x407cd4f) (.leaf 0x28933fc8f493488b0d))
      (.leaf 0x59a96685999664))) (.fork (.fork (.fork (.leaf 0x1505) (.leaf 0x14c2530135a47dc085))
      (.leaf 0x2e5da87ea09)) (.fork (.leaf 0x692d02f)
      (.leaf 0xa842a08a7d593064b992c643502437380af)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb976e57) (.leaf 0x289148451fa)) (.leaf 0x28a36a45a6d)) (.fork (.leaf 0x5eb4f3f)
      (.leaf 0xa27a89ca262896))) (.fork (.fork (.fork (.leaf 0x2c74b09)
      (.leaf 0xb93aa0f9d267409cf27386aa5a92597d2293508c682c70084)) (.leaf 0x6a51a8a6a0102f3580bf8))
      (.fork (.leaf 0x17b54ded2ef) (.leaf 0x13974be4e0c3820df73588d4e34c0d2c)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x326cc99) (.leaf 0x7aac125)) (.leaf 0x2a0153a54d5))
      (.fork (.fork (.leaf 0x9c94c55) (.leaf 0x5374d3034b88cd))
      (.leaf 0x15093804d3c34e8c992f50bd2))) (.fork (.fork (.fork (.leaf 0x254c8c9)
      (.leaf 0x2ceb9d22733)) (.leaf 0x2ce3a2ce89d)) (.fork (.leaf 0x162b423d017) (.leaf
      (words [0x2f04940f5028c099, 0xc9ac24708c3050c1, 0x8211f74378f632e9, 0x24e5136c4d612fe4,
      0xd2e64d57cc59914c, 0x5e72e91ca30a7a59, 0x2e5eb38ab8ea8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x9cde731) (.leaf 0x4e84f66)) (.leaf 0x63c58e3)) (.fork (.leaf 0xadecdf9)
      (.leaf 0xb97508f3a1c9b2))) (.fork (.fork (.fork (.leaf 0x16592c74a77)
      (.leaf 0x47dcd0f315c8e10508085)) (.leaf 0x6f81bd66f30ed32a70934)) (.fork
      (.leaf 0x2a03486d207) (.leaf 0x9d2d7d25e9d5bd4dbd2f1481508e40d102a3a04dd231a8a76293c099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x9ad)) (.leaf 0x593d64b)) (.fork
      (.fork (.leaf 0x1513382cd39) (.leaf 0xa85d1f3230c085)) (.leaf 0xa8928bc9d50f6a))) (.fork
      (.fork (.fork (.leaf 0x9ccc9ab) (.leaf 0x13024be12ee2980084)) (.leaf 0xb956e51)) (.fork
      (.leaf 0xa7d509f) (.leaf 0x121447ece862fe8a4804bc12704440e902dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14ff053c091) (.leaf 0x2e4b0530143)) (.leaf 0x2cfb86ee193)) (.fork
      (.leaf 0xa7ecf45) (.leaf 0x4e953974dbd20b))) (.fork (.fork (.fork (.leaf 0x12f52fb4bc5)
      (.leaf 0x17b748a11f63fc8e8036f8a352308084)) (.leaf 0xae4ab88adf920f2c209a0)) (.fork
      (.leaf 0x28914de5365) (.leaf 0x43750933ddce873740dbc31a0c54))))))

/-- A part of `db7_16`. -/
def db7_16_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1f) (.leaf 0x96fc12f))
      (.leaf 0x1a9d53f5467)) (.fork (.fork (.leaf 0x687cbfd) (.leaf 0x9c94c52))
      (.leaf 0x43790ca432109e40d102a405900c3d8ce87))) (.fork (.fork (.fork (.leaf 0x29f504c4125)
      (.leaf 0xf75)) (.leaf 0xa7fe89d)) (.fork (.leaf 0x13af4375001)
      (.leaf 0xa8513944db135847dd0de4008e81374cd622f04bad29988c305840b70264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x69c5a6b) (.leaf 0x3820dfe37d0d2228d08cc)) (.leaf 0x2a255f757a7))
      (.fork (.leaf 0x9c94dbb) (.leaf 0xb9768969cb521c423cf453a049a2))) (.fork (.fork (.fork
      (.leaf 0x13892c6ca63) (.leaf 0x164648690d94348ff33d2cf443a00d0e2c6c8c3))
      (.leaf 0x8059eae7519bde4278c67)) (.fork (.leaf 0x2725483d1f7) (.leaf
      (words [0xa203340b7028c099, 0x8b0a2998a4f26b09, 0x488c683178be82f2, 0xb47ed02e4040ff93,
      0x36c4d61228484120, 0x3564c59196445355, 0x1a7e6929a4064])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x47cd1f1) (.leaf 0x9d5520a47eca68)) (.leaf 0x274959ad62d)) (.fork (.fork
      (.leaf 0x1369371cd31) (.leaf 0xb3f2cf248710cb)) (.leaf 0x70340c1))) (.fork (.fork (.fork
      (.leaf 0x249c91d) (.leaf 0x2e60b97aa2ca8290ca42790344058e80374cca23144b1d))
      (.leaf 0xb99eb8f)) (.fork (.leaf 0x90dd089) (.leaf 0x6411902371cd59)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4034091) (.leaf 0x25ec8cc)) (.leaf 0x6a55a87)) (.fork (.leaf 0x1d5f3d34edf)
      (.leaf 0x9d0273a9ce166158b538e4e2135b2c80b1e29dca5d))) (.fork (.fork (.fork (.leaf 0x3154bad)
      (.leaf 0x163447d8f6336f0dba3488bdc2f20bba2e9c085)) (.leaf 0xb992cfcae510d93830ca4)) (.fork
      (.leaf 0x1ab34ead301) (.leaf 0x9d6d7d85f39793)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37e4df5) (.leaf 0x1a6c69898fa56f54c24810bfc2eec919)) (.leaf 0x2cff544d4ef)) (.fork
      (.fork (.leaf 0xae14c97) (.leaf 0x2b8ba2da893)) (.leaf 0x9d7a75c9d3d1f647d11f3))) (.fork
      (.fork (.fork (.leaf 0x48549a3) (.leaf 0x2e54ae110dc4320ff33d109b7)) (.leaf 0xa8469fd))
      (.fork (.leaf 0x17a7427d01d) (.leaf
      (words [0xca2998a49230c111, 0xce813288c682fa0b, 0xdb13584bf91f6431, 0xc9d6d90e4eb93a84,
      0xa28288]))))) (.fork (.fork (.fork (.fork (.leaf 0xa83ea09) (.leaf 0x40d40b6))
      (.leaf 0x64a5917)) (.fork (.leaf 0x12ed) (.leaf 0xb3de72940588e7))) (.fork (.fork (.fork
      (.leaf 0x6a1cb13) (.leaf 0x11f7315c085)) (.leaf 0x2c78b142c28a49)) (.fork (.leaf 0xb96d227)
      (.leaf 0x48508e104440a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15c056f95bc56e95b8) (.leaf 0x40a4a48)) (.leaf 0x2e4f5995659)) (.fork (.fork
      (.leaf 0x179b370cd4b) (.leaf 0x11f64228084)) (.leaf 0x53e14f04850b202c58b0c26d89a4238412f)))
      (.fork (.fork (.fork (.leaf 0xb3e49a9) (.leaf 0x2f64bc82f188c3)) (.leaf 0x58f14d44db1204))
      (.fork (.leaf 0xb94d0c9) (.leaf
      (words [0x4f26dc143049c0b7, 0x8f443a1cdba2c30a, 0x851206427d02a405, 0xe59696284df93744,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x18fb044c0af)
      (.leaf 0x43790d83d88e803280ba6)) (.leaf 0x9ce6725)) (.fork (.leaf 0x2cf73ddcf49)
      (.leaf 0xb389224405cf693d60b1029dca5d2384087))) (.fork (.fork (.fork (.leaf 0x146d2ff4bd1)
      (.leaf 0x121547dca4924648e0)) (.leaf 0x9d08f61)) (.fork (.leaf 0x4e2537d)
      (.leaf 0x4324f672eb41430264085))))))

/-- A part of `db7_16`. -/
def db7_16_20 : Bank ℕ :=
  .fork db7_16_18 db7_16_19

/-- A part of `db7_16`. -/
def db7_16_21 : Bank ℕ :=
  .fork db7_16_17 db7_16_20

/-- A part of `db7_16`. -/
def db7_16_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x560156)
      (.leaf 0x6ac9ab047dcf723dc0c542e9c0a5)) (.leaf 0x2e654eb538f)) (.fork (.fork
      (.leaf 0x5914bd9) (.leaf 0x275b58acf720584084))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8bae0ea2f))) (.fork (.fork (.fork (.leaf 0x1be704bc0c1)
      (.leaf 0x599d0ca43110144040ff2)) (.leaf 0x9ce6735)) (.fork (.leaf 0x12054274ff3)
      (.leaf 0xb956cffa2768944254f63)))) (.fork (.fork (.fork (.fork (.leaf 0x59f5679)
      (.leaf 0x482120648111f7)) (.leaf 0x6a157ad)) (.fork (.fork (.leaf 0x647cd55)
      (.leaf 0x2cfca8468a9a2751f63a00dcd343c9a8)) (.leaf 0x2cf0b3baceca2ee8b6a2d289d))) (.fork
      (.fork (.fork (.leaf 0x36e4a35) (.leaf 0x29ff80ca01e3b58ed23714db92e9ca34))
      (.leaf 0x3580d563530a35)) (.fork (.leaf 0x53e5229)
      (.leaf 0x9cb937a4dd121447ece813510d302f70bc82c30a77292411002dc0a30264085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d64f55) (.leaf 0xa3168a7a262896a2550db3830ca4))
      (.leaf 0x192159455c5)) (.fork (.fork (.leaf 0x3744d15)
      (.leaf 0x2e64a81a8a047d8ff23d58dd02c349b82690143)) (.leaf 0x4eb93ac4ea93a8))) (.fork (.fork
      (.fork (.leaf 0x53749a1) (.leaf 0x163547ec0b6)) (.leaf 0x2cfda8be9ff)) (.fork
      (.leaf 0x64bd029) (.leaf 0x28a4485120b47e90963748dd036f0c5f26900c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2cfeb3f2cfab3e2cf6) (.leaf 0x5824084)) (.leaf 0x27416a55a67)) (.fork
      (.leaf 0x5914f43) (.leaf 0x2cf737e0a35))) (.fork (.fork (.fork (.leaf 0x28c3)
      (.leaf 0x2a1147d90a3409cf583740b0728d09b82684143)) (.leaf 0x5f217be5ed101b3540be8)) (.fork
      (.leaf 0x596d389) (.leaf 0x17e743790dc43290a2428109e423903440a90164008f71)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x319cc65) (.leaf 0x57fc09b)) (.leaf 0x289f53bd4cd))
      (.fork (.fork (.leaf 0x7ffcc51) (.leaf 0x28a847dcff23d58a49))
      (.leaf 0xb99ecffa842a0ea7fa73e9ce272e3ddcf5626e0111))) (.fork (.fork (.fork (.leaf 0x2c1c99f)
      (.leaf 0x2a2c43750a1)) (.leaf 0x2b95a31e88d)) (.fork (.leaf 0x15cb40a5015) (.leaf
      (words [0xcd02dc0a30264085, 0x414304bc12504440, 0x7d8bad29248c3053, 0x68b39ab059e13a84,
      0xe60b3dab909d6243, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x25c4970a5c096fa5bc)
      (.leaf 0x2fa4ba6)) (.leaf 0x6a05915)) (.fork (.leaf 0xa81cdd3)
      (.leaf 0x9ca54dd4d611f02c24a5c))) (.fork (.fork (.fork (.leaf 0x16452c1ca77)
      (.leaf 0x11f74278d0f315c143)) (.leaf 0x4dc93684d78a62)) (.fork (.leaf 0xa2c51ff)
      (.leaf 0x94b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4dc536d)
      (.leaf 0x48191f742249ad)) (.leaf 0x2a0f5985641)) (.fork (.fork (.leaf 0x14cf371cd3b)
      (.leaf 0xb38eb8e3fccdbe350cd0f)) (.leaf 0x3dd8f62))) (.fork (.fork (.fork
      (.leaf 0x1d51268493d) (.leaf 0x2cf7)) (.leaf 0xb3f6ce3)) (.fork (.leaf 0xa255097)
      (.leaf 0x2a08a81a7389cb9214481d1fe47dd09f3a04dd231a89ac238412f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26408f) (.leaf 0x374c124)) (.leaf 0x6ff5be9)) (.fork (.leaf 0xa284f55) (.leaf
      (words [0x623d54e870444085, 0x91f2423901a3ffcf, 0x8a15d554094c24e6, 0x6ae3a74b699962e5,
      0x2cf])))) (.fork (.fork (.fork (.leaf 0x11f3315cbc1) (.leaf
      (words [0xc42924a3526e09a8, 0xcbbb2c78b092b88a, 0xd58f443d08d62357, 0x640c902f3d9cf583,
      0xa865ec122648491f, 0x9ae64ae3aa0ea2d9, 0xb9]))) (.leaf 0x9d7a7549d291f3)) (.fork
      (.leaf 0x273f4e3d35f) (.leaf 0x28b13ddce0e3830dfb3740dbc))))))

/-- A part of `db7_16`. -/
def db7_16_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c24b07)
      (.leaf 0x9cb1a6648551f2423d01c)) (.leaf 0x1949544545d)) (.fork (.fork (.leaf 0x18f93144bed)
      (.leaf 0xae52b8aae012122c289a2)) (.leaf 0xb99ee5db946cf2ae2aa0848110de3d64e87))) (.fork
      (.fork (.fork (.leaf 0x27390514111) (.leaf 0x17b726a0913)) (.leaf 0x2e5f9d6e741)) (.fork
      (.leaf 0x4e45001) (.leaf
      (words [0x61050c12f03340a3, 0x4a4826d89ac23241, 0x538d0f3288c8c2c7, 0xe48511f73a00e0e3,
      0xab06a71a946a49a7, 0x2ce2adf1]))))) (.fork (.fork (.fork (.fork (.leaf 0x193a64e193664d1932)
      (.leaf 0x13970530084)) (.leaf 0x29f95ed57ab)) (.fork (.leaf 0x8b54dbd)
      (.leaf 0x2e5dadea75c9cb51f7423cf673d8c9a9))) (.fork (.fork (.fork (.leaf 0x137b2c2ca63)
      (.leaf 0x2cfeae5a8c447e90d93d4cdc53708c572c84125)) (.leaf 0x6ac994a5f88f72)) (.fork
      (.leaf 0x6a55225) (.leaf 0x179d4dc53654d652143ff4e8629c4a4926b014304400b7028c099))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x43250c7) (.leaf 0x121b29989ad)) (.leaf 0x2735593d629))
      (.fork (.fork (.leaf 0x12fb355cd33) (.leaf 0x2e52b3aab8243210c637e8c92)) (.leaf 0x537412f)))
      (.fork (.fork (.fork (.leaf 0x17bb26ac915) (.leaf 0x2a0ca29273c2c709b7)) (.leaf 0xb946b7b))
      (.fork (.leaf 0x7a85093) (.leaf 0x28905eb17a45e411fa47dd096408101a31a0c542e9c8e703040a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x372411d) (.leaf 0x136f0490084)) (.leaf 0x2b836a85a83))
      (.fork (.leaf 0x6a74f5d) (.leaf 0xb3baceca2ee8b6a2d289d))) (.fork (.fork (.fork
      (.leaf 0x370cc5b) (.leaf 0xa2552143d1012f)) (.leaf 0xb932ce4adf10c737d0c8c)) (.fork
      (.leaf 0x192f4e3d2fb) (.leaf 0x4dcd1fb42880a30264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x36f4dbb) (.leaf 0xa822a06a7fa7389cb922848511f73a0412f)) (.leaf 0x53c54e7))
      (.fork (.fork (.leaf 0xa824c69) (.leaf 0x11f73fc8084))
      (.leaf 0xb99ee5db9467329cc272e47dcf77))) (.fork (.fork (.fork (.leaf 0x102f249c8e1)
      (.leaf 0x2e55b3da72d48510db4320f633d108e1)) (.leaf 0xa7fe9f5)) (.fork (.leaf 0x5cfd01d)
      (.leaf
      (words [0xdc2e9ca6629240c1, 0x11f74328c563150b, 0x30536c4d613424ce, 0xe59e165a591963c5,
      0xa0aa7da75b9d2e72, 0x2e60b92a]))))) (.fork (.fork (.fork (.fork (.leaf 0xa3168c1)
      (.leaf 0x1a8726ac918)) (.leaf 0x2a1164c590f)) (.fork (.leaf 0x425ce87)
      (.leaf 0x17c653bd4e5515d01d3538be6))) (.fork (.fork (.fork (.leaf 0x193d)
      (.leaf 0x10003a00c57)) (.leaf 0xa88a8ba9d48f69)) (.fork (.leaf 0xb3b5219)
      (.leaf 0x69dd1f73740dbc3588d0f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14ee53b14ea53a14e6) (.leaf 0xb38922647d908f3d00142)) (.leaf 0x2ce359ad653)) (.fork
      (.fork (.leaf 0x16753804d47) (.leaf 0x47ccf5f2470084)) (.leaf 0xb9768bba27e8953808c9a)))
      (.fork (.fork (.fork (.leaf 0xae249a1)
      (.leaf 0xa81a894486121447d90a04274f563d10e8131a8c642e9cb1e26d812f)) (.leaf 0x570945a4bc8921))
      (.fork (.leaf 0xb3ad0c9) (.leaf
      (words [0x762998a3b249c099, 0x8bfa2f28bc62f04a, 0x740d503510d3231a, 0x340190003a04dd23,
      0x205423108a40c501, 0x2a0864392fe4851]))))) (.fork (.fork (.fork (.fork (.leaf 0x17ad04c40a3)
      (.leaf 0x167d3d88e0e3820d443508d40)) (.leaf 0xa82e739)) (.fork (.leaf 0x2b933ddcf45)
      (.leaf 0x1a9457152244090f543580d432f64b1b29dc9b524a00af))) (.fork (.fork (.fork
      (.leaf 0x139f325cbc5) (.leaf 0x48551f740d4b1d2c20a662460084)) (.leaf 0x11f64238dbe3158111))
      (.fork (.leaf 0x2a2f4ebd36f) (.leaf 0x3518d4229c4a35))))))

/-- A part of `db7_16`. -/
def db7_16_24 : Bank ℕ :=
  .fork db7_16_22 db7_16_23

/-- A part of `db7_16`. -/
def db7_16_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0x539937e3d08f403a049ad)) (.leaf 0x17b753bd457)) (.fork (.fork (.leaf 0x5d64be9)
      (.leaf 0x9b7050c085)) (.leaf
      (words [0x3440a90164030f60, 0x10a0427909642310, 0x26a8969d210de435, 0x7b946ce9a8628a4a,
      0x2e6])))) (.fork (.fork (.fork (.leaf 0x217104740e9)
      (.leaf 0x2b80a8b2a18a2da893485121247dcf732c289a2)) (.leaf 0x2cf79d6e737)) (.fork
      (.leaf 0x135f423cfff) (.leaf
      (words [0x2c04940b702bc099, 0xbe42f78a7628d49, 0x540d323158c522ff, 0x240790143a04dbb3,
      0x79056f536448510a, 0xa7f5a605e91]))))) (.fork (.fork (.fork (.fork (.leaf 0x5f657d7)
      (.leaf 0x137504bc084)) (.leaf 0x27535f6d795)) (.fork (.fork (.leaf 0x6a64d65)
      (.leaf 0x9ce509e36f8b10)) (.leaf 0x2cf1))) (.fork (.fork (.fork (.leaf 0x2c2ca4f)
      (.leaf 0xb962e54b3892264848ff33d10142)) (.leaf 0x69f99165eb920e3cf8b07)) (.fork
      (.leaf 0x5f0d223) (.leaf 0x4dc50a24279001))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x407501b) (.leaf 0x47dcc542f18a2b)) (.leaf 0x1a8b595d5d5)) (.fork (.fork
      (.leaf 0x432cdf9) (.leaf 0xa23d35a48491f63d10f412c3499e0440085)) (.leaf 0x69c1a6e69b1a6a)))
      (.fork (.fork (.fork (.leaf 0x592c9a5) (.leaf 0x2e4cb92ab82adf2b7a48a10cb3508c8c2c80143))
      (.leaf 0x2e65a8bea0f)) (.fork (.leaf 0x69f5031)
      (.leaf 0x9c91658591137448a121447dcff23d10ba72920143049411102dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2694131) (.leaf 0x484cff2)) (.leaf 0x29ff6a2da75)) (.fork
      (.leaf 0x5f8cf73) (.leaf 0xa7fc125))) (.fork (.fork (.fork (.leaf 0x2c6cb11)
      (.leaf 0x2e592c80b1e26e09b6)) (.leaf 0x9cea7309c9908936e0c50)) (.fork (.leaf 0x17c94e352f1)
      (.leaf
      (words [0x3034b0d29050c110, 0x11fb3a04d443500d, 0xe3938a4e21365485, 0x4a2a28a69cba7244,
      0x29f]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x34ccd31) (.leaf 0x652c163))
      (.leaf 0x2a23542d4db)) (.fork (.fork (.leaf 0x2753326cc57) (.leaf 0xff23d8cf4428d0142))
      (.leaf 0xb99e75e9d7273e9cf27383ddcca63290c522eb4111))) (.fork (.fork (.fork
      (.leaf 0xd6524a48d3) (.leaf 0x2a2c5f957a9)) (.leaf 0x2cf7a31e89d)) (.fork (.leaf 0x592d015)
      (.leaf
      (words [0x35248891c230c0b7, 0xd622f28bc4293ca, 0xa04e0e3830e0237e, 0xb43790dc3dd8f743,
      0x3884df936c48a120, 0x49a7e69dd64e53f9, 0x2a176a]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d56753) (.leaf 0x2cfcb3cace84864b14)) (.leaf 0x275b652d8fb)) (.fork
      (.leaf 0xb3dce0d) (.leaf 0x2e5d9ca5214437509f42550354008ca32c40b0c293c161))) (.fork (.fork
      (.fork (.leaf 0x5eccb0d) (.leaf 0xa280d0f315c085)) (.leaf 0xa7da88e9c98f412c1899e)) (.fork
      (.leaf 0xa86520b) (.leaf 0x272e5e5562b56f54c1514d21442290153a04b0c2c28a7726b00b902bc099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4eb53a9)
      (.leaf 0xb962e54b38a88c9c9122648491f643710c8427cf583d58f44)) (.leaf 0x2b8159a564d)) (.fork
      (.fork (.leaf 0x162d36f4d45)
      (.leaf 0xa841a9064a17c0487121348411f34370ff33d58f442c78b1c2c28a4926a0084))
      (.leaf 0x2e5db3daa08a7d274b9cb9212423cc8e314cbc1))) (.fork (.fork (.fork (.leaf 0xa26c9ab)
      (.leaf
      (words [0xc74258f623d4cd23, 0x938f4d6930247d90, 0xf397b758f15d553f, 0xc6a5da6664d992d5,
      0xa17a2da8a69cfdaa, 0x52e50b3bacecb3a2, 0xb96ae58b9]))) (.leaf 0xb97ee5d)) (.fork
      (.leaf 0xa83d0a3) (.leaf 0x164653b94de4dd90084008f3e2f78b202c30b08293c9ac26888e10264085))))
      (.fork (.fork (.fork (.fork (.leaf 0x1635047409b) (.leaf 0x35940b6)) (.leaf 0xa266731))
      (.fork (.leaf 0xa8b4f77) (.leaf 0x1a964e3d2fb4ba12263d58b1d))) (.fork (.fork (.fork
      (.leaf 0x135d315cbc9) (.leaf
      (words [0xc82c7cb1428a8084, 0xcf423d00f3f3258b, 0xde121547d8ff23d7, 0xd5f617a65e716354,
      0xe66ae2275b6a41a6, 0x2]))) (.leaf 0xb3facf4b3a921b2c589ae)) (.fork (.leaf 0x28c14ea5363)
      (.leaf 0x9b826d89a926909a2))))))

/-- A part of `db7_16`. -/
def db7_16_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f6cbd9) (.leaf 0x63598d463498d0))
      (.leaf 0x2737539d4c3)) (.fork (.fork (.leaf 0x6a04bf9) (.leaf 0x275b9ce908f3d8c9b70508084))
      (.leaf 0xb99ee5db946cffb3d6ce9))) (.fork (.fork (.fork (.leaf 0x2b7b053c12f)
      (.leaf 0x120648111f7)) (.leaf 0xa27e88d)) (.fork (.leaf 0x14cd4255009) (.leaf
      (words [0xc2c28a4928d414d, 0x8c573150bc42eb4b, 0x6f0d0f3280c90323, 0xc47d8e8137e8df83,
      0x3a84e5138a4dd936, 0x5e73a9c996785991, 0xae42b8eae02b7ca8, 0x2e60b932b94]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x6a5da93) (.leaf 0x48892184838ff23488bba)) (.leaf 0x2b8d5f657b5))
      (.fork (.leaf 0x274f37fcdb9) (.leaf 0x2e5dae5e75c9cb508f))) (.fork (.fork (.fork
      (.leaf 0x14df2c1ca67) (.leaf 0x4318ff23a008e0)) (.leaf 0x1a546929a4068d8d63)) (.fork
      (.leaf 0x2739488d1f3) (.leaf 0xc39))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x485520f)
      (.leaf 0x273c699d08c299c9ad)) (.leaf 0x28a35965635)) (.fork (.fork (.leaf 0x4dfcd31)
      (.leaf 0x1517)) (.leaf 0xb964145))) (.fork (.fork (.fork (.leaf 0x69b4929)
      (.leaf 0x2e59b3dea0ea832a0aa8229fa481d09f3740c68)) (.leaf 0xae3eb81)) (.fork
      (.leaf 0x9cad08f) (.leaf 0x69817a45e4162856e936c4d611fb47d8922)))) (.fork (.fork (.fork
      (.fork (.leaf 0x23c085) (.leaf 0x13852c54085)) (.leaf 0x2cff6ac5a87)) (.fork
      (.leaf 0x9cacf43) (.leaf 0xb3de75529dc8e0))) (.fork (.fork (.fork (.leaf 0x400cbc9)
      (.leaf 0x11fb47d8dd02334111)) (.leaf 0x3830e0237e0d23)) (.fork (.leaf 0x20154dc5325)
      (.leaf 0x699162a4d611f70264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a18e80) (.leaf 0xb3f921c436d0c83fccf4b)) (.leaf 0x2e61545d4f1)) (.fork (.fork
      (.leaf 0xb3ecca3) (.leaf
      (words [0x5f25e895c0584143, 0x50213d14e813564c, 0x60194b64c592740c, 0x497ba5b886f21b68,
      0xb3eeb959cbe5f]))) (.leaf 0xa842892a23a88c9d00f563d50b202c70b1a2c489b8))) (.fork (.fork
      (.fork (.leaf 0x136b) (.leaf 0x47d90db3d8c8e1)) (.leaf 0x2b95a8be9f5)) (.fork
      (.leaf 0x5f05021) (.leaf 0x1a6065251f743690a04080ff33288c682fa0be6293c8c304940a3)))) (.fork
      (.fork (.fork (.fork (.leaf 0xae0eb7b) (.leaf 0x2733800dbf2)) (.leaf 0x64a5925)) (.fork
      (.leaf 0x4e24f57) (.leaf 0xb3dd35b34bca63))) (.fork (.fork (.fork (.leaf 0x22ff2c54acf)
      (.leaf 0x47d8dbe34388cd050c085)) (.leaf 0x4e313824de0ffd34b8bc6)) (.fork (.leaf 0x5375379)
      (.leaf 0xa85d93764118fa))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x58dd635)
      (.leaf 0x40410063ff0ff23a008e0)) (.leaf 0x2e5559c5661)) (.fork (.fork (.leaf 0x5edcd51)
      (.leaf 0xa5f)) (.leaf 0xb99ee5da842a0ea81a7309c99214425508f31a8c6826d89a4))) (.fork (.fork
      (.fork (.leaf 0xb97c9b9) (.leaf 0xa7fdbe96f59bcc3d04ed235bc8c2))
      (.leaf 0x59594ee4e1921e3d389a9)) (.fork (.leaf 0x12f3) (.leaf
      (words [0x1003340b702bc099, 0x8e81293c9ac050c1, 0xd612fe48511fa3d5, 0xe6435612582136c4,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a2d037c0b9)
      (.leaf 0x28a0a2311f63a04bba230c111)) (.leaf 0x2b819d2672b)) (.fork (.leaf 0x2e533d7cf59)
      (.leaf 0x14fe4e5d0173d78a77))) (.fork (.fork (.fork (.leaf 0x14fd3234bcf)
      (.leaf 0x11fb2eec085))
      (.leaf 0x2e5db3d6b8ba8968bba28288c43790ca42890a0427909840d102a405900c)) (.fork
      (.leaf 0x4e3d37f) (.leaf 0x167b545d0c83ff8f7134c4a7624b4099))))))

/-- A part of `db7_16`. -/
def db7_16_27 : Bank ℕ :=
  .fork db7_16_25 db7_16_26

/-- A part of `db7_16`. -/
def db7_16_28 : Bank ℕ :=
  .fork db7_16_24 db7_16_27

/-- A part of `db7_16`. -/
def db7_16_29 : Bank ℕ :=
  .fork db7_16_21 db7_16_28

/-- A part of `db7_16`. -/
def db7_16_30 : Bank ℕ :=
  .fork db7_16_14 db7_16_29

/-- A part of `db7_16`. -/
def db7_16_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac)
      (.leaf 0x1ab24ead39b4bc4f5d34b0ca2298c91d05340a5)) (.leaf 0x2ce34e65387)) (.fork (.fork
      (.leaf 0x15d52fecbdd) (.leaf 0x48551f64324c51))
      (.leaf 0xb99ee5db946ce9ae56b8bae0ea2fa822896a23e7539ca11f64279098))) (.fork (.fork (.fork
      (.leaf 0x1a7d04bc0b9) (.leaf 0x9cb921447ece812c309a0238412f)) (.leaf 0x2b8b9d4e72b)) (.fork
      (.leaf 0x2e673ddcf55) (.leaf 0x167d3ddce0e3820d443508d40)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5955651) (.leaf 0x59fc084)) (.leaf 0x59ed667)) (.fork (.fork (.leaf 0x17d737fcd4b)
      (.leaf 0x47dd09e)) (.leaf 0x2b8f48a4ff32c808e1))) (.fork (.fork (.fork (.leaf 0x2a74a31)
      (.leaf 0x29ff47e8f55348cc51)) (.leaf 0x59814f84e412283d609b5)) (.fork (.leaf 0x4e25229)
      (.leaf 0xb1f26e0143))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c20f063c10f02)
      (.leaf 0x539c9ad)) (.leaf 0x179758bd5bd)) (.fork (.fork (.leaf 0xb984ca1)
      (.leaf 0xb992cf9a2768945ed91fb428cff23d58d222924085)) (.leaf 0xbd22f40bce))) (.fork (.fork
      (.fork (.leaf 0x4e249b5) (.leaf 0x47d91f13748dd03730dbe)) (.leaf 0xa8469ff)) (.fork
      (.leaf 0x6365025)
      (.leaf 0x9ce27329cb9228488921847dd0de43290a240a90204008ff93d20c5626e09b6)))) (.fork (.fork
      (.fork (.fork (.leaf 0xae36b89) (.leaf 0x361cd6e)) (.leaf 0x2e63652d92d)) (.fork
      (.leaf 0x51cced3) (.leaf 0x2cf7a82a73d597965a5961225485120b3730dbf3508111))) (.fork (.fork
      (.fork (.leaf 0x9ce4b1d) (.leaf 0xa8b275859994fe4ea136c4d6c085))
      (.leaf 0x53d94ec538900734e8bd2)) (.fork (.leaf 0x5755305)
      (.leaf 0x591937648390024000ffe2f38bca2998a622688085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2fbcbed) (.leaf 0x5e140a5)) (.leaf 0x273f53c54c3)) (.fork (.fork
      (.leaf 0x1aa13244bfb) (.leaf 0x2e64b9897bd4e093804bc50ca4238ff234c8d2c2c30a4826d0085))
      (.leaf 0xb99ee5db946cff9cf27329cb8f733d8cf4c))) (.fork (.fork (.fork (.leaf 0x2ce7053c13b)
      (.leaf 0xa8b68c69d78f73)) (.leaf 0x2b7da2ce88d)) (.fork (.leaf 0x53bd00b)
      (.leaf 0xb982e4cae42b7c6a1921c43290c44278ff93a1cdf42eb4b1026b08c305340a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1bce6f31bca6f21bc6) (.leaf 0x3834d22)) (.leaf 0x2ced5f757b9)) (.fork
      (.leaf 0xa294dc5) (.leaf 0x2e5d4874e8726a08e1))) (.fork (.fork (.fork (.leaf 0x14f12c84a69)
      (.leaf 0x64797b648511f742390204078c572c78b0a29248e0)) (.leaf 0x3198c5c3148ba7)) (.fork
      (.leaf 0x9d4d1f5) (.leaf 0x2463))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x48a5225)
      (.leaf 0xa2c9a9e6999a6459ed66458f562854493aa47dca7705340b7)) (.leaf 0x28c559f5637)) (.fork
      (.fork (.leaf 0x139b37dcd33) (.leaf 0x2a0ea8129fa42890a03740c68))
      (.leaf 0x1a8e64997be3d38b11))) (.fork (.fork (.fork (.leaf 0x1a8f26ac92d)
      (.leaf 0xb93ecf74894a5f)) (.leaf 0xb93ece3)) (.fork (.leaf 0x9cfd08f) (.leaf 0xb2026dc143))))
      (.fork (.fork (.fork (.fork (.leaf 0x13590444085) (.leaf 0xb3fcf622c549ab))
      (.leaf 0x2e5d6aada97)) (.fork (.leaf 0x9cfcf59)
      (.leaf 0xb3dea2c9c916715929646591162b427cdd036f0dba3510d4234a0bdc2f689a2))) (.fork (.fork
      (.fork (.leaf 0x4234c55)
      (.leaf 0xa85e72e9c9162a4db12283d8ce813830dfa37e0dce36f0c662ee8a352308085))
      (.leaf 0x4ea93a04e58a5e)) (.fork (.leaf 0x272b4ded35f)
      (.leaf 0x9d6d66458ad4fd53050c940510123d8cca73150bdc))))))

/-- A part of `db7_16`. -/
def db7_16_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c0a2a) (.leaf 0x1941))
      (.leaf 0x1903532d45d)) (.fork (.fork (.leaf 0x17a931a4be7) (.leaf 0x2a18a85aa14)) (.leaf
      (words [0xde43510a04279096, 0xa8969d7a75447d90, 0x88aa18a2f68baa26, 0x7b976e51b3a6b82a,
      0x2e6])))) (.fork (.fork (.fork (.leaf 0x243704440ff) (.leaf 0x26d09a926808e0))
      (.leaf 0x2e4f9d2e741)) (.fork (.leaf 0x1373428cfff) (.leaf
      (words [0x562eb4b06050c111, 0x4dc636f0d23323cc, 0x7d8f423d00f3f3a0, 0x6a2327589ce27264,
      0xb99e9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x63fd8fb) (.leaf 0xa8651f6))
      (.leaf 0x28955ed579d)) (.fork (.fork (.leaf 0x1ab5383cd63) (.leaf 0x109e))
      (.leaf 0xb97672d423cf673d8cf49))) (.fork (.fork (.fork (.leaf 0x29cca5f)
      (.leaf 0x3d58f413438c5728d0085)) (.leaf 0x6a399265ef921e3d38b11)) (.fork (.leaf 0x64a5223)
      (.leaf
      (words [0xe62c80a4f24700af, 0x10243d34e812fe8b, 0xf197c05e75791486, 0xc9d0273e9cf192c5,
      0xa7fa8a0a25a88])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x423908c4229088)
      (.leaf 0x1a986a39a8440d10323590bfc)) (.leaf 0x1aa959d55d5)) (.fork (.fork
      (.leaf 0x11c13634d29) (.leaf 0xa8468a0a23273848a0ff23d58f543d10f3e3738c662c80b1c))
      (.leaf 0x97125c297025be))) (.fork (.fork (.fork (.leaf 0x1663) (.leaf
      (words [0x5e2fe8b1026a09a2, 0x8e023718d623238c, 0xd0f4c3d20f443d0, 0x743490c8425908f4,
      0x5d553b1384487120, 0x59a8e6a21a666981, 0xa862a059d3e72d6a, 0x96ae52b8dae2aa2d, 0xb3dab])))
      (.leaf 0xb39eb7b)) (.fork (.leaf 0x6a5d035)
      (.leaf 0x48a11f740a8ff231a0c5e2f28a48230c12e04941110264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2fa40a5) (.leaf 0x13752c1c085)) (.leaf 0x2a176a7da77)) (.fork (.leaf 0x64a4f53)
      (.leaf 0x2a029cc8f492c489aa))) (.fork (.fork (.fork (.leaf 0xb92cb1f)
      (.leaf 0x28c1a2ee8b3544d3a84e58f703d78085)) (.leaf 0xa28a898a2390953708c5a)) (.fork
      (.leaf 0x18fb4d7d2fb) (.leaf
      (words [0x2b24648c9044c0a3, 0x8bcb29dca5d2924a, 0xa04dc23538d44319, 0x65e9163f47e90033,
      0x17a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x353cd4b)
      (.leaf 0xf103c38f0c)) (.leaf 0x53dd4dd)) (.fork (.fork (.leaf 0xa284c5d)
      (.leaf 0x27383fc8f63)) (.leaf
      (words [0x132c409b326a813b, 0x8f4236e8c522e9cb, 0x87121247dd0d23d5, 0x7b946cff9c9a7244,
      0x2e6])))) (.fork (.fork (.fork (.leaf 0x38248cd) (.leaf 0xa8b13aa4ea136e4db0085))
      (.leaf 0x2e5da2de8a1)) (.fork (.leaf 0x597d015)
      (.leaf 0x2a0aa7da8a0a23273a9c99a865ed91f642390882e9c9ac230c111)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa27e897) (.leaf 0x17c1050c0a2)) (.leaf 0x28c7652d909)) (.fork
      (.leaf 0xb97ce09) (.leaf 0x2e5db38a75b9d2e7296a71a8b69e9a70698121147d11f04374ff3))) (.fork
      (.fork (.fork (.leaf 0x17cb) (.leaf 0x47dcd2f315c085)) (.leaf 0xa81a89e9cd8f4b2c589ae))
      (.fork (.leaf 0xae05213) (.leaf
      (words [0xb804bc11102bc099, 0x4e812c80b0c293c9, 0xd6122848511fa40c, 0x856f53884df93764,
      0x7386a5192c5e4165, 0x29f4a292])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x51b546b)
      (.leaf 0x58f91f6427d08f36e8b202c309b6)) (.leaf 0x2b8f59e5649)) (.fork (.fork
      (.leaf 0x591cd41) (.leaf 0x64bcf583d10b0b26e00b7)) (.leaf 0x273b9c9922348711fa423c9b4)))
      (.fork (.fork (.fork (.leaf 0xa7dc99f) (.leaf 0x12294890f44268812f))
      (.leaf 0x3510d3a34c08cd)) (.fork (.leaf 0xaded0c7) (.leaf
      (words [0x2f03340a30264085, 0x8c6a2eb4a4824701, 0x7ed1f74288e87374, 0xe69816284d612144,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x165d051409b) (.leaf 0x646412e))
      (.leaf 0xa7d6725)) (.fork (.leaf 0x2b7b3d74f45) (.leaf 0x59e139743710173d88f5e29dc8e7)))
      (.fork (.fork (.fork (.leaf 0x4dd4bc5) (.leaf 0x4d9121547d908a40c0ff33d58084)) (.leaf
      (words [0xc4c092f84bb8085, 0x93344ca93204c593, 0xd9935c4d493484cf, 0x84e393844de93704,
      0x13ac4e8939]))) (.fork (.leaf 0x29ff4e0d36d) (.leaf 0x3ddcf5d382cdfa))))))

/-- A part of `db7_16`. -/
def db7_16_33 : Bank ℕ :=
  .fork db7_16_31 db7_16_32

/-- A part of `db7_16`. -/
def db7_16_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c)
      (.leaf 0x14ff4e6d0c843110003ff88e7)) (.leaf 0x59254dd)) (.fork (.fork (.leaf 0x5964bdd)
      (.leaf 0x58d11f73748dc536ecd0e)) (.leaf 0xb99ee5db946cffb3a6b95ae2eb82a8ba896))) (.fork
      (.fork (.fork (.leaf 0x37c0d5) (.leaf 0x9d55506530d1f6)) (.leaf 0x2ce99d26737)) (.fork
      (.leaf 0x12f14084fff) (.leaf 0x10204068be82f88919239c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e9d7a5) (.leaf 0x315c8c2)) (.leaf 0x27275ebd791)) (.fork (.fork (.leaf 0x696cd63)
      (.leaf
      (words [0xf2c50a4926a099f, 0x4d3a34c0d2e3488d, 0x7d90c73d30f44373, 0xc4de93784dd11fb4,
      0x9155ef95be530937, 0x46a04a2a674969a9, 0x2b80a8])))
      (.leaf 0x2e5db3bab80a89aa2348a5211427cc682c289a2))) (.fork (.fork (.fork (.leaf 0x3d3cb15)
      (.leaf 0x29ff4e209a4)) (.leaf 0x51a94605158a67)) (.fork (.leaf 0x593d219)
      (.leaf 0x163c56e935847c4e8704400b7028c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dccf71) (.leaf 0xbc82f18bbb)) (.leaf 0x193759ad5cb)) (.fork (.fork
      (.leaf 0x400cd31) (.leaf 0xa24e7384378ff23488b0d)) (.leaf 0x15d457495cc))) (.fork (.fork
      (.fork (.leaf 0x53dc9b7) (.leaf 0x6a097b24de13744be521448492103d08b09))
      (.leaf 0x2e4fa85ea0d)) (.fork (.leaf 0x688d02f) (.leaf
      (words [0x2504440c102dc0a3, 0x9b626b09a204bc1, 0xd60c542e9cb2026e, 0x6432908e4220ff93,
      0x7386a417c048a11f, 0x2a08a292]))))) (.fork (.fork (.fork (.fork (.leaf 0x2e5cb96ae58b95ae54)
      (.leaf 0x751c124)) (.leaf 0x289d6a35a6f)) (.fork (.leaf 0x59e4f71)
      (.leaf 0x2cf79d4e73f48949b6))) (.fork (.fork (.fork (.leaf 0xa844b21)
      (.leaf 0xb98e7496a71a986a4166459816583d881430440084)) (.leaf 0x64b992464690273560bf0)) (.fork
      (.leaf 0x179d4da52f1) (.leaf
      (words [0xca2988a5d2474085, 0x102a4058f713a00b, 0xd7520b47ed08e40d, 0xc643d9045f9d3af4,
      0xa315a6]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc91)
      (.leaf 0x688c0b7)) (.leaf 0x28c7544d4d1)) (.fork (.fork (.leaf 0x319cc53)
      (.leaf 0x59794f64e38ff23d589b8)) (.leaf 0x2a029cca72e3d349aa))) (.fork (.fork (.fork
      (.leaf 0xbf924b48c9) (.leaf 0x2748431d08f)) (.leaf 0xa28689d)) (.fork (.leaf 0x16294225011)
      (.leaf
      (words [0x4304bc125028c099, 0xce812e9c9ac230c1, 0xd612fe48211f73d8, 0xc59914c24e5136c4,
      0x4728c29e9674b97c, 0x2a179cba]))))) (.fork (.fork (.fork (.fork (.leaf 0x27369cd27329cc272e)
      (.leaf 0x13892c6c085)) (.leaf 0x21bb652d8d3)) (.fork (.leaf 0x2a2f383cdcf)
      (.leaf 0xae2e8b49d52752423cf443d089a2))) (.fork (.fork (.fork (.leaf 0x16592c84a71) (.leaf
      (words [0x729cc9292464085, 0xcc572ee8b142c4cb, 0x560d4e3530d33343, 0x24321027406cf5c3,
      0x21247dd0de43710d, 0xc94dd488d21c4851, 0x69b194a64c190e5e, 0x416ac9aa86a99a76,
      0x2a05a29a8a4a27e7, 0xa86]))) (.leaf 0x69d1a6a6980926)) (.fork (.leaf 0x29fb484d20b) (.leaf
      (words [0xb6050c0b902bc099, 0x4c522f78a63293c9, 0xa04dcc3528d2c345, 0x428108e42290003,
      0x5bd530520647c91f, 0x2a089d2d9305e41])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e15383) (.leaf 0xa83a8a63d609ad)) (.leaf 0x593d645)) (.fork (.fork
      (.leaf 0x14fd37d4d37) (.leaf 0xd223238ba6230c084))
      (.leaf 0x43790ca42890a0427903440a90204059002))) (.fork (.fork (.fork (.leaf 0x9cb49a5)
      (.leaf 0xb992e5ea8b2a096a153ae48912223828dd03534bfc2c78a3426d88e00584143)) (.leaf 0xb96ee4b))
      (.fork (.leaf 0x28c14365093) (.leaf 0x28a14850c6a31a0c5e31509ac238412f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14e104c4091) (.leaf 0xd4d24648cc)) (.leaf 0x8be6191)) (.fork
      (.leaf 0xa7d4f3f) (.leaf 0x59996643d78f5c323cbc529c0a2b))) (.fork (.fork (.fork
      (.leaf 0x2f3cbc5) (.leaf 0x6a419285f0121c4860f583d58f4c3d10f422c78b1c29249a8))
      (.leaf 0xa8b2a22a861207)) (.fork (.leaf 0x4db5363) (.leaf 0x1aa8599d35805341110264085))))))

/-- A part of `db7_16`. -/
def db7_16_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c7cb1b) (.leaf 0xd583558d54))
      (.leaf 0x1a9953c546b)) (.fork (.fork (.leaf 0x193b324cbef) (.leaf 0x12103d10f423d0012f))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95))) (.fork (.fork (.fork (.leaf 0x289704e411d)
      (.leaf 0x2743)) (.leaf 0xa7ee88d)) (.fork (.leaf 0x13a54345003)
      (.leaf 0x1a765ea920a48150a040a90203fcca4f)))) (.fork (.fork (.fork (.fork (.leaf 0x6995a63)
      (.leaf 0xd2f28d0085)) (.leaf 0x2a115f157ab)) (.fork (.leaf 0x370cdb9)
      (.leaf 0x2e5d9d7272d423cf62))) (.fork (.fork (.fork (.leaf 0x13892c6ca5f)
      (.leaf 0xb97ae54ae4121c484921143710d23fccf3f3238ba72c1899e)) (.leaf 0x18c462e98b06298bf1))
      (.fork (.leaf 0x2727483d1f1) (.leaf
      (words [0x22230812502dc099, 0xff92eeca66293c9, 0x8a120b40b9010400, 0x158a14d54dbd2fe4,
      0x591164])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x437d0dd)
      (.leaf 0xb99ae64b97a75b9cf273a9ce1660596965858b962854493aa3dc4f53)) (.leaf 0x2741597d62d))
      (.fork (.fork (.leaf 0x135f36fcd2f) (.leaf 0x2cea48710dc43290c83d8c084)) (.leaf 0x65040af)))
      (.fork (.fork (.fork (.leaf 0x5f4c919)
      (.leaf 0x2a179d7163e535d3aa4e58f723dc0dd23730db80584084)) (.leaf 0xb97eb95)) (.fork
      (.leaf 0x86dd0db) (.leaf
      (words [0xe1230c12e0264085, 0xc683150bad293c8, 0x82d1f13fccdd036f, 0x69cd272e9caa7244,
      0x2cf]))))) (.fork (.fork (.fork (.fork (.leaf 0x3d8c14f) (.leaf 0x165d0508085))
      (.leaf 0x2b936adda85)) (.fork (.leaf 0x1bfd3d64ed7) (.leaf 0x2cf7a8bc125))) (.fork (.fork
      (.fork (.leaf 0x3b54bad)
      (.leaf 0x272e9c9137148a0f633a04e0c37e8df83738dbc34b8c662ee8ba62308085))
      (.leaf 0xb972cf4ae310d13810c9c)) (.fork (.leaf 0x1a994e35305)
      (.leaf 0xa86aa186ac1a9f69dd6664c04f702498125)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x374cdcf) (.leaf 0x6a79936058c0b9)) (.leaf 0x2cff544d4e7)) (.fork (.fork
      (.leaf 0xadecc91) (.leaf 0xb3fab8aa2da8a7a25672f47ccff23808df83268c90))
      (.leaf 0xb99ee5db9467319cb91f73d88e81))) (.fork (.fork (.fork (.leaf 0x470c953)
      (.leaf 0x2e4b43210c6)) (.leaf 0xa8269f7)) (.fork (.leaf 0x17954235021) (.leaf
      (words [0xcd02dc0a30264085, 0xc12f049411103d40, 0x248a662920161050, 0x647d90ca3ddcdfa3,
      0xb92ab7a63e94d]))))) (.fork (.fork (.fork (.fork (.leaf 0xa816a03) (.leaf 0x1a7d04b80b7))
      (.leaf 0x6485917)) (.fork (.leaf 0x10df3dcce87) (.leaf 0x2cf79ca5088))) (.fork (.fork (.fork
      (.leaf 0x6a0cb0b) (.leaf 0x10973d34c57)) (.leaf 0x26d89ac26888e1)) (.fork (.leaf 0xb92d229)
      (.leaf 0x29cca66))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x2988085)) (.leaf 0x2cf759e5653)) (.fork (.fork (.leaf 0x179336ecd4d)
      (.leaf 0x47cd0da3fc8084)) (.leaf 0x9d7a75a9d511f7))) (.fork (.fork (.fork (.leaf 0xb3b49a9)
      (.leaf
      (words [0xc42e98b0726808c3, 0x4d4e3530d362f18b, 0x88d1f042250063d0, 0x253714c651593584,
      0x73e9ce95bd53a14e, 0x29ffa7e2]))) (.leaf 0x58b94c64d791f6)) (.fork (.leaf 0xb92d0c7) (.leaf
      (words [0xf503340b7028c099, 0x8b0c2690143049c0, 0xdd13584bf92143a1, 0x95eb1644530537e4,
      0xe9674b9a7c64618f, 0x9cea72e9c91]))))) (.fork (.fork (.fork (.fork (.leaf 0x18a703040af)
      (.leaf 0x11f72ee8ba6230812f)) (.leaf 0x9cc6727)) (.fork (.leaf 0x2cef3d9cf49)
      (.leaf 0x14dc48710173d609b626a49a02384087))) (.fork (.fork (.fork (.leaf 0x14532f8cbcf)
      (.leaf 0x4855035)) (.leaf 0x573092b)) (.fork (.leaf 0x4e45375)
      (.leaf 0x6a999285f01666597564e4e290dc4324d152eb4a71298c0a5))))))

/-- A part of `db7_16`. -/
def db7_16_36 : Bank ℕ :=
  .fork db7_16_34 db7_16_35

/-- A part of `db7_16`. -/
def db7_16_37 : Bank ℕ :=
  .fork db7_16_33 db7_16_36

/-- A part of `db7_16`. -/
def db7_16_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf
      (words [0x63239c14304940a5, 0x8c683158c542f28a, 0x3210a03d60e0a328, 0x84bc520547dd0ca4,
      0x63c53053ab4dbd35, 0x6e74b69d97a759e1, 0x2e60b92aa239d]))) (.leaf 0x2e614ebd389)) (.fork
      (.fork (.leaf 0x163f319cbdb) (.leaf 0x4854f57))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8bae0ea2fa24a7339ca8e8736e89b4))) (.fork (.fork (.fork
      (.leaf 0x1bc7044c0c1) (.leaf 0x1a66698179c36e8d0f2f98ba62460913230c084)) (.leaf 0x9cfe72f))
      (.fork (.leaf 0x11f54234ff9) (.leaf 0x9d2cdf636f0d4334c8a77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59cd671) (.leaf 0x530c110)) (.leaf 0x69f57af)) (.fork (.fork (.leaf 0x190f373cd57)
      (.leaf 0x2a18a2c273e3d14b1f)) (.leaf 0x2e5d48a5096423cdbb26a49a3))) (.fork (.fork (.fork
      (.leaf 0x3564a3b) (.leaf 0x29ff5f217c25f013784dd93744d9521426d89a4))
      (.leaf 0x2fe0bee2f90a2b)) (.fork (.leaf 0x53c5223) (.leaf 0x9cb922848511fb3d08e81050c110)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d54f53) (.leaf 0x164c539137c3d10bc82f189a1))
      (.leaf 0x190958d55cb)) (.fork (.fork (.leaf 0x3c44d15) (.leaf 0x2e5e48a51f63d58b0d))
      (.leaf 0x4da13664d91362))) (.fork (.fork (.fork (.leaf 0x14bf)
      (.leaf 0x11f647c90de428908b3fccf62)) (.leaf 0x2cf3a896a05)) (.fork (.leaf 0x6495029)
      (.leaf 0x7aa9d42427cc69)))) (.fork (.fork (.fork (.fork (.leaf 0xb3cecef) (.leaf 0x5e140a2))
      (.leaf 0x273b6a4da61)) (.fork (.leaf 0x15c3)
      (.leaf 0x2cf7ae028bb48411fb47cca77293c9a2239c113))) (.fork (.fork (.fork (.leaf 0xa284b21)
      (.leaf 0xb92ace243710d243290c440c90303d8c12e)) (.leaf 0x597165259210173508bda)) (.fork
      (.leaf 0x594537f) (.leaf 0x9d4a74e59c566b58a962847d8f77)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3174c5b) (.leaf 0x8b3c111)) (.leaf 0x289153954d1)) (.fork (.fork
      (.leaf 0x1d57) (.leaf 0x4d690134000ff23d8ce812380084)) (.leaf
      (words [0xf2c509ab2380143, 0x8f773d9cf493a00d, 0x8a1226486d0ca3fc, 0x9d2273e9ce272e4,
      0xa08a2d28a8a29a8a, 0x76cffb3cea0ea832, 0xb9])))) (.fork (.fork (.fork (.leaf 0x584157)
      (.leaf 0x2b91a8b29f5)) (.leaf 0x2b8da2ee893)) (.fork (.leaf 0x15bb406d011) (.leaf
      (words [0xe723348c904bc099, 0xbdb2e9ca3124888, 0xd612114058ffe36e, 0x45e9179058f136c4,
      0xa7da9f49c9a72]))))) (.fork (.fork (.fork (.fork (.leaf 0x864e191) (.leaf 0x10c73d8ce80))
      (.leaf 0x691d8d9)) (.fork (.leaf 0xa7fcdcd) (.leaf 0xb3fecf5b3b120a423cf633d309ac))) (.fork
      (.fork (.fork (.leaf 0x16452c34a71) (.leaf 0x2a10a81a8a048a11f74280e81315c143))
      (.leaf 0x120647f11f2)) (.fork (.leaf 0x28a1488d1fd) (.leaf 0xd5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4d9d365) (.leaf 0x120747dd0893fcc9ad)) (.leaf 0x2a09596d63f)) (.fork
      (.fork (.leaf 0x146d3594d39)
      (.leaf 0xb3d1a7c48450dc4324f553d2cf483838d0e3298ba62c78b142c44b0c))
      (.leaf 0xb972cf4ae310cf))) (.fork (.fork (.fork (.leaf 0x1be92694937) (.leaf 0x2cf74894084))
      (.leaf 0xb3bece5)) (.fork (.leaf 0x275f436d08f)
      (.leaf 0x11fa292012f049c11103d40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1397053c087) (.leaf 0x3c6cd0e)) (.leaf 0x28996fc5bd3)) (.fork (.leaf 0xa25cf4f)
      (.leaf 0xb3dd01729dc9a3))) (.fork (.fork (.fork (.leaf 0x2f8cbbb)
      (.leaf 0x11f63ff4ff23a00dd3358cc652eeca350440084)) (.leaf 0x6ad9aac6a8892c)) (.fork
      (.leaf 0x273f4e3d35d) (.leaf 0x6aa16673d8c14d0264085))))))

/-- A part of `db7_16`. -/
def db7_16_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca73) (.leaf 0x1aa85f60f68))
      (.leaf 0x193153dd461)) (.fork (.fork (.leaf 0x17e7328cbe9) (.leaf 0x28969cb8f4d))
      (.leaf 0x2cffb3d6ce9a271228489921c485121248150ca4320f533d38e87))) (.fork (.fork (.fork
      (.leaf 0x272904c4113) (.leaf 0x17bf26a0919)) (.leaf 0x2e679d6e739)) (.fork (.leaf 0x4e15003)
      (.leaf
      (words [0xf28ec92d2460914, 0x15ba4818dce3544d, 0x4397d8590963c58a, 0x76aa1a7a69d1a6c6,
      0xa8bea1]))))) (.fork (.fork (.fork (.fork (.leaf 0x64b592b) (.leaf 0x2a090508125))
      (.leaf 0x29f75ebd7a5)) (.fork (.fork (.leaf 0x8604dd3) (.leaf 0x0))
      (.leaf 0x2cffb3b2a029d3e7369cc920a423cf6326b09aa))) (.fork (.fork (.fork
      (.leaf 0x137d2c34a5f) (.leaf 0x2b8eade921326889a0)) (.leaf 0x6a8993a5f48f62)) (.fork
      (.leaf 0x6a2d21b)
      (.leaf 0x9cb9904640979d4dc536548511fb3ff4f563a04b14298ca4926b014304400b7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x428d0a1) (.leaf 0x2a089ce5660530d1f734b89b5))
      (.leaf 0x272b593562d)) (.fork (.fork (.leaf 0x351cd33)
      (.leaf 0x47dd0dc43190203d8cf5c3488ba72330084)) (.leaf 0x525c0e9))) (.fork (.fork (.fork
      (.leaf 0x17b3268c919) (.leaf 0x2a079cf672d596121c4050ff23a00c512c809b726848c2))
      (.leaf 0xb92eb7d)) (.fork (.leaf 0x750d0a1)
      (.leaf 0x1a6669818f958b96285305206427d08c40a101d4008ffc239c0af)))) (.fork (.fork (.fork
      (.fork (.leaf 0x35940b9) (.leaf 0x4324ff2)) (.leaf 0x2b7d6a75a7f)) (.fork (.leaf 0x6a44f55)
      (.leaf 0xa7fa72e47f4f4d2c409a8))) (.fork (.fork (.fork (.leaf 0x352cbe3)
      (.leaf 0x9cbd1f63d8cba6)) (.leaf 0xb932ce4adf10c537d0c8c)) (.fork (.leaf 0x192f4e3d2f9)
      (.leaf 0x58a94c24db9204427908e40d102a40710163d8ce8029748e0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36f8dbc36e8db8) (.leaf 0x17a65e591f6427d08f40bd028))
      (.leaf 0x2b8f544d4df)) (.fork (.fork (.leaf 0xa7fcc6b) (.leaf 0x275b59c166658f96343dc8a69))
      (.leaf 0x596121547f10954040ff93194c5d2f50bd22f28bc804ec111))) (.fork (.fork (.fork
      (.leaf 0x101d24648e7) (.leaf 0xb93ace6ae1ab7e48510c53d8cf443d08f40325cb06267812f))
      (.leaf 0xa2de8ad)) (.fork (.leaf 0x167d4375017) (.leaf
      (words [0xcd02dc0a30264085, 0xc12f049411103d40, 0xd88c922998a48050, 0x59e151247dd0ca3,
      0x75b9d2dab063e97e, 0x2e4aae42]))))) (.fork (.fork (.fork (.fork (.leaf 0xa2ee8b7)
      (.leaf 0x699c918)) (.leaf 0x2a0964c590d)) (.fork (.leaf 0x3bbce81)
      (.leaf 0xa31a8b747ecc97324cc5e))) (.fork (.fork (.fork (.leaf 0x64bcb1f)
      (.leaf 0xf633d10e80315cbdd2f1c8e0)) (.leaf 0xa87a8b69d38f67)) (.fork (.leaf 0xb38d21b)
      (.leaf 0x163c56f521447d90a0425908e422d02040490023fcc919239c111028c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x14e453894e053794dc)
      (.leaf 0xb3dace2488cff33d78f5c3d08b1d28ac9b7)) (.leaf 0x2ceb599564f)) (.fork (.fork
      (.leaf 0x166937e4d47) (.leaf 0xa8097e15f0122847ccf562c70b152c40a352330084))
      (.leaf 0xa29a89ca2490963718c5e))) (.fork (.fork (.fork (.leaf 0xadec9a3)
      (.leaf 0x59114dc4dd12272ee89a2230c085)) (.leaf 0x57294624be891d)) (.fork (.leaf 0xb38d0c7)
      (.leaf 0x59396444054ba7)))) (.fork (.fork (.fork (.fork (.leaf 0x1793044c0a5)
      (.leaf 0x596164e40590103d10bc72920a2a269012f)) (.leaf 0xa826739)) (.fork
      (.leaf 0x2b953ddcf43) (.leaf 0x53f4df837d8d443508d37))) (.fork (.fork (.fork
      (.leaf 0x139b324cbc7) (.leaf 0xdba3588ba624608c3)) (.leaf 0x10243550bec24700af)) (.fork
      (.leaf 0x2a254e9536f) (.leaf 0xb952cec434ce0c3828d23))))))

/-- A part of `db7_16`. -/
def db7_16_40 : Bank ℕ :=
  .fork db7_16_38 db7_16_39

/-- A part of `db7_16`. -/
def db7_16_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x269499f) (.leaf
      (words [0x2a4040f77299c09b, 0x90c8431d0c440d10, 0xe5135847c90dc434, 0x554094ff4ead39f4,
      0x9d6d51]))) (.leaf 0x17b5538d457)) (.fork (.fork (.leaf 0x2fe4be5)
      (.leaf 0xae02b7cade922648610023d8cc903230b2026dc084)) (.leaf 0xa87a8b69d38f6a))) (.fork
      (.fork (.fork (.leaf 0x3cc0e9) (.leaf 0x54494c247d8a68)) (.leaf 0x2cfb9d6e733)) (.fork
      (.leaf 0x4cbcfff) (.leaf 0x1a9c5f310de43710c83dd0f633a04e0c3550d0f3248bfa2eb4a2b05840af))))
      (.fork (.fork (.fork (.fork (.leaf 0x5f3d7cd) (.leaf 0xbdb28a8084)) (.leaf 0x27495f45795))
      (.fork (.fork (.leaf 0x6a44d5f) (.leaf 0x28a7428109e)) (.leaf 0x13a))) (.fork (.fork (.fork
      (.leaf 0x2b04a49) (.leaf 0x1648591937448a12243d04e803438c572ee8b2029208e0))
      (.leaf 0x69c19085e81200)) (.fork (.leaf 0x5ee5219) (.leaf 0x17e65f8167b56f53ae4ea12e8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4055013) (.leaf 0x9ca27269c90f443d00f3e))
      (.leaf 0x1a8559255d5)) (.fork (.fork (.leaf 0x4284dd3)
      (.leaf 0xb97ae58b92ab81a8929fba24922847d8ff33d60f563d04dfa3718dbc3248b0a))
      (.leaf 0x64e993864d9934))) (.fork (.fork (.fork (.leaf 0x591499f)
      (.leaf 0xa822738652990e58a94d64db9224427d08f3fc8f633d50df4238414302d8084))
      (.leaf 0x2e67a8b6a09)) (.fork (.leaf 0x1a75427502f) (.leaf
      (words [0xf502dc0a30264085, 0x8c3050c12504440, 0x280f442e9cb0c292, 0xa75096444dd11f74,
      0x29f49c91ea]))))) (.fork (.fork (.fork (.fork (.leaf 0x248c0af) (.leaf 0x137b2c2c085))
      (.leaf 0x29fd6a15a77)) (.fork (.leaf 0x5f24f59) (.leaf 0x8bec0f5))) (.fork (.fork (.fork
      (.leaf 0xae4cb09) (.leaf 0x274948a4f62373c8cc)) (.leaf 0x80ca0288078d86)) (.fork
      (.leaf 0x17c94e3d2ef) (.leaf 0x28c52f28a6224a40a30264085)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x34bcd2d) (.leaf 0x10ca432109e40d10163d8ce87)) (.leaf 0x2a1553f54d5))
      (.fork (.fork (.leaf 0x274b324cc53) (.leaf 0x28a147dd0103fc8f4429209a304bc084))
      (.leaf 0xae5ab8ca25a88c9cba7244871212482d0ca4320ff93d8cf56))) (.fork (.fork (.fork
      (.leaf 0xd4d24648d3) (.leaf 0x2a2c3294c69)) (.leaf 0x2cf3a2ee89f)) (.fork
      (.leaf 0x16414285017) (.leaf
      (words [0x1c23348c903340a3, 0xbe229209b626b09, 0xa00e0e3830c642fa, 0xe489921243790ca3,
      0x7269c917d25f097a, 0x8aa0aa81a9f69ca2, 0xb3]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d2e749) (.leaf 0x102124548e0)) (.leaf 0x274b64e58fd)) (.fork (.leaf 0xb39cdf7)
      (.leaf 0x275b6ac9a8a6a21a86437509f425503526ac161))) (.fork (.fork (.fork (.leaf 0x5eb4b07)
      (.leaf 0x13ae437d0134024f63)) (.leaf 0xa7da88e9c98f3f2c1899e)) (.fork (.leaf 0x2a09489520b)
      (.leaf 0x58b935847ece813748a76293c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e8d3a1) (.leaf 0x163f47d908f36e8bd029a4a3b28a89b6)) (.leaf 0x2b7f599d649)) (.fork
      (.fork (.leaf 0x5864d47) (.leaf 0x11f3343c084)) (.leaf 0xa2a28a6a28273b2c80b1e))) (.fork
      (.fork (.fork (.leaf 0xa2449a1) (.leaf 0x138e4e1137a400900034c0bc8)) (.leaf 0xb996e55))
      (.fork (.leaf 0xa82509f)
      (.leaf 0x2b849cfa7309c9a724489921040a8e873150c502e9cb08293c9b42384127)))) (.fork (.fork
      (.fork (.fork (.leaf 0x161303fc099) (.leaf 0x2cfd3d88f4d)) (.leaf 0xa25e72f)) (.fork
      (.leaf 0xa864f63) (.leaf 0xb3d6ce659c5665594964e4371017))) (.fork (.fork (.fork
      (.leaf 0x4cacbc9) (.leaf 0x2a0ca80a9f8a7d122847d8ff23738c66))
      (.leaf 0xb3facf4b3a92192c589ae)) (.fork (.leaf 0x28a74e3d369)
      (.leaf 0x9d2da7663e97aa599d36f4db1358482920543290a229c412504440a5))))))

/-- A part of `db7_16`. -/
def db7_16_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f44bcf) (.leaf 0x1bda6f18ed5))
      (.leaf 0x272b538d4c5)) (.fork (.fork (.leaf 0x1a7b31acbf9) (.leaf 0x28953d1012f))
      (.leaf 0x2e67b976e51b3fecf2b3a6b949d6a74b3d8cf4c))) (.fork (.fork (.fork
      (.leaf 0x2a1f055c125) (.leaf 0x2b819d22725)) (.leaf 0xa87e8b7)) (.fork (.leaf 0x52ad007)
      (.leaf
      (words [0xb524888c30534143, 0xd293454c502eb49, 0x3710da422cf5637e, 0x25e91790489520b4,
      0xb909cea7266a497c, 0xb982]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a35a89)
      (.leaf 0x2b93058012e)) (.leaf 0x5f157b1)) (.fork (.leaf 0x9d04dbf)
      (.leaf 0x2e62b9768c5a2827599ced08f))) (.fork (.fork (.fork (.leaf 0x516ca69)
      (.leaf 0x4360ff33d2ce803438c572c6c8e0)) (.leaf 0x161c584960857f8d45)) (.fork
      (.leaf 0x273548751f7) (.leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x482d207)
      (.leaf 0x273c47c108c299c9ad)) (.leaf 0x289f595d635)) (.fork (.fork (.leaf 0x4dd4d31)
      (.leaf 0x3d8c085)) (.leaf 0xae1412f))) (.fork (.fork (.fork (.leaf 0x64dc91f)
      (.leaf 0x1a8e6a31926649121c3d30b13)) (.leaf 0xae56b7b)) (.fork (.leaf 0x9c9508b) (.leaf
      (words [0x4304440b7028c085, 0xb0c29249a424701, 0x288ff93d10e8736f, 0x54db121447e91f64,
      0x90e5eb167856e94d, 0x2b8ea7d1a7c69d1]))))) (.fork (.fork (.fork (.fork (.leaf 0x480411d)
      (.leaf 0x4be4085)) (.leaf 0x2cf36ab5a8d)) (.fork (.leaf 0x25c13d14f1d)
      (.leaf 0x2cf79d5562a545d4ff47f4a77))) (.fork (.fork (.fork (.leaf 0xf753294bad)
      (.leaf 0x2cf447d8f6337ecdbf)) (.leaf 0x3298c9c3248bbb28c08c8)) (.fork (.leaf 0x4c95317)
      (.leaf 0x17e3599d63d56f536f4bc50dc428901d4058a7726b0085)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x383ce09) (.leaf 0x539d1fa3fe49ad)) (.leaf 0x2e5d54354f5)) (.fork
      (.fork (.leaf 0xb3b4c97) (.leaf 0x64c5927646d4f64be10134028d4434e8bdc2f4891d))
      (.leaf 0x163447f91fc2f1cbbb))) (.fork (.fork (.fork (.leaf 0x4cac953)
      (.leaf 0xb38921543248e1)) (.leaf 0x2b8da88e9fb)) (.fork (.leaf 0x5f0501b)
      (.leaf 0xa7fa72e47f4f4d)))) (.fork (.fork (.fork (.fork (.leaf 0x2a2ea8b2a2aa8a2a26)
      (.leaf 0x2cfb97ce192)) (.leaf 0x2b8f652d91d)) (.fork (.leaf 0x4dfcf49)
      (.leaf 0xb3dd7924e652f147c50954221001))) (.fork (.fork (.fork (.leaf 0x6f54a9b)
      (.leaf 0xa2a27403d60f56374cb20)) (.leaf 0x48892184838ff93488bba)) (.fork (.leaf 0x5305359)
      (.leaf 0x5f8167b56f53a84ba0f77))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x58bd62b)
      (.leaf 0x423c8e0)) (.leaf 0x2e5559c565b)) (.fork (.fork (.leaf 0x5eb4d51) (.leaf 0x13a5))
      (.leaf 0xb99ee5d9cb5214427d08f))) (.fork (.fork (.fork (.leaf 0xb9749b9)
      (.leaf 0xa7fdbe06f59bcc3b4cd6f)) (.leaf 0x59194de4dd920e3cf89a5)) (.fork (.leaf 0x436d0c7)
      (.leaf 0x11103a40c102dc0a30264085)))) (.fork (.fork (.fork (.fork (.leaf 0x194b058c0af)
      (.leaf 0x164c489d0173d60b112920084)) (.leaf 0x2b839d26725)) (.fork (.leaf 0x2e513d84f57)
      (.leaf 0x166f4e5d01729dc8e1))) (.fork (.fork (.fork (.leaf 0x539cbd3)
      (.leaf 0x58b962a58a14c247c89180444085)) (.leaf 0x2a2fa8950de43710d443490a3)) (.fork
      (.leaf 0x2b954eb537b) (.leaf 0x59ed51743210003ff8ffd3dc4a7624b4099))))))

/-- A part of `db7_16`. -/
def db7_16_43 : Bank ℕ :=
  .fork db7_16_41 db7_16_42

/-- A part of `db7_16`. -/
def db7_16_44 : Bank ℕ :=
  .fork db7_16_40 db7_16_43

/-- A part of `db7_16`. -/
def db7_16_45 : Bank ℕ :=
  .fork db7_16_37 db7_16_44

/-- A part of `db7_16`. -/
def db7_16_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x1a6458a91f70264085))
      (.leaf 0x2e4b4e5d38b)) (.fork (.fork (.leaf 0x162d3154bdd) (.leaf 0x121540c4ff23a008c2))
      (.leaf 0x11c))) (.fork (.fork (.fork (.leaf 0x1a9d05340b7) (.leaf 0x6a7993605800b6))
      (.leaf 0x2b8f9d76729)) (.fork (.leaf 0x3ff4ff3) (.leaf 0x599cd44343ca77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x598565f) (.leaf 0x16290444084)) (.leaf 0x64857b9)) (.fork (.fork
      (.leaf 0x635cd59) (.leaf 0x122848712184080f583d58f4c3d08d502f98ba62c30a4926a08cc02d80a3))
      (.leaf 0x2e5d48a508f32349a9268c8c9))) (.fork (.fork (.fork (.leaf 0xd2d2974a35)
      (.leaf 0xa7fe032807a0108038d6e3438a34)) (.leaf 0x59e15104ea0f70)) (.fork (.leaf 0x536d20b)
      (.leaf 0x4e2921447f51f13a18d442f70b0c292414304400b7028c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d14f41) (.leaf 0x164c5390f442f2c9a1)) (.leaf 0x17bf595d5bd)) (.fork (.fork
      (.leaf 0x3544d15) (.leaf 0x1a846a09a7c4848f3f)) (.leaf 0x10964251092))) (.fork (.fork (.fork
      (.leaf 0x515c919) (.leaf 0x1a7a69c108b40d50092ff0bf62f40084)) (.leaf 0x2ce9a866a05)) (.fork
      (.leaf 0x190d4275025) (.leaf 0x136c4d611f04274ff30494111)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2ceab3a2ce6b392ce2) (.leaf 0x200f371cd6e)) (.leaf 0x69dda63)) (.fork
      (.leaf 0x53c4f53) (.leaf 0xb3dd1fd47d8111))) (.fork (.fork (.fork (.leaf 0xa234b0d)
      (.leaf 0x2a1759e166758f0084)) (.leaf 0x597165259210113508bda)) (.fork (.leaf 0x5915377)
      (.leaf 0x69898fa56f54c24d691f2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3158c543148c50) (.leaf 0x90dc111)) (.leaf 0x274b53fd4c7)) (.fork (.fork
      (.leaf 0x6f1cc51) (.leaf 0xa88ea0fa81e8b6a2350d23808c9a))
      (.leaf 0x2b80adfab7a3298c922eecb0a2c209a5))) (.fork (.fork (.fork (.leaf 0x2e550564143)
      (.leaf 0xa8b275f)) (.leaf 0x2b87a2f688d)) (.fork (.leaf 0x15094345009) (.leaf
      (words [0x2f0494111028c085, 0x8d152eb4a6605341, 0xbf91f74289020400, 0xc63e966456e94c24,
      0x1a9]))))) (.fork (.fork (.fork (.fork (.leaf 0x7545d4f) (.leaf 0x400ce80))
      (.leaf 0x2e535f3d7c9)) (.fork (.leaf 0x28c13824dc3) (.leaf 0xb3facf4b3a921c))) (.fork (.fork
      (.fork (.leaf 0x5734a73) (.leaf 0xa822a0248a11f742890a13a04b202c409b8))
      (.leaf 0x3748dc836f8d0f28e88d2)) (.fork (.leaf 0x289548551fd) (.leaf 0x941))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13044c093004bf92fc) (.leaf 0x275b6a79a7669b163f26b40b6))
      (.leaf 0x2a075955641)) (.fork (.fork (.leaf 0x13ab383cd33)
      (.leaf 0x4324e0c3438c8f2e98a672330084)) (.leaf 0x14d65308a68))) (.fork (.fork (.fork
      (.leaf 0x6ab492d) (.leaf
      (words [0x1b297c9a42688918, 0x8dd036f0c683150b, 0x81d09f4058f44374, 0x25ec164a53e52254,
      0xb8dadfaa0ca249a9, 0xb966e51b3de]))) (.leaf 0xb976ced)) (.fork (.leaf 0x274b431d08f)
      (.leaf 0x596120f3a04bde293c099)))) (.fork (.fork (.fork (.fork (.leaf 0x137904c4087)
      (.leaf 0x59c4085)) (.leaf 0x6acda9f)) (.fork (.leaf 0x9d74f77)
      (.leaf 0x405cd502f68a7724600a3))) (.fork (.fork (.fork (.leaf 0x4324c93)
      (.leaf 0x139747d90da4320ff3)) (.leaf 0x5f817d65f30912)) (.fork (.leaf 0x27334e0d35b)
      (.leaf 0x28c5599164158ad4fd530536c4d611f743790103dc4f6329241610494111))))))

/-- A part of `db7_16`. -/
def db7_16_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca5d) (.leaf 0x2a24a2f2754))
      (.leaf 0x192553b5461)) (.fork (.fork (.leaf 0x5efcbe9) (.leaf 0x2e5eae390dd))
      (.leaf 0xb99ee5db9468ba48149b2))) (.fork (.fork (.fork (.leaf 0x25d3050c107)
      (.leaf 0x16524e0921a3d289a8)) (.leaf 0x2e5b9d4e73f)) (.fork (.leaf 0x4df5001)
      (.leaf 0x2cf6b3892264850ff33d30f443d08f40269012f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x646d917) (.leaf 0x2a0548751f6)) (.leaf 0x28a95f2579d)) (.fork (.fork
      (.leaf 0x7004d6f) (.leaf 0x1647)) (.leaf 0x27349cca72e9cb5228489921c4851212428909c3d209a8)))
      (.fork (.fork (.fork (.leaf 0x13072a64a63) (.leaf 0x11f73fccf413438c57))
      (.leaf 0x6a619305f212283d60b1b)) (.fork (.leaf 0x69dd207) (.leaf
      (words [0x1003d40b70264085, 0xbc82c50a4f050c1, 0x28102a404ce8134c, 0x44de93744d652144,
      0x1a774e3938])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4255093) (.leaf
      (words [0x52293ca3426888cc, 0x4dbe36e8d293238c, 0x590023d10f423d0, 0x6423108a40d10204,
      0x21448490d243210c, 0x693944e3d35c4d61, 0x9cf273258f94d64e, 0x8ea8b68929d4a74b,
      0x2e4ab39ab94ae4ab, 0x2e4eb93]))) (.leaf 0x58cd629)) (.fork (.fork (.leaf 0x483cd23)
      (.leaf 0xa7e672c3d14b0c)) (.leaf 0x2a24a88aa1e))) (.fork (.fork (.fork (.leaf 0x5e4c915)
      (.leaf 0xb99e75b9cb5658423cf4c314c9b7)) (.leaf 0xb3deb93)) (.fork (.leaf 0x1ab3436d031)
      (.leaf
      (words [0x1102dc0a30264085, 0xa4826d89a404941, 0x148bfc2f78bad2c3, 0x43d10e813454ca43,
      0x1f74229034405901, 0x293744d692224851, 0x6a497c259696444e, 0xf4a2a28a09cb2724, 0xa8229])))))
      (.fork (.fork (.fork (.fork (.leaf 0x324c14f) (.leaf 0x2b8f058412e)) (.leaf 0x6a2da7d))
      (.fork (.leaf 0x652cf73) (.leaf 0x2e58ae210d13800c98))) (.fork (.fork (.fork
      (.leaf 0xb98cb1d) (.leaf 0x28a99cbd22848511f63d8cbba)) (.leaf 0xa842a06a7f109d3748c6a))
      (.fork (.leaf 0x191b4df52f9) (.leaf 0xa8bea186ac1a774db9301298c92804940b9028c085)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x358cd5f) (.leaf 0x11a23b48d6a2a68932))
      (.leaf 0x2b7d53f54df)) (.fork (.fork (.leaf 0x28c5329cc5f) (.leaf 0x48a101536e89b826d8143))
      (.leaf 0xb99ee5db946cff3d8cf56))) (.fork (.fork (.fork (.leaf 0x3d3c9ad)
      (.leaf 0x27485f497a748150de428908e40d103140a101e40590023748d23)) (.leaf 0x2e55a2ee8a9))
      (.fork (.leaf 0x16694325017) (.leaf 0x275b6ac194a63e91f73dc8f703538c922e9ca3524888c3))))
      (.fork (.fork (.fork (.fork (.leaf 0xa2a68a3) (.leaf 0xd6124608cc)) (.leaf 0x29fd647590f))
      (.fork (.leaf 0x3824dff) (.leaf 0xb97672948510dd427d0354058e87328cb102c30a4f))) (.fork (.fork
      (.fork (.leaf 0x646cb0b) (.leaf 0x53c13884000f453a00c57)) (.leaf 0xa83a8a69cf8f552c789b6))
      (.fork (.leaf 0xae2d215) (.leaf 0x9cdd1f64238111))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14d053394cc53294c8) (.leaf 0x11f6423cf6329dca2a)) (.leaf 0x597d64f)) (.fork (.fork
      (.leaf 0x595cd47) (.leaf 0x64991f340a0db82c50b102474084))
      (.leaf 0xb976b96ae2272d48711f03d8cc963198bbb2c6cb13293c12f))) (.fork (.fork (.fork
      (.leaf 0x2a13) (.leaf 0x12284890f442ee8a3526948c304bc084)) (.leaf 0x405900c4008ff83a188e7))
      (.fork (.leaf 0xae350d3) (.leaf 0x24368b394c1423908c4051012401cdba343ca77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x174903340a3) (.leaf 0xe812e9ca4828a8084)) (.leaf 0xa7fe731)) (.fork
      (.leaf 0x2b8d3da4f45) (.leaf 0x274b37e0df636f0a35))) (.fork (.fork (.fork (.leaf 0x4dfcbcb)
      (.leaf 0xb96521547d90353fccf56)) (.leaf 0xe863450bac)) (.fork (.leaf 0x2a0d4e3536f)
      (.leaf 0x13ab2f1cbc129c4a63))))))

/-- A part of `db7_16`. -/
def db7_16_48 : Bank ℕ :=
  .fork db7_16_46 db7_16_47

/-- A part of `db7_16`. -/
def db7_16_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4931) (.leaf 0x166737e0d4629c4a35))
      (.leaf 0x51b5459)) (.fork (.fork (.leaf 0x166f325cbd9)
      (.leaf 0x2a07a2327243fc8f633d10b0c26dc085)) (.leaf 0x2a0ca822739))) (.fork (.fork (.fork
      (.leaf 0x1fff044c0df) (.leaf 0x10ca423903440810164008a48)) (.leaf 0x2cf59d4e735)) (.fork
      (.leaf 0x4c1cfff) (.leaf
      (words [0xa72998a4828ac111, 0xcc532f6cbc82f04b, 0x5100a3d78f5c323, 0xa4ea136e4db108c4,
      0x59913a]))))) (.fork (.fork (.fork (.fork (.leaf 0x5ef57bb) (.leaf 0x2fc4a2a))
      (.leaf 0x27355ef5795)) (.fork (.fork (.leaf 0x1a79374cd63)
      (.leaf 0x2a0ea7e28a6a26289547d8f583a00b1e2c709a8)) (.leaf
      (words [0x3234b09b32684085, 0x4f563d48f423cf8d, 0xdd922848990093ff, 0xa53b93904e193804,
      0x1660597964])))) (.fork (.fork (.fork (.leaf 0x1007299ca49) (.leaf 0x29ff2eecba6))
      (.leaf 0x57515ca5700a73)) (.fork (.leaf 0x5e6d1fb) (.leaf
      (words [0x30297414304bc0a3, 0x90003fccf5636f8d, 0x23908c4075012400, 0xb47f10a242810954,
      0x37e4dd12fe485120, 0x6964e58f14e65359, 0x244a8b89a7459])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x400cffd) (.leaf 0x536d21b26b49a1)) (.leaf 0x1a7959055d3)) (.fork (.fork
      (.leaf 0x40ccd63) (.leaf 0x3fc8f56348cb0d)) (.leaf 0x5e8179e5e7179a))) (.fork (.fork (.fork
      (.leaf 0x573492d) (.leaf 0x2e5853593ae4eb0fff3fccca52f44bbb299c8e02330084))
      (.leaf 0x2e55a87ea0f)) (.fork (.leaf 0x1a67423d031)
      (.leaf 0x164258f14d54d691f24281096422d0123198ba729248c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2e66b992e62b982e5e) (.leaf 0x138f2c7c085)) (.leaf 0x28bb6ab5a6f)) (.fork
      (.leaf 0x5ed4f45) (.leaf 0x593c099))) (.fork (.fork (.fork (.leaf 0xadecb0b)
      (.leaf 0x2e58b9492292c80b1c26e09b6)) (.leaf 0x6a59a8c6a090313588bfa)) (.fork
      (.leaf 0x17b74e1d2ef) (.leaf 0x432908e40d102a40810164008a4f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x329cca1) (.leaf 0x751c127)) (.leaf 0x2a03539d4db)) (.fork (.fork
      (.leaf 0x9cccc53) (.leaf 0x2a08a28165a537122848991f74028fff3d50d42268c8e1))
      (.leaf 0x2e67b976e51b3aa8969cf273a9ce272e48950c73da0f562eb49ae26a89a0))) (.fork (.fork (.fork
      (.leaf 0x26bc8c9) (.leaf 0x274837dcdbf)) (.leaf 0x2ce7a2ce89f)) (.fork (.leaf 0x16394255017)
      (.leaf
      (words [0xf502dc0a30264085, 0x414304bc12504440, 0xd8ce0e24708c3053, 0xa535920847dd0de3,
      0xe5eae39e9674b98f, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x27409cfa73c9cea738)
      (.leaf 0x2f7cbba)) (.leaf 0x643d8fb)) (.fork (.leaf 0xae1cdff)
      (.leaf 0xb975214423cf563d30f4a))) (.fork (.fork (.fork (.leaf 0x5994a71)
      (.leaf 0x1930649565753752f8409c91d)) (.leaf 0x806200e8010ef12ae8952)) (.fork
      (.leaf 0x2a07486d20b) (.leaf 0x12144054f4c3a04b0c268c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4e4538f) (.leaf 0x14d647d908f36e8bd129c8a6828eca2a)) (.leaf 0x597d645))
      (.fork (.fork (.leaf 0x15c53554d41) (.leaf 0x47dc8c3))
      (.leaf 0x43290c8427903440a90163d8ce87))) (.fork (.fork (.fork (.leaf 0x9cf49b5) (.leaf
      (words [0x1d28ac99f2498084, 0x8d4e2fe0be82f20b, 0x36501d3ffcf703d5, 0x24c092ee4ba12294,
      0x9145f617ce5ed17b, 0x59920647991a6461, 0xb99dab06a]))) (.leaf 0xb996e4b)) (.fork
      (.leaf 0xa7ed0a3) (.leaf 0x13624d611f73a18dd236f8dbc3158c542f70bac)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15cd02e4099) (.leaf 0x10df3dcce80)) (.leaf 0x272f97265a5)) (.fork
      (.leaf 0xa814f4d) (.leaf 0x10172e9ca77))) (.fork (.fork (.fork (.leaf 0x13012ff4bcb)
      (.leaf 0x2a029cc8f4c2c489a9)) (.leaf 0xae4ab88adf92112c209a0)) (.fork (.leaf 0x28994e05363)
      (.leaf 0x9d6d20547dd0d23fccf583824df837d8dbc34c8d303158c54298c14f))))))

/-- A part of `db7_16`. -/
def db7_16_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f04bbb) (.leaf 0x807c12f))
      (.leaf 0x1bd95345473)) (.fork (.fork (.leaf 0x1a63314cbf9) (.leaf 0xf633d10d23268c12f))
      (.leaf 0x2b96ae32b824848f43))) (.fork (.fork (.fork (.leaf 0x29ff04ec125) (.leaf 0xa86e748))
      (.leaf 0xa816897)) (.fork (.leaf 0x1453406d007)
      (.leaf 0x2a0aa7fa9f69cb91fd42890a03d08e813730c642c409ac26888e1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x69e5a75) (.leaf 0x3508d3834b88cc)) (.leaf 0x2a2f5f957a9)) (.fork
      (.leaf 0x9cccdbb) (.leaf 0x2e5dae5ab949d7272d423cf443a1c9a2))) (.fork (.fork (.fork
      (.leaf 0x13912c74a63) (.leaf 0x10d94238f4b3d10d0e315cb1b)) (.leaf 0x203a7b49d6a7008c91))
      (.fork (.leaf 0x272b484d1f7) (.leaf
      (words [0xcd02dc0a30264085, 0xa66293c9a2050c0, 0x158c542fa0be22c5, 0xc3a1cd4e3518c5d3,
      0x1fc425508e4074ff, 0xf14d64dd136c4d89, 0x5931646591164258, 0xc669e9a7469a9902,
      0xa44a8b8a1667ff9b, 0x2cf6967])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x47dd1f3)
      (.leaf 0x2e50b932e4a9cfd65c58b52264850f633d60b0c26b49a4)) (.leaf 0x275559d562b)) (.fork
      (.fork (.leaf 0x136f373cd2f) (.leaf 0x2e4ab3c921c43750c53d8c160050c084)) (.leaf 0x86b40e9)))
      (.fork (.fork (.fork (.leaf 0x1917267c91d) (.leaf 0xb956a1fa85cca231a8c68))
      (.leaf 0xae2eb7b)) (.fork (.leaf 0x96cd09f) (.leaf 0x47d908e4234111)))) (.fork (.fork (.fork
      (.fork (.leaf 0x40d40b9) (.leaf 0x405cff2)) (.leaf 0x6a45a8b)) (.fork (.leaf 0x8014ef5)
      (.leaf 0x48151f73748dbb))) (.fork (.fork (.fork (.leaf 0x3d3cbad)
      (.leaf 0x11f63d8cdfa3488084)) (.leaf 0xb99acfeae590db3838ca6)) (.fork (.leaf 0x4cad307)
      (.leaf 0x2a1aa86274e6a9da6b59e967858fcf703da8a77)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37ecdf9) (.leaf
      (words [0x344040f77299c09b, 0x10d243210c743110, 0xe7d3944d611f2437, 0xb545550253fd3ab4,
      0x275]))) (.leaf 0x2e4b53f54f5)) (.fork (.fork (.leaf 0xae3cca7)
      (.leaf 0x28a09ce272e48a108d3fc8f4c3a049b8)) (.leaf 0x90))) (.fork (.fork (.fork
      (.leaf 0x48a49b7) (.leaf 0xb38a88c9c9122948991f643710c83fcc8e1)) (.leaf 0x2b83a8669fb))
      (.fork (.leaf 0x5ed501f) (.leaf 0x50c12f049411103d40c102dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa83ea0d) (.leaf 0xb39c14c)) (.leaf 0x2b876515915)) (.fork (.leaf 0x4c3ced7)
      (.leaf 0x2cf79ca48e7))) (.fork (.fork (.fork (.leaf 0x6a44b1d) (.leaf 0x28a8a276894))
      (.leaf 0x3d50f4a3d00e81)) (.fork (.leaf 0xb97d223) (.leaf 0x121404440a30264085))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x15d457495d057395cc) (.leaf 0x2c54a48))
      (.leaf 0x2e5359ad65d)) (.fork (.fork (.leaf 0x17a7373cd4d) (.leaf 0x47e90924228084))
      (.leaf 0xb99ee5d9d5108f3d8c9a5))) (.fork (.fork (.fork (.leaf 0xb93c9b5)
      (.leaf 0x29ff808201e8064d6e)) (.leaf 0x59214e04de12103d0099f)) (.fork (.leaf 0xb9750d3)
      (.leaf 0x135847ed1f7405900236ecbca0264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x191504bc0af) (.leaf 0x10204068be82f8891923808c2)) (.leaf 0x9ce6727)) (.fork
      (.leaf 0x2cfd3ddcf4d) (.leaf 0x59c139748910173508a7729748e1))) (.fork (.fork (.fork
      (.leaf 0x14cf317cbd3) (.leaf 0x591962848551f73cf8dbe2f38085)) (.leaf 0xa2d11ff)) (.fork
      (.leaf 0x2b7b4e55379) (.leaf 0x11ff))))))

/-- A part of `db7_16`. -/
def db7_16_51 : Bank ℕ :=
  .fork db7_16_49 db7_16_50

/-- A part of `db7_16`. -/
def db7_16_52 : Bank ℕ :=
  .fork db7_16_48 db7_16_51

/-- A part of `db7_16`. -/
def db7_16_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23488cc) (.leaf 0x11f73288bc12eb412f))
      (.leaf 0x4ead397)) (.fork (.fork (.leaf 0x5934bdf) (.leaf 0x4854f42))
      (.leaf 0x2e51b3fecf5b3a6b95ae2eb83a8b921c4848ff9))) (.fork (.fork (.fork (.leaf 0x3840cd)
      (.leaf 0xa28521431a8c683178c54238412f)) (.leaf 0x2ce99d0e72f)) (.fork (.leaf 0x4874ff9)
      (.leaf 0x4e3138a4e2137f)))) (.fork (.fork (.fork (.fork (.leaf 0x5e4d791)
      (.leaf 0x29d0a7229c0085)) (.leaf 0x6a257b7)) (.fork (.fork (.leaf 0x193b37ecd57)
      (.leaf 0x428909e3d60e80)) (.leaf 0xa29a8a4a26522948651fe))) (.fork (.fork (.fork
      (.leaf 0x2c84a3b) (.leaf 0x29ff26908cd)) (.leaf 0x40c90284078a49)) (.fork (.leaf 0x58bd1f7)
      (.leaf 0x4850e8636f8db82c50b0c29249a4050c12f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d8cf5d) (.leaf 0x2e64b96ae5048a12262c789b6)) (.leaf 0x1925593d5cb)) (.fork (.fork
      (.leaf 0xf5f37ecd15) (.leaf 0x2e64ae2aa0ca24d0de3fc8f413488b0d)) (.leaf 0x53194c453094c0)))
      (.fork (.fork (.fork (.leaf 0x53949a3) (.leaf 0x57295c84bd491d)) (.leaf 0x2cfda8b6a05))
      (.fork (.leaf 0x193b432d027)
      (.leaf 0xa8229fea7da7385e9179048a121447d90a240c4ff93d10e8131a092204bc111)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb3f6cfb) (.leaf 0x859c110)) (.leaf 0x27556aa5a67)) (.fork
      (.leaf 0x593cf4d) (.leaf 0x2cf748911f6428901229dc9b7))) (.fork (.fork (.fork
      (.leaf 0xa7f4b0d) (.leaf 0x2a106ac19285edd79c5e49225484cf6226d89a10494084))
      (.leaf 0x5f017b65eb101f)) (.fork (.leaf 0x599d397) (.leaf 0x10a13738dcc)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31acc67) (.leaf 0x859c113)) (.leaf 0x28b1540d4cf))
      (.fork (.fork (.leaf 0x8044c5f) (.leaf 0xa81e7404224f563a04dbe))
      (.leaf 0xb99ee5db946cff2c409ab))) (.fork (.fork (.fork (.leaf 0x2f248c9)
      (.leaf 0x59596545949650)) (.leaf 0x2b95a316893)) (.fork (.leaf 0x15d540cd015) (.leaf
      (words [0xf92e9c91c24600a3, 0x92064080f6a3198b, 0x43964258f162856e, 0x6a71a7a69d1a606,
      0xa8bea176ac9ab]))))) (.fork (.fork (.fork (.fork (.leaf 0x9ca6725) (.leaf 0x3bccba6))
      (.leaf 0x6a25921)) (.fork (.leaf 0xa824dd3) (.leaf 0x2e5d537108f3a1c12e))) (.fork (.fork
      (.fork (.leaf 0x164d2c24a77) (.leaf 0x3fccd432920a34230c143)) (.leaf 0x58f163258a0a70))
      (.fork (.leaf 0x29f54845205) (.leaf 0x1ec3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4ded377) (.leaf 0x121043689ad)) (.leaf 0x2a1959a5641)) (.fork (.fork
      (.leaf 0x537cd37) (.leaf 0x2b7b4324c8f)) (.leaf 0x2cfeb3d2cea4864b16))) (.fork (.fork (.fork
      (.leaf 0x801c955) (.leaf
      (words [0x2f2ee88e0230c084, 0xf4236f0d503528d, 0x28f633d60f543d1, 0x6485121243710c84,
      0xe58b952a08a28122, 0x2]))) (.leaf 0xb3deceb)) (.fork (.leaf 0xa27d097)
      (.leaf 0x48511fb3a18bfa2eb0a4f247012f049c11102dc0af0264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148d037c091) (.leaf 0x2b8f3d88f3f)) (.leaf 0x273380ae003)) (.fork (.leaf 0xa2a4f57)
      (.leaf 0x2ce6b3894fd432500b37d8a66))) (.fork (.fork (.fork (.leaf 0x120731acbc1)
      (.leaf 0x11f63ff4ff23a00dbe2eec084)) (.leaf 0xa3128baa2c11fb)) (.fork (.leaf 0x274b4e6535d)
      (.leaf 0x18fa5e9d0a023840a5))))))

/-- A part of `db7_16`. -/
def db7_16_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c34b09) (.leaf 0x190e63e891e))
      (.leaf 0x1a79536d46b)) (.fork (.fork (.leaf 0x6454bed) (.leaf 0xa81a7369cb921b425cff2))
      (.leaf 0xb99ee5db946cfab3d6ce9ae2a8969d6a74b488d2044378f4c3d089a9))) (.fork (.fork (.fork
      (.leaf 0x2743053c111) (.leaf 0xb97d0dc)) (.leaf 0x9d7e74b)) (.fork (.leaf 0x13994325001)
      (.leaf 0x2a0aa81a9f69cea72647e909f423908c3d30dbc36e8c643168c502c509ac)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1944650994064f993c) (.leaf 0x2739050c110)) (.leaf 0x2a075edd7a5))
      (.fork (.leaf 0x9144dd1) (.leaf 0x2b96ae32b7b48489a4))) (.fork (.fork (.fork
      (.leaf 0x137f2c44a5f) (.leaf 0xf413438c57)) (.leaf 0xef23ba0ede3b50ba7)) (.fork
      (.leaf 0x1bd547f51a3) (.leaf 0x13594850e863510a49050c11002dc0a30264085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x434d0cf) (.leaf 0x3a049ad)) (.leaf 0x273d5965629)) (.fork
      (.fork (.leaf 0x130735bcd31) (.leaf 0x2cea48710c83d8c161)) (.leaf 0x53d4145))) (.fork (.fork
      (.fork (.leaf 0x17c126d4913) (.leaf 0x138947dca2a2308142)) (.leaf 0xb956b87)) (.fork
      (.leaf 0x7ffd08b) (.leaf 0x14ca371cd3b)))) (.fork (.fork (.fork (.fork (.leaf 0x383c163)
      (.leaf 0x2c84142)) (.leaf 0x2b8b6aada83)) (.fork (.leaf 0x6f1ced3) (.leaf 0x4e1d0022988085)))
      (.fork (.fork (.fork (.leaf 0x3824ca1) (.leaf 0x2cf4a80e72447ed1f63fc8f6337e8dbe36f0d22))
      (.leaf 0xb92ace2ade90c9)) (.fork (.leaf 0x1a6d4d95301) (.leaf 0x4dcc0a30264085)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3714dc3) (.leaf 0x647c91c)) (.leaf 0x53cd4e9))
      (.fork (.fork (.leaf 0x2a193244c6b) (.leaf 0x275b59996344db0f6229a4085))
      (.leaf 0x2e5db945aa86a997e65f652264888f563d48b1d24b4143))) (.fork (.fork (.fork
      (.leaf 0x42748e1) (.leaf 0x272d48511f6436d0c83d8cf44238412f)) (.leaf 0xa8069f7)) (.fork
      (.leaf 0x5d9d021) (.leaf
      (words [0x3124888c9050c12f, 0xbfc2fd8bdb293ca, 0x750023ff0f5836f, 0xe48510a042310884,
      0x7c45f097a45e4137, 0x273a9ce1]))))) (.fork (.fork (.fork (.fork (.leaf 0xa7ee9f7)
      (.leaf 0x1a9126d4918)) (.leaf 0x2a25651590f)) (.fork (.leaf 0x3d5ce87)
      (.leaf 0x2cf759795be53bd4e551a94564c110253560bf0299ca5f26d4915))) (.fork (.fork (.fork
      (.leaf 0x6944ad9) (.leaf 0x29f44284c57)) (.leaf 0xa8ba8c69d78f71)) (.fork (.leaf 0xb3dd219)
      (.leaf 0x135b47dd0a2423d00134c8bca298c125))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53dd4f3) (.leaf 0xb97d226)) (.leaf 0x2cf359c564f)) (.fork (.fork
      (.leaf 0x167b383cd47) (.leaf 0x47ccdbb04bc084)) (.leaf
      (words [0xbf3148ba726b012f, 0x8ff23d8cf553a00d, 0x83d09f423d010401, 0x2a2427409cf538b4,
      0xe5dae229faa2da89, 0xb99e])))) (.fork (.fork (.fork (.leaf 0xae4499f) (.leaf 0x2ce7a80d1f6))
      (.leaf 0x575146c4c10929)) (.fork (.leaf 0xb3d50d3) (.leaf
      (words [0x43049c0f502dc099, 0xa4f28c492224701, 0xa04c682fa0bca2c3, 0xe4dd12fe48512053,
      0x90e5f09644530537, 0x273a9cba7246461]))))) (.fork (.fork (.fork (.fork (.leaf 0x17c3050c0a3)
      (.leaf 0xf623a00ba62c6c8e1)) (.leaf 0xa846741)) (.fork (.leaf 0x2ce33d8cf49) (.leaf
      (words [0x3a3238b1c26889a0, 0x10094018ff33d20d, 0xe192284891222484, 0xeb95165653f54e04,
      0x2e5])))) (.fork (.fork (.fork (.leaf 0x13a93284bc5) (.leaf 0x47d8ff32978084))
      (.leaf 0x121e3d38b1626b8139)) (.fork (.leaf 0x4e0d375) (.leaf 0x3d10b0b269012f))))))

/-- A part of `db7_16`. -/
def db7_16_55 : Bank ℕ :=
  .fork db7_16_53 db7_16_54

/-- A part of `db7_16`. -/
def db7_16_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ab) (.leaf 0x923))
      (.leaf 0x17c753e5457)) (.fork (.fork (.leaf 0x1797315cbe5) (.leaf 0x9cb520e427cff2))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8ba7fd21b))) (.fork (.fork (.fork (.leaf 0x21b905840e9)
      (.leaf 0x11f73748dbb34b8d0e)) (.leaf 0x2e4f9d2e739)) (.fork (.leaf 0x135b423d003) (.leaf
      (words [0xbb28ac8c904bc111, 0x8f443a04d402f28b, 0x8f162848a11f6428, 0x9ce165a59396465,
      0xa0ca82a9fea2928a, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x17e65f917e25f817de)
      (.leaf 0x58d51fa)) (.leaf 0x275d5f9d795)) (.fork (.fork (.leaf 0x1aa137e4d63)
      (.leaf 0x289ca26688d9cd162a47d8f4c3830e0a3438ca42ff0ba62c40a3526a0110))
      (.leaf 0xb97672d423cff93d50f4926d89ac))) (.fork (.fork (.fork (.leaf 0x437ca4f)
      (.leaf 0x1513530d0de3838c57)) (.leaf 0x69f99165eb920e3cf8b09)) (.fork (.leaf 0x644d20b)
      (.leaf
      (words [0x4304bc11002dc099, 0xa71293c92223801, 0xd58e813538bdc2c5, 0xf48511fb42210133,
      0x7c25f017ab5e7563, 0x1a775f19])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40a90284099024) (.leaf 0x29f4a23273e9cf0f553d10f3e)) (.leaf 0x1a97597d5d3)) (.fork
      (.fork (.leaf 0x437ce0d) (.leaf 0x69b1a623fc8bfc04400b7028c085)) (.leaf 0x6ad9ab46ac9ab0)))
      (.fork (.fork (.fork (.leaf 0x59549ad) (.leaf 0x423c14304bc084)) (.leaf 0x2e65a8b6a11))
      (.fork (.leaf 0x6a0d035) (.leaf 0x2a0a9ce9a925f092284829205428102a3fccf5536f0a4f26dc143))))
      (.fork (.fork (.fork (.fork (.leaf 0x29b4091) (.leaf 0x28a948a51fa)) (.leaf 0x2a056a35a79))
      (.fork (.leaf 0x6454f3f) (.leaf 0xb3dc161))) (.fork (.fork (.fork (.leaf 0xb3b4b11)
      (.leaf 0x59994c24ea93a04e591f63d78a70)) (.leaf 0x9cea7309c9908b36e0c50)) (.fork
      (.leaf 0x17d14e652f1) (.leaf 0x58fd1f14284d443198113)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x34ecd39) (.leaf 0x63ec113)) (.leaf 0x539d4dd)) (.fork (.fork
      (.leaf 0x275b329cc57) (.leaf 0x3fc8f633d10e80)) (.leaf 0x2e67b976e51b3fe7339cb8c992eb49aa)))
      (.fork (.fork (.fork (.leaf 0x25748d3) (.leaf 0x274837e0df636f0a35)) (.leaf 0x2cf7a31689f))
      (.fork (.leaf 0x593d011) (.leaf
      (words [0xc9050c12f02dc099, 0x8bac293c92224708, 0x370f633a04ca62fe, 0xe4db1358482d0de4,
      0x79058f14fe535937, 0xfa9f69cba7265e91, 0x2a17a7]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa24688d) (.leaf 0x59094da4dc91f7)) (.leaf 0x28936455909)) (.fork (.leaf 0xb92cdf5)
      (.leaf 0xb976cfa6a250dd40d4f743dc8f4b2c40163))) (.fork (.fork (.fork (.leaf 0x5ef4b15)
      (.leaf 0x343cc57)) (.leaf 0xa7d288c9c90f43)) (.fork (.leaf 0xa8bd209)
      (.leaf 0x1a9464b165856f52143d50e813538bde2c74a76293c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x5165453) (.leaf 0x121447d908f3738a3b28c49b7)) (.leaf 0x2b8d59c5645)) (.fork
      (.fork (.leaf 0x16353714d43) (.leaf 0x47ccdbb350c084)) (.leaf 0xb992e5db9412282c789b6)))
      (.fork (.fork (.fork (.leaf 0xa2949b5) (.leaf 0x1a8548a52243d10a34268812f))
      (.leaf 0xa7629b0a62)) (.fork (.leaf 0x2a1f433d09d) (.leaf 0x163258a109d4044a49)))) (.fork
      (.fork (.fork (.fork (.leaf 0x164704bc099) (.leaf 0x1a7d04bc0b6)) (.leaf 0xa28673d)) (.fork
      (.leaf 0x3d64f45) (.leaf 0x6a5938e4e31226405cbdb2c74a7726e0918))) (.fork (.fork (.fork
      (.leaf 0x13693174bcb) (.leaf 0xa7d50a0)) (.leaf 0xb992e5ab9412232c789b6)) (.fork
      (.leaf 0x29f74ddd36d) (.leaf
      (words [0xac26909a20294099, 0x8bdc29c4a4e26d89, 0x1a0c542ff0bf82fd, 0x407cff83d98dfa3,
      0x21c48151f740c903, 0x6164a591162b5725, 0xadeaa196a9d65e59, 0xb92ab8e])))))))

/-- A part of `db7_16`. -/
def db7_16_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdb) (.leaf 0x5251492524148e))
      (.leaf 0x2733539d4c7)) (.fork (.fork (.leaf 0x6a1cbfd) (.leaf 0x2ceab38a7364860f633d209a8))
      (.leaf 0x2e67b976e51b3fecf52c509ac))) (.fork (.fork (.fork (.leaf 0x2b85056412f)
      (.leaf 0xa8628b09d20f62)) (.leaf 0xa25e895)) (.fork (.leaf 0x14db428d009)
      (.leaf 0xa82aa08a7d965a591962b47e91f7428d01734c0c542e9ca71298c0c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6a85a9d) (.leaf 0x28ba9d551f6)) (.leaf 0x5f157b7)) (.fork
      (.leaf 0x275b382cdbb) (.leaf 0xb97672d423c9a8))) (.fork (.fork (.fork (.leaf 0x14e52c34a69)
      (.leaf 0x9c917ba4e091f7423908c40c4ff23d20f433d00b1b26e0111)) (.leaf 0x97224608be2190)) (.fork
      (.leaf 0x273948951f7) (.leaf 0x106))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x487921c4869218) (.leaf 0x1a6663f91f6423c9ad)) (.leaf 0x28a7597d639)) (.fork (.fork
      (.leaf 0x4e34d2f) (.leaf 0x13af)) (.leaf 0x10164008ff83a188e7))) (.fork (.fork (.fork
      (.leaf 0x1a7d268492d) (.leaf 0x2e50b3de9fb48951fb2c70a5f)) (.leaf 0xae56b85)) (.fork
      (.leaf 0x9cdd08d) (.leaf 0x163f47d91f447c90a3423908b405100a3ffcff3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x13090304085) (.leaf 0x4e0c084)) (.leaf 0x2cfb6acda8b)) (.fork
      (.leaf 0x9cbcf4b) (.leaf 0xb966cf79d6d92e647191a409cd5a2fc8922))) (.fork (.fork (.fork
      (.leaf 0x405cbdd) (.leaf
      (words [0xc636f0b2026909a1, 0x8f4c3a04dd23740d, 0x23108a40590023fc, 0x448511fa47d90de4,
      0x7369c917ba5eb122, 0xa80a]))) (.leaf 0xf723da0f5e)) (.fork (.leaf 0x4d8d359)
      (.leaf 0x65017d84e85301)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b5ced3)
      (.leaf 0x2a03539d1fa43749ad)) (.leaf 0x2e65545d4f7)) (.fork (.fork (.leaf 0xb92cc93)
      (.leaf 0x6a5d4f724a4085)) (.leaf
      (words [0xce3454c9a3178ba6, 0x4f773d20f3e3a04d, 0x91121447f90d1425, 0xba29a89ea27164e5,
      0xb99ee5ab3ca8b])))) (.fork (.fork (.fork (.leaf 0x4dec9a3) (.leaf 0x11f626dc8e1))
      (.leaf 0x2b95a8b69fb)) (.fork (.leaf 0x17cf432d021)
      (.leaf 0x2a08a81a9fe9ce272e48a121447f91f73a0412f)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae0eb7f) (.leaf 0x7ae412e)) (.leaf 0x2cf7653d925)) (.fork (.leaf 0x4e5cf5f)
      (.leaf 0x2cf758d120442210012988111))) (.fork (.fork (.fork (.leaf 0x9c94b09)
      (.leaf 0x135948a121848511fb3d58f413a04d2e2920a2a26a01430440085))
      (.leaf 0x4e393844de8fff34c0bc8)) (.fork (.leaf 0x53c5389)
      (.leaf 0x18fa58a15bd4d60bbb053411102e40a3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x590563d) (.leaf 0x29cc084)) (.leaf 0x2e6759ed659)) (.fork (.fork (.leaf 0x5f04d4f)
      (.leaf 0x12f9)) (.leaf 0x2e67b97672d9c9908f))) (.fork (.fork (.fork (.leaf 0xbcb297ca31)
      (.leaf 0x29ff48a0f4036e0d6f2e98a2a24cc8c2)) (.leaf 0x59394e64df89ad)) (.fork
      (.leaf 0x4dd5211) (.leaf
      (words [0x4f26b091902dc0af, 0xdd33158b202c30a, 0x4351f142790343d3, 0x6a7da7409cfa73c6,
      0x2a0]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a55041c0b9) (.leaf 0x11f7323cbc528ac084))
      (.leaf 0x2b7b9d2672d)) (.fork (.leaf 0x2e593da4f55) (.leaf 0xca23260c8e))) (.fork (.fork
      (.fork (.leaf 0x1513328cbd1) (.leaf 0x29f448551fa47d8ff2)) (.leaf 0x2b95ae1ab7ca235212))
      (.fork (.leaf 0x4e25387) (.leaf 0xffe3ff0bc9))))))

/-- A part of `db7_16`. -/
def db7_16_58 : Bank ℕ :=
  .fork db7_16_56 db7_16_57

/-- A part of `db7_16`. -/
def db7_16_59 : Bank ℕ :=
  .fork db7_16_55 db7_16_58

/-- A part of `db7_16`. -/
def db7_16_60 : Bank ℕ :=
  .fork db7_16_52 db7_16_59

/-- A part of `db7_16`. -/
def db7_16_61 : Bank ℕ :=
  .fork db7_16_45 db7_16_60

/-- A part of `db7_16`. -/
def db7_16_62 : Bank ℕ :=
  .fork db7_16_30 db7_16_61

/-- A part of `db7_16`. -/
def db7_16_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098)
      (.leaf 0x1aa24e6d0ca3d88d2f3288bf22fa0a63247414d)) (.leaf 0x2ce34e6d385)) (.fork (.fork
      (.leaf 0x15cb2fbcbdf) (.leaf 0x2cfeb3b121543490c93288c8e)) (.leaf
      (words [0xa042790983db09a4, 0xa896a25675e47d90, 0x88aa18a8229fea2d, 0xfb3d6ce9ae56b8ba,
      0xb99ee5db946cf])))) (.fork (.fork (.fork (.leaf 0x1a7d04c40b7)
      (.leaf 0xa7d12053d0cc6a2e9812f)) (.leaf 0x2b8d9d56729)) (.fork (.leaf 0x2e5f3ddcf55)
      (.leaf 0x2cf659f566f599d65e596165443710da3fccf66383cd443288bdc2f68099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x593564b) (.leaf 0x590c084)) (.leaf 0x2e6759ed661)) (.fork (.fork
      (.leaf 0x17d137e4d4f) (.leaf 0x12f0)) (.leaf 0xb97672748a508f))) (.fork (.fork (.fork
      (.leaf 0x2fc4a31) (.leaf 0x69b11fb3538d23)) (.leaf 0x59714f44e312243d509b5)) (.fork
      (.leaf 0x4e25225) (.leaf 0x190d4df936c4d612fe48511fa3a18a4f04400f503340b702bc099))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3bd4ef3) (.leaf 0x2733539c9ad)) (.leaf 0x57555c1))
      (.fork (.fork (.leaf 0xb97cca5)
      (.leaf 0xa2da75b9cbd9365f697d05ea91f343450953fc8e8137e8c922920085)) (.leaf 0x9ac26a89a8)))
      (.fork (.fork (.fork (.leaf 0x4e1c9ad) (.leaf 0x11f64374ff33d88085)) (.leaf 0xa8369ff))
      (.fork (.leaf 0x62c5025) (.leaf
      (words [0x2f04940f5028c099, 0xcb202998a4826e01, 0x7dcf763d60e802e9, 0xd53093884df92284,
      0x93663e565858a14f, 0x2e4a6981]))))) (.fork (.fork (.fork (.fork (.leaf 0xae2eb87)
      (.leaf 0x3bd0ed63a04ba7)) (.leaf 0x2e636525929)) (.fork (.leaf 0x145f)
      (.leaf 0xb3deb8a48a4e02))) (.fork (.fork (.fork (.leaf 0x9cbcb17)
      (.leaf 0x11f63fc8a662924085)) (.leaf 0x4e413864df100334c8bca)) (.fork (.leaf 0x57052f1)
      (.leaf 0x59992153dc0f632f70a72230c0a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f9cbe5) (.leaf 0x255093623988c3)) (.leaf 0x273b53c54c3)) (.fork (.fork
      (.leaf 0x1a9f323cbf9) (.leaf 0xff23d8cf553d109a3))
      (.leaf 0xae5ab8ca232724484920b43290c83fe4f633d58f4c))) (.fork (.fork (.fork (.leaf 0x50c139)
      (.leaf 0xa86a8b29d24f5f)) (.leaf 0xa286895)) (.fork (.leaf 0x539d009) (.leaf
      (words [0x153248c8c2c4014d, 0xce0e3820df6348cd, 0x23902a3fe4f553a1, 0x648510ca431109e4,
      0xb7ca8bea0ca82922, 0xb982e4cae42]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ab66ad1ab26ac1aae) (.leaf 0x37e4d22)) (.leaf 0x2ce35f4d7bb)) (.fork
      (.leaf 0xa25cdc7) (.leaf 0x2e5db3cab884e212134344ff33da0e013518d4026909a0))) (.fork (.fork
      (.fork (.leaf 0x14f32c6ca67) (.leaf 0x120547dd0ca428909e4230e80)) (.leaf 0x1240468110))
      (.fork (.leaf 0x9d0d1f7) (.leaf 0xc43))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x48a5223) (.leaf 0x162a481d1f702d8084)) (.leaf 0x28bb59cd639)) (.fork (.fork
      (.leaf 0x139b37ecd2f) (.leaf
      (words [0xd22c74a5f267c084, 0xcf5c3d58d3a34c8b, 0xdf1302489900a3ff, 0xe5e7163c4e653824,
      0x920646991864517c, 0x2ce39d6da966a39]))) (.leaf 0x167454313a4))) (.fork (.fork (.fork
      (.leaf 0x1a8726ac92d) (.leaf 0x2cf7ae228a8a24d095)) (.leaf 0xb92ece7)) (.fork
      (.leaf 0x9d0508d) (.leaf 0x2a0848151f73d10f423a04dbc36e8c5426b014304bc111)))) (.fork (.fork
      (.fork (.fork (.leaf 0x133903d4085) (.leaf 0x13912c74085)) (.leaf 0x2e516a85a99)) (.fork
      (.leaf 0x9ce4f59) (.leaf
      (words [0x292f70a7724b48e0, 0x14f042750893510d, 0x43165e596164a591, 0x66a41a8269f190e6,
      0x2cf7a8b1a9])))) (.fork (.fork (.fork (.leaf 0x40ccbfd) (.leaf 0x11f63fc8f6336fc085))
      (.leaf 0x43790d44328ff929388e6)) (.fork (.leaf 0x272d4ded35d)
      (.leaf 0x599d36c4d611f042890a03d8ca7129248e70494111))))))

/-- A part of `db7_16`. -/
def db7_16_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b5) (.leaf 0xd5b))
      (.leaf 0x519d45d)) (.fork (.fork (.leaf 0x17a7319cbe5) (.leaf 0x29f448a122647d90a24270ff2))
      (.leaf
      (words [0x96483d20a4814ca6, 0x29fea7ea9f4a2ea8, 0xe0aa24a832a02a80, 0x1b3d6ce9ae56b8ba,
      0x2e67b976e5])))) (.fork (.fork (.fork (.leaf 0x231f05840f5)
      (.leaf 0xb972e5ab962e52b3dace243690c84318ff33d8cf423248c8c268c8e1)) (.leaf 0x2e519d2e73f))
      (.fork (.leaf 0x136d4274ffd) (.leaf 0xa7fa9f4a231228485120b4230f583d08e812c80143)))) (.fork
      (.fork (.fork (.fork (.leaf 0x63fd8f9) (.leaf 0x644d1f6)) (.leaf 0x28935eb579d)) (.fork
      (.fork (.leaf 0x1ab3382cd61) (.leaf 0xa2ce88d9cfe73747d8df8)) (.leaf 0x2e5d9cb508f3fe4f49)))
      (.fork (.fork (.fork (.leaf 0x489cb21) (.leaf 0x3d04d0e315ca4828d09b5))
      (.leaf 0x6a299225ee921a3d28b11)) (.fork (.leaf 0x647d219)
      (.leaf 0xa28579d56f51fb4058d4e29d8099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40d5031) (.leaf 0x519d4585158a67)) (.leaf 0x1a9f59ad5d5)) (.fork (.fork
      (.leaf 0x3594d29) (.leaf 0x9c90ff2348c085)) (.leaf 0x8bfa2fc8bea2f8))) (.fork (.fork (.fork
      (.leaf 0x597c9b9) (.leaf
      (words [0x4c3d2cd622fe89a9, 0x1384487108f40d0f, 0xa19a6669815d553b, 0x69cb5a966a39a886,
      0xcf6a8b68bb9d3e73, 0xb3ea]))) (.leaf 0xb38eb83)) (.fork (.leaf 0x6a65033) (.leaf
      (words [0xac26909a22384143, 0xc64293ca3526c89, 0xd58e8737e8dce373, 0x7427d02a3fe4f633,
      0x72e9c9122847e91f, 0x2a89c9cea7389cda, 0xa8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2f54091) (.leaf 0x13792c34085)) (.leaf 0x2a0f6a65a79)) (.fork (.leaf 0x647cf4d)
      (.leaf 0x6a399265ef8b11))) (.fork (.fork (.fork (.leaf 0xb934b1b) (.leaf 0x9d253aa3d888cd))
      (.leaf 0xa29a89ca2490933718c5e)) (.fork (.leaf 0x4bfd2f5) (.leaf 0x3748dc336f8d15))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x351cd45) (.leaf 0x80a9bf2))
      (.leaf 0x539d4e5)) (.fork (.fork (.leaf 0xa25cc5f) (.leaf 0x9ce0ff23d8c143))
      (.leaf 0x2e67b976e51b3fe8969ce272e9c9121526c89aa))) (.fork (.fork (.fork (.leaf 0x26e48d3)
      (.leaf 0x138848510023ff0bdb2920a2a269012f)) (.leaf 0x2e5ba2de8a1)) (.fork (.leaf 0x5965011)
      (.leaf
      (words [0xa8269012f0444085, 0xcbc42998a3126b09, 0xd50f443158bca2f1, 0x847d90023ff0f563,
      0xb82adf2b7a4e2921, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x289ea27289aa262896)
      (.leaf 0x5f640a2)) (.leaf 0x28a764bd909)) (.fork (.leaf 0xb964e01)
      (.leaf 0x2e64b97674b9cd272a6aa522848910893d9cdbc2ff0bfa2c789b6))) (.fork (.fork (.fork
      (.leaf 0x5f1cb21) (.leaf 0x11f63a00c57)) (.leaf 0xa80a89a9cc8f4b2c489aa)) (.fork
      (.leaf 0xaded20f) (.leaf 0xa7fd21c486d1fa))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x51ad467) (.leaf 0x11f6423ca3b28c49b7)) (.leaf 0x2b9559e5645)) (.fork (.fork
      (.leaf 0x163f374cd47) (.leaf 0x47cd02836ecd582fc0b112474084))
      (.leaf 0x2e67b93673b4e211fa423cff93dc8f632c749b7230c145))) (.fork (.fork (.fork
      (.leaf 0xa7d49a3) (.leaf 0x48a52243d10a34268812f)) (.leaf 0x3500d3634b0d2234388cd)) (.fork
      (.leaf 0x2a2f436d0a3) (.leaf 0x4dd93624d6121447dcf443d08c6a31a0c5e3150bca268c12f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x165b050c099) (.leaf 0x643c124)) (.leaf 0xa2de74f)) (.fork
      (.leaf 0x2b833d8cf41) (.leaf 0x10172f6ca77))) (.fork (.fork (.fork (.leaf 0x137131a4bcb)
      (.leaf 0xb939a966a41a8e6a31a824d9121547d90173fccf562c18a482308084)) (.leaf 0xb97ae54b929227))
      (.fork (.leaf 0x29fd4ded371) (.leaf 0x11f73150bf82fd8bc1))))))

/-- A part of `db7_16`. -/
def db7_16_65 : Bank ℕ :=
  .fork db7_16_63 db7_16_64

/-- A part of `db7_16`. -/
def db7_16_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464913) (.leaf 0x264085))
      (.leaf 0x59154dd)) (.fork (.fork (.leaf 0x596cbd9) (.leaf 0x47dcc5428ac085)) (.leaf
      (words [0x3440a9016403014d, 0x921248190ca43210, 0x8229fea25a7389cb, 0x6ae56b8bae0aa2ea,
      0xb976b9])))) (.fork (.fork (.fork (.leaf 0x1d6b05340cd) (.leaf 0x10dd3d8c161))
      (.leaf 0x2ceb9d26735)) (.fork (.leaf 0x404cfff) (.leaf
      (words [0x202c30a6726d88e7, 0x8dbc3238c5e3150b, 0xfccf733cfcdf6371, 0x64db9225487120a3,
      0x8a89ca966158a14f, 0x2e5ab3fecf2ae16]))))) (.fork (.fork (.fork (.fork (.leaf 0x5e8579d)
      (.leaf 0x25248c2)) (.leaf 0x20075e4d765)) (.fork (.fork (.leaf 0x6944d63) (.leaf
      (words [0xa22f28b1e2c309a8, 0x8dfa34c0d2e3488c, 0xd58f543d30f443cf, 0x847ed1f6431cf5f3,
      0x7cd5ec13904e2937, 0x4e88c9cfa7385f65, 0xa8128b6a29a8a0a2, 0x96a85ea0ea82aa08,
      0xb98ae60b94ab]))) (.leaf 0x2e5da231229423c9a3))) (.fork (.fork (.fork (.leaf 0x3d34b15)
      (.leaf 0x29ff4e349a3)) (.leaf 0x4bf12f24ba0a61)) (.fork (.leaf 0x5925211)
      (.leaf 0x11f2432908b404d0003a1ca6304400b7028c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dacf69) (.leaf 0x2a104d6121447c109f3ff4ff93d54f4536e8c5229709b82684111))
      (.leaf 0x192d59855cb)) (.fork (.fork (.leaf 0x4004d31)
      (.leaf 0xa8328939ce10de3fc8f413488b0d)) (.leaf 0x57015be56f15ba))) (.fork (.fork (.fork
      (.leaf 0x53c49b5) (.leaf 0xe0c38288cd)) (.leaf 0x2e51a856a09)) (.fork (.leaf 0x683d031)
      (.leaf 0x5e917905d4974847d8a48248814504bc12504440f503040b70264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb94ee4f) (.leaf 0x5784084)) (.leaf 0x28936a0da6f)) (.fork (.leaf 0x5994f5d)
      (.leaf 0xb3deb80adfd2254314a7726888e7))) (.fork (.fork (.fork (.leaf 0xa824b21)
      (.leaf 0xb96ea0ea2da7553d60f562c789b6)) (.leaf 0x64a992064590273550bec)) (.fork
      (.leaf 0x17954d752f1)
      (.leaf 0xa31567b535535d48511fb43710a040590144000f713a04a7729749ac0440099)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3244c8f) (.leaf 0x804c127)) (.leaf 0x28c5545d4cf))
      (.fork (.fork (.leaf 0x9714c4d)
      (.leaf 0x9cea738591522947dd02040490023fc8df636e0c8e2f28b0c29208e1))
      (.leaf 0x2e52b3a90c732489a5))) (.fork (.fork (.fork (.leaf 0xbed24748c3)
      (.leaf 0x2b7b9d2272b)) (.leaf 0xa2a6897)) (.fork (.leaf 0x584d011)
      (.leaf 0xe812e9ca77293ca31)))) (.fork (.fork (.fork (.fork (.leaf 0x9cb6729)
      (.leaf 0x3d48f483cf8e803438ba6)) (.leaf 0x63658d3)) (.fork (.leaf 0x2a23380cdd3)
      (.leaf 0x4850b0c268c12f))) (.fork (.fork (.fork (.leaf 0x16572c4ca77)
      (.leaf 0x289369b1a6a5ec97a0597d65753754d04c0921240c4f423588bfa2c1c929))
      (.leaf 0x643990463e891e)) (.fork (.leaf 0x29f5484520b)
      (.leaf 0x2a08a28108f3d30e8126d89ac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e15381)
      (.leaf 0xb99675447dc9ad)) (.leaf 0x2a2f59f5641)) (.fork (.fork (.leaf 0x53d4d39)
      (.leaf 0x5f6179c47c0f6736e0d2231a0be5230c084)) (.leaf 0x4338f6637f8c96))) (.fork (.fork
      (.fork (.leaf 0x9c949a5) (.leaf 0x69fcd62358012f)) (.leaf 0xb956e4b)) (.fork
      (.leaf 0x28b3432d095)
      (.leaf 0x28969cb9a92698d8f948510923d34e812eb4a4826b091c238012f02dc0af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14d7049c091) (.leaf 0x29f504bc124)) (.leaf 0x29ff80ae019)) (.fork
      (.leaf 0xa2f4f6b) (.leaf 0x10173ddcba729dc111))) (.fork (.fork (.fork (.leaf 0x326cbc1)
      (.leaf
      (words [0x662924a3423080b7, 0x8d603438ca43288c, 0xd58f4c3d10e0c36f, 0x448491f6428cf673,
      0xb8ea87d226487121, 0x2e64ae52]))) (.leaf 0xa8b2a22a861205)) (.fork (.leaf 0x275d4eb535d)
      (.leaf 0xa86674b599d63c58ad36c4d611f0428cf6205341110264085))))))

/-- A part of `db7_16`. -/
def db7_16_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c80b1e2c70b1a) (.leaf 0x1944650993e))
      (.leaf 0x1a9353c546b)) (.fork (.fork (.leaf 0x64a4bf1) (.leaf 0x13752c30085))
      (.leaf 0x2e67b976e51b3fecf5b3a6b959cb8f4c))) (.fork (.fork (.fork (.leaf 0x288d04bc11d)
      (.leaf 0x14e7)) (.leaf 0xa7de88f)) (.fork (.leaf 0x13a3434d001)
      (.leaf 0x274b4d693584081002374cd4a3454ca32eb48d30534125028c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6995a61) (.leaf 0x383ca34)) (.leaf 0x2a0d5f257ab)) (.fork (.leaf 0x97bce0f)
      (.leaf
      (words [0x423838e0c26888e1, 0xd0973ddcf5f3d20f, 0xcb96444e091f7436, 0x4a25a88c9cd27329,
      0x2e66ae5ab9])))) (.fork (.fork (.fork (.leaf 0x13892c84a5d) (.leaf 0x43650d23d8ce803438c8e))
      (.leaf 0x15f457a95e05758bdd)) (.fork (.leaf 0x272548451f1)
      (.leaf 0x21666f19496485011003d40cd02dc0a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x43750db) (.leaf
      (words [0x344058f633d109ad, 0x921247dd0d242310, 0xcc94ff53e54c3489, 0xc9d6e74f9cf273a9,
      0xe4cb3cab7ca2ee89, 0x2]))) (.leaf 0x273f598562d)) (.fork (.fork (.leaf 0x135936e4d2d) (.leaf
      (words [0xc636f0ca42e98084, 0x90c83dccf633808d, 0xaa567948710db432, 0xfb3cab8cae2ab866,
      0x2e5ab956cf]))) (.leaf 0x5f640a5))) (.fork (.fork (.fork (.leaf 0x17c926d4919)
      (.leaf 0x13a94db51f643710da428109e3ff4f6237488cd)) (.leaf 0xb976b8d)) (.fork
      (.leaf 0x85ed0a3) (.leaf
      (words [0x22050c12504440c1, 0xd08a3fccba7293c9, 0xdf93744db1358482, 0x5f097a45e4163c4,
      0x289]))))) (.fork (.fork (.fork (.fork (.leaf 0x3d3c13b) (.leaf 0x16590508084))
      (.leaf 0x2b976adda81)) (.fork (.leaf 0x1be93d14ed7) (.leaf 0x2cf72998a63))) (.fork (.fork
      (.fork (.leaf 0x2fccbad) (.leaf 0x11fb47d8f633838dfa36ecd223298ca43248c902f70ba7))
      (.leaf 0xb962cf0ae210d13800c98)) (.fork (.leaf 0x1a8f4e1d301)
      (.leaf 0xa88aa186a798fa5e493aa4dccf772988a5e04940a5)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x374cdcd) (.leaf 0x190e5e411f0422502f24488e1)) (.leaf 0x2ce9540d4ed)) (.fork
      (.fork (.leaf 0x2a2f328cc6b) (.leaf 0x2e64b942b8ca2a672f48a10d13fc8b1e))
      (.leaf 0x2e67b962e512c709b4))) (.fork (.fork (.fork (.leaf 0x4694935)
      (.leaf 0x2e54b38ab849cb5226485121248391f643710c83d60f563d108e1)) (.leaf 0xa83e9f5)) (.fork
      (.leaf 0x1797423d01d) (.leaf
      (words [0x1103340b7028c099, 0x8c2058414304bc1, 0xa04bbb2eb4a4f247, 0xc4df936c4d611f63,
      0x9fea7d990e5e9163, 0xa82a]))))) (.fork (.fork (.fork (.fork (.leaf 0xa816a01)
      (.leaf 0xf723d9cf5e)) (.leaf 0x6495915)) (.fork (.leaf 0x10db3ddce87)
      (.leaf 0xb3de7294220bc1))) (.fork (.fork (.fork (.leaf 0x69f4b09) (.leaf 0x47c1013315c084))
      (.leaf 0x26c89a826788e123308c2)) (.fork (.leaf 0xb945227)
      (.leaf 0xa861a7756f54c247f91f7427d08f40510022f28a72238414d04440b9028c085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x540d4ff) (.leaf 0x268085)) (.leaf 0x2cff59e564f)) (.fork (.fork
      (.leaf 0x5e2cd4f) (.leaf 0x11f304b8084)) (.leaf 0x2e67b9767549cf508f3d8cc5326dc145))) (.fork
      (.fork (.fork (.leaf 0xb39c9ab) (.leaf 0x14e8402900634d8bce2c6cb07))
      (.leaf 0x58a14c04d611f0)) (.fork (.leaf 0xb3fd0dd)
      (.leaf 0x162e4d611fb4058dd23510bde29d8099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17e3058c0a5) (.leaf 0x69917a648191f704900b7)) (.leaf 0x9cd6725)) (.fork
      (.leaf 0x2ce93d8cf4d) (.leaf 0x2ced3da4b10))) (.fork (.fork (.fork (.leaf 0x13af328cbcb)
      (.leaf 0x121540d4918)) (.leaf 0x4ba0917)) (.fork (.leaf 0x4e2d375)
      (.leaf 0xadedaa648910c93d10b1e29240a5))))))

/-- A part of `db7_16`. -/
def db7_16_68 : Bank ℕ :=
  .fork db7_16_66 db7_16_67

/-- A part of `db7_16`. -/
def db7_16_69 : Bank ℕ :=
  .fork db7_16_65 db7_16_68

/-- A part of `db7_16`. -/
def db7_16_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x49c125)
      (.leaf 0x4eacf583828bc729c4a632938143)) (.leaf 0x2e5d4e85389)) (.fork (.fork
      (.leaf 0x16393174bdf) (.leaf 0x1215427d0204058df636f0c8e3190b2029209b723308c2)) (.leaf
      (words [0x1c484920a47f8f74, 0xa7409cf272a9c912, 0xe56b8bae0ea2c9d7, 0x6b946cffb3d6ce9a,
      0xb99ee5])))) (.fork (.fork (.fork (.leaf 0x35c0c3) (.leaf 0x1a6448191f704900a2))
      (.leaf 0x9ce672f)) (.fork (.leaf 0x11f14224ff3) (.leaf 0x405cf663d78a77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x167459c967059b966c) (.leaf 0x423c110)) (.leaf 0x69b579d)) (.fork
      (.fork (.leaf 0x1909371cd59) (.leaf 0xb3f2898a25a73547d8b14))
      (.leaf 0x2e5db3baa059d4a73648a50963da8f4c3808c5e))) (.fork (.fork (.fork (.leaf 0xd4729cca3b)
      (.leaf 0x179d47ec084)) (.leaf 0x92c2488918)) (.fork (.leaf 0x539d219)
      (.leaf 0x29fe593164a59194d552d14964284d463510b0d29dca69))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d3cf4d) (.leaf 0x14db4df8f4126b49a1)) (.leaf 0x18ff58ad5cb)) (.fork (.fork
      (.leaf 0x3bf4d15) (.leaf 0x2a06a2851f63fc8f572c349a8)) (.leaf 0x4c113024c012fe))) (.fork
      (.fork (.fork (.leaf 0x524c953) (.leaf 0x69d14c24d691f647c8ff33d88084))
      (.leaf 0x2cefa87ea01)) (.fork (.leaf 0x647d025)
      (.leaf 0xa8229fea2327385e9179048a11f63fc8f422e9ca48248811103340b7)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb3aece9) (.leaf 0x255093623848c3)) (.leaf 0x27336a2da63)) (.fork
      (.leaf 0x545cf77) (.leaf 0x2cf7ae028bb9cb521047ed1f32c289a2))) (.fork (.fork (.fork
      (.leaf 0xa284b1b) (.leaf 0x2a0b428c9b4)) (.leaf 0x596164e5911015)) (.fork (.leaf 0x593d37f)
      (.leaf 0x9d4d94064f98fd)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x315cc55)
      (.leaf 0x5dc40a3)) (.leaf 0x289353754cb)) (.fork (.fork (.leaf 0x74e4c5b)
      (.leaf 0x48a10963fc8f633d58f543a04143)) (.leaf 0xb3ce8b6a2d289d))) (.fork (.fork (.fork
      (.leaf 0x55c14d) (.leaf 0x2e63a8b2a11)) (.leaf 0x2b8ba2ee893)) (.fork (.leaf 0x1515437500b)
      (.leaf
      (words [0x2f04440b7028c099, 0xc91c2324161050c1, 0x454bfa2fa0bca293, 0xc4d611f63a04d623,
      0x90e5e9163c4df936, 0x29fea7d9]))))) (.fork (.fork (.fork (.fork (.leaf 0x80d6033)
      (.leaf 0x3d34e80)) (.leaf 0x5f8d7cf)) (.fork (.leaf 0xa7d4dd1)
      (.leaf 0xb3cececb3aa734487120a3d8cf4c2c509ac))) (.fork (.fork (.fork (.leaf 0x590ca77)
      (.leaf 0x108c4228a49)) (.leaf 0x42790944228e87)) (.fork (.leaf 0x28a148951fb)
      (.leaf 0xde))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13684d993644d89360)
      (.leaf 0x275469951f74224ff326b40b7)) (.leaf 0x2a11596563d)) (.fork (.fork
      (.leaf 0x145d3554d37) (.leaf 0x544d4c047dc084)) (.leaf 0xa2a289ea251093))) (.fork (.fork
      (.fork (.leaf 0x6f64937) (.leaf 0xb3dd22526d4143)) (.leaf 0xb99ecf7)) (.fork
      (.leaf 0x275b437d08f) (.leaf
      (words [0x2f049c0b7028c099, 0xcba729209ac23841, 0x8a12144818f583a1, 0x659616284e2137e4,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x138d0514087) (.leaf 0x3c1cd0e))
      (.leaf 0x27336fcdbcb)) (.fork (.leaf 0xa25cf49) (.leaf 0x2cf7405cbad29dc9a2))) (.fork (.fork
      (.fork (.leaf 0x2f14bbb) (.leaf 0x15c556f4d603554d463510a35)) (.leaf 0x6ac1aa66a70926))
      (.fork (.leaf 0x27414e2535b) (.leaf 0x1aa8599cf6305341250264085))))))

/-- A part of `db7_16`. -/
def db7_16_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29cca71) (.leaf 0x2a1ea2da74e))
      (.leaf 0x192f53dd461)) (.fork (.fork (.leaf 0x17cf324cbe9) (.leaf 0x275c9d6a758))
      (.leaf 0xb3fecf5b3a69fea28273848712053d5c9b8))) (.fork (.fork (.fork (.leaf 0x272704bc111)
      (.leaf 0xb3fcf622c549a8)) (.leaf 0x2e619d76739)) (.fork (.leaf 0x4e1d001)
      (.leaf 0x4e2137e4008ffc2f38bba2e98a66298ca4f28ac8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x649d925) (.leaf 0x2a07486d1f6)) (.leaf 0x28bb5f7579f)) (.fork (.fork
      (.leaf 0x85b4dbd) (.leaf 0xbbb)) (.leaf 0xa7fa9f448a1226482d0a24270ff9))) (.fork (.fork
      (.fork (.leaf 0x13752c34a5d) (.leaf 0x3d5cf413438c57)) (.leaf 0x6a719345f30f5c)) (.fork
      (.leaf 0x6a1d219) (.leaf 0x1a7669b1a62643963f57015ba4818922))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x428509f) (.leaf 0x9d0521b4230f443d08bad26b48c3)) (.leaf 0x272d593562b))
      (.fork (.fork (.leaf 0x34dcd2d) (.leaf 0x3d74f553a00d222e9c084)) (.leaf 0x521c0d7))) (.fork
      (.fork (.fork (.leaf 0x17b52694915) (.leaf 0x1925647165753c52f8409c91d)) (.leaf 0xb3feb8f))
      (.fork (.leaf 0x74bd089)
      (.leaf 0x9ce9a925f0922847e91f7422902a3fccf442f28a4f26dc1430494085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x35440a5) (.leaf 0x432c14c)) (.leaf 0x6a45a85)) (.fork (.leaf 0x6a1cf4d)
      (.leaf 0xa81289c9cd0f4c2c509ac))) (.fork (.fork (.fork (.leaf 0x34dcbcf)
      (.leaf 0x4d951fb37e8dce34b0d23)) (.leaf 0xa82aa00a7d90a33730c64)) (.fork
      (.leaf 0x19274e152f9) (.leaf
      (words [0xac249c8e0044c099, 0xcc903198a6229749, 0xdb12f140710163d8, 0x658fd3974dc936e4,
      0x9fe69b191e64117b, 0x2]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3634d87)
      (.leaf
      (words [0x142c209b626b09a2, 0xc97324cc5e3150b, 0xd30f443d08dc636f, 0x843190964230f733,
      0x73e487121148290c, 0x56cffb3ca9f8a252, 0xb9]))) (.leaf 0x2b8954354e5)) (.fork (.fork
      (.leaf 0xa80cc67) (.leaf 0x599d0ca4050ff23a04085)) (.leaf
      (words [0x4c3168bc82c74b16, 0x5016404100c3d38f, 0x89921948491f0425, 0x19cd965853c12284,
      0xa81aa0])))) (.fork (.fork (.fork (.leaf 0x40548e7) (.leaf 0x2a1b)) (.leaf 0x2e67a3168a7))
      (.fork (.leaf 0x167f437d013) (.leaf 0x2a0aa7da73a9c991f73a00d4e2e9ca4826b09222324125))))
      (.fork (.fork (.fork (.fork (.leaf 0xa2ce8b1) (.leaf 0x5734918)) (.leaf 0x2a0964b590d))
      (.fork (.leaf 0x40bce81) (.leaf 0x14d64db9364422d0093ffca70))) (.fork (.fork (.fork
      (.leaf 0x64a4b1d) (.leaf 0x100a4000e80315c8e1)) (.leaf 0xa86a8b29d28f5f)) (.fork
      (.leaf 0x488d219) (.leaf 0x120b3fe4e8004440a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53654d7) (.leaf 0xb98ae5eb3d90dd)) (.leaf 0x2ce7599564f)) (.fork (.fork
      (.leaf 0x166537d4d41) (.leaf 0x2e54ae4922647cd0da40c10282c44b0c2c288cc0288084))
      (.leaf 0xb99ee5d9d5273d427d08f3d8cc5326dc145))) (.fork (.fork (.fork (.leaf 0xadec99f)
      (.leaf 0x3d10dbe2c308c204bc085)) (.leaf 0x571145c4bd091d)) (.fork (.leaf 0xae5d0dd) (.leaf
      (words [0xac299814303d4099, 0x51f73a18dd231a8b, 0xdf93744bf9214481, 0x8643964457a95e04,
      0x7246a19a7c6889a1, 0x2a089cba]))))) (.fork (.fork (.fork (.fork (.leaf 0x1785041c0a5)
      (.leaf 0x4e2137e48510023ff0bdb2920a2a269012f)) (.leaf 0xa81e72f)) (.fork
      (.leaf 0x2b933dccf41) (.leaf 0x14fe4e5d0173dc0f5e29dc8e7))) (.fork (.fork (.fork
      (.leaf 0x13953234bc5) (.leaf 0x48550352c74b12299c918)) (.leaf 0x10163518bde29d8099)) (.fork
      (.leaf 0x2a174e6d373) (.leaf 0x6aa16673834c8f0264085))))))

/-- A part of `db7_16`. -/
def db7_16_72 : Bank ℕ :=
  .fork db7_16_70 db7_16_71

/-- A part of `db7_16`. -/
def db7_16_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268499f)
      (.leaf 0x53fd20a432cc90299c125)) (.leaf 0x17b55375453)) (.fork (.fork (.leaf 0x167d3294bdf)
      (.leaf 0x4860f483d10b202c309b4238412f)) (.leaf 0x158))) (.fork (.fork (.fork
      (.leaf 0x204505640df) (.leaf 0x1a76643962a56f51fa47c0a72)) (.leaf 0x2cf79d76731)) (.fork
      (.leaf 0x4c94fff) (.leaf 0x28a09ce272e48a122648512124280f563d10e81269012f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5f257c7) (.leaf 0x329ca2a)) (.leaf 0x273f5f25795)) (.fork (.fork
      (.leaf 0x6a2cd61) (.leaf 0x4278e80)) (.leaf 0x28a09d0109f423cff93d50f5236f8c562f20bc6)))
      (.fork (.fork (.fork (.leaf 0x40a4a4f) (.leaf 0xf41348cd0e315ca4828d08e0))
      (.leaf 0x69998fe5e591f6)) (.fork (.leaf 0x5edd21b)
      (.leaf 0x16584e212144008b202c50b0c29dca4f26b08e104bc085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x40590144049010) (.leaf 0x121b4238ba726b49a1)) (.leaf 0x1a8159355d5)) (.fork
      (.fork (.leaf 0x425cdc7) (.leaf 0x2e5eb92aa24a7ee892489d1f63fccdfa3718dbc3248c5e3150b0a))
      (.leaf 0x64219066411902))) (.fork (.fork (.fork (.leaf 0x1631)
      (.leaf 0x4d6d0164018fff3fcca5d2380084)) (.leaf 0x2e61a8bea09)) (.fork (.leaf 0x1a71425d033)
      (.leaf
      (words [0xf502dc0a30264085, 0x8c3050c12504440, 0x7dd0a03d10ba7292, 0xa75096444dd12284,
      0x29f49c91ea]))))) (.fork (.fork (.fork (.fork (.leaf 0xb99ee65) (.leaf 0x4d94084))
      (.leaf 0x29f56a0da77)) (.fork (.leaf 0x5f04f59) (.leaf 0x756c0cd))) (.fork (.fork (.fork
      (.leaf 0xae34b0d) (.leaf 0x2e58b93e8969d257d853f92294258f623d4ce02))
      (.leaf 0x6ff1bf26fa0d6a)) (.fork (.leaf 0x17c74e3d2ef) (.leaf
      (words [0x772974a49044c099, 0xce862f28bc82f04a, 0x7e90d843290163d8, 0x28c2963f4e5d21c4,
      0x28c5a2b647]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a0d22)
      (.leaf 0x6f24111)) (.leaf 0x2a0d53e54db)) (.fork (.fork (.leaf 0x9ce4c55)
      (.leaf 0x48a11f73fc8f583d50e80292012f))
      (.leaf 0xb99ee5db946cff9cce72e37f8ca23264bbb2eb49aa))) (.fork (.fork (.fork (.leaf 0x35148d3)
      (.leaf 0x27483244c55)) (.leaf 0x2cf3a2f689d)) (.fork (.leaf 0x16434285015) (.leaf
      (words [0x2f0494111028c085, 0x8bad293ca3505341, 0x810023d8cf42383, 0xa53594c24bf91f74,
      0x6a718fa59915b]))))) (.fork (.fork (.fork (.fork (.leaf 0x9d0673f) (.leaf 0x11f3315cbba))
      (.leaf 0x273f64a58ff)) (.fork (.leaf 0xb38cdf9) (.leaf 0x10cb409d01d3d88f603a1cc8e2fe4ba7)))
      (.fork (.fork (.fork (.leaf 0x1799) (.leaf 0x28a03d88d0f315c085))
      (.leaf 0x96e25ae9690f192b8897a)) (.fork (.leaf 0x2a1148a5207)
      (.leaf 0x289e4e0137e4dc521c482d08e3d30b202c30a63293c9b4050c111))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4e8539f) (.leaf 0x47d908f36e8bd02f38a6928eca2a26d8099))
      (.leaf 0x598564d)) (.fork (.fork (.leaf 0x5814d47) (.leaf 0xc93)) (.leaf 0x2e5da286755)))
      (.fork (.fork (.fork (.leaf 0xa2349a3) (.leaf 0x64b57b74df13024bed0024000d322f28a5f))
      (.leaf 0xb99ee53)) (.fork (.leaf 0xa8150a3) (.leaf 0x59613624d60dd23740dc636f0d3226dc143))))
      (.fork (.fork (.fork (.fork (.leaf 0x15ff03a409b) (.leaf 0x9d0cf62)) (.leaf 0xa24e725))
      (.fork (.leaf 0xa83cf59) (.leaf 0x273e9cd272a423908c36f0c54))) (.fork (.fork (.fork
      (.leaf 0x4c84bc9) (.leaf 0x19295efd4ed539146a4024a67)) (.leaf 0xb3eacf0b3992192c489aa))
      (.fork (.leaf 0x28a94e45365) (.leaf 0xa861aa8599d35804941110264085))))))

/-- A part of `db7_16`. -/
def db7_16_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc9) (.leaf 0x6f9c12f))
      (.leaf 0x272b53754c3)) (.fork (.fork (.leaf 0x1a753194bf7)
      (.leaf 0x593164a591922648892124838d3228d08c3))
      (.leaf 0xb99ee5db946ce9ae5275a9d2cf633d30e87))) (.fork (.fork (.fork (.leaf 0x2a150534125)
      (.leaf 0x2b7b9d22729)) (.leaf 0xa82e8a3)) (.fork (.leaf 0x523d007) (.leaf
      (words [0x4928eca2b0534143, 0xcc903150bac2c40a, 0x7d8f423a04df836f, 0x44e293764db12144,
      0x73459e16644ea139, 0x42b7ca85e9fea232, 0x2e60ae]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a15a83) (.leaf 0xb3ec160)) (.leaf 0x5edd7b5)) (.fork (.leaf 0x9ce4dbd)
      (.leaf 0x2e5dae5a75c9d6e72d423c9a2))) (.fork (.fork (.fork (.leaf 0x29c4a67)
      (.leaf 0x10d83fccf4b3a00d0e315cbba2c6c8e0)) (.leaf 0x134c4d093384cb8d31)) (.fork
      (.leaf 0x272f48651f7) (.leaf 0xe8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x481d205)
      (.leaf 0x273c9cea73858b54f9530d1f726d49ad)) (.leaf 0x28975945635)) (.fork (.fork
      (.leaf 0x4ddcd2d) (.leaf 0x10c83d8c084)) (.leaf 0xa284143))) (.fork (.fork (.fork
      (.leaf 0x192926cc91f) (.leaf
      (words [0x5f26cc8e02308142, 0xf403510d3a2c50a, 0x84101d40590093d3, 0x554593784c0921c4,
      0xb8d6a3992959795c, 0xb3a6]))) (.leaf 0xae3eb7b)) (.fork (.leaf 0x428d08f) (.leaf
      (words [0xa26d89a426888c3, 0x8ca42ff0bf62c30b, 0x9d194a63e91f23dc, 0xb6a01a7e69f1a7a6,
      0x29fca7d275]))))) (.fork (.fork (.fork (.fork (.leaf 0x437c163) (.leaf 0x4ba4085))
      (.leaf 0x2cf36ab5a87)) (.fork (.leaf 0x21893d14eff) (.leaf 0xb3dd4fd29dc8e0))) (.fork (.fork
      (.fork (.leaf 0xf713284ba7) (.leaf 0x11f64320f633a00dbf)) (.leaf 0x3288c983238bbb)) (.fork
      (.leaf 0x1bf34e15307) (.leaf 0x18fb599d01c4058a7724b48e0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x382ce09) (.leaf 0x2a03539d1f73fe49ad)) (.leaf 0x2e5353fd4f9)) (.fork
      (.fork (.leaf 0xb39cc8f) (.leaf 0xb9454fe53f14f7)) (.leaf 0x1509))) (.fork (.fork (.fork
      (.leaf 0x4c6c945) (.leaf
      (words [0xe52f88b1c26d0142, 0xdfa37e0ca62fa0b, 0x8950de436cf63383, 0xeae52b906951a364,
      0x2e4]))) (.leaf 0x2b8ba88e9fb)) (.fork (.leaf 0x5edd021)
      (.leaf 0x288c47dce813288c682c80a4f230c125)))) (.fork (.fork (.fork (.fork (.leaf 0xa896a1f)
      (.leaf 0x4da4085)) (.leaf 0x2b97652d915)) (.fork (.leaf 0x4de4f41)
      (.leaf 0x47f10953fcca770494111))) (.fork (.fork (.fork (.leaf 0x1aa5)
      (.leaf 0x17b64860f4b2c78b1c29249a8)) (.leaf 0x489121a4840ff3)) (.fork (.leaf 0x51752f5)
      (.leaf 0x1a9e64d816302e40af))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x58b5629)
      (.leaf 0x402c8e0)) (.leaf 0x2e5959bd659)) (.fork (.fork (.leaf 0x5eb4d4d) (.leaf 0x1635))
      (.leaf 0xb99ee5d423cf63))) (.fork (.fork (.fork (.leaf 0xb9549b7)
      (.leaf 0x29ff6fa1be66f84d6f)) (.leaf 0x59314e44df12143d109a1)) (.fork (.leaf 0xb99d0dd)
      (.leaf 0x596963858b90a2428101726dc143)))) (.fork (.fork (.fork (.fork (.leaf 0x194105640af)
      (.leaf 0x2cf74d6ca5d28d4084)) (.leaf 0x2b7f9d2e725)) (.fork (.leaf 0x2e4f3d7cf55)
      (.leaf 0x597965c59614e64e5d22648710143fe0f443510bdc2f68b1129a4a5d2384099))) (.fork (.fork
      (.fork (.leaf 0x5384bd1) (.leaf 0x14c34854a6726dc085)) (.leaf 0xa825228489920b)) (.fork
      (.leaf 0x2b8d4e8d37b) (.leaf 0x59ed0dc40510003ff88e1))))))

/-- A part of `db7_16`. -/
def db7_16_75 : Bank ℕ :=
  .fork db7_16_73 db7_16_74

/-- A part of `db7_16`. -/
def db7_16_76 : Bank ℕ :=
  .fork db7_16_72 db7_16_75

/-- A part of `db7_16`. -/
def db7_16_77 : Bank ℕ :=
  .fork db7_16_69 db7_16_76

/-- A part of `db7_16`. -/
def db7_16_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8)
      (.leaf 0x6a753ab4e54e0a34c8d2c3248c8e2fe0bca29c4a63)) (.leaf 0x2cf34e95385)) (.fork (.fork
      (.leaf 0x16293144bd9) (.leaf 0x48551f6)) (.leaf 0xa2ea8b69d4a74e3db0f6a))) (.fork (.fork
      (.fork (.leaf 0x1a91050c0b9) (.leaf 0x179d3708d4e3528d0e)) (.leaf 0x2b919d66727)) (.fork
      (.leaf 0x3ddcf63) (.leaf 0x10dc3fccf713d98e093258c8e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x597d65d) (.leaf 0x135b42310883ffc085)) (.leaf 0x64757ad)) (.fork (.fork
      (.leaf 0x357cd55) (.leaf 0x2e64ae52a0847d909d3a00dd1)) (.leaf 0xe0e37e8dce348c8cd))) (.fork
      (.fork (.fork (.leaf 0x3234a2b) (.leaf 0xa7fd1fa)) (.leaf 0x59c15084e80f68)) (.fork
      (.leaf 0x531d1f7) (.leaf 0x29f4a28273869f190d5eb0f4c3a04b0b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d14f3f) (.leaf 0x166053e0f5834cc9b5)) (.leaf 0x17b559355bd)) (.fork (.fork
      (.leaf 0x34ccd15) (.leaf
      (words [0x2028d09b80440085, 0xca73198bc82f18b, 0xd48f3e3740d3234c, 0xb47d8ff23d88f583,
      0x8915ec97ac48a11f, 0x2a06a7f2]))) (.leaf 0xf6a3da0f66))) (.fork (.fork (.fork (.leaf 0x139d)
      (.leaf 0x47e91f643750923fccf62)) (.leaf 0x2ce5a856a01)) (.fork (.leaf 0x1907425d029)
      (.leaf 0x14ca4db135847c109e3fccc542f20ba72998a5c29248c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae56b93) (.leaf 0x201b373cd6e)) (.leaf 0x25c56a0da5b)) (.fork (.leaf 0x5394f45)
      (.leaf 0xb3de9f8a7da72b484520b2c289a2))) (.fork (.fork (.fork (.leaf 0xa234b07)
      (.leaf 0x2a18a3028b647ecf62)) (.leaf 0x53c14e6537100b)) (.fork (.leaf 0x58fd36f)
      (.leaf 0x11f704440a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bf9)
      (.leaf 0x5dec0a3)) (.leaf 0x274b540d4c3)) (.fork (.fork (.leaf 0x1ab53294bfb)
      (.leaf 0xa8228a09ce122848611f74230f563a0412f))
      (.leaf 0xae5ab8ca85e8949cb12153d8cf422c309a4))) (.fork (.fork (.fork (.leaf 0x2e4b0534145)
      (.leaf 0xa8b6a24a869207)) (.leaf 0x2b83a2c6893)) (.fork (.leaf 0x14ff431d009)
      (.leaf 0x11f73a04d623454bfa2eb4a4f058414d050c12f049411102dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1c006ff9bfc6fe9bf8) (.leaf 0x3d58f543a04ba7)) (.leaf 0x2e515f4d7c7))
      (.fork (.leaf 0x28b737fcdc3) (.leaf 0x2e5db3cd37448a121443450023ff0dfe3510d0f2c309a4)))
      (.fork (.fork (.fork (.leaf 0x5724a77) (.leaf 0x11f74280e81343cc572c6c8e1))
      (.leaf 0x3738dc436e8d0f)) (.fork (.leaf 0x288f483d1fb) (.leaf 0x1c0d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4bed2f5) (.leaf 0x69dda66699108926b4111))
      (.leaf 0x29fd592d641)) (.fork (.fork (.leaf 0x13ad3834d31) (.leaf 0x5921644405cd412f70084))
      (.leaf 0xdd236f8d0f28e88d2))) (.fork (.fork (.fork (.leaf 0x6a8c92d) (.leaf 0xb3dd659))
      (.leaf 0xb95ecef)) (.fork (.leaf 0x2743432508f) (.leaf 0x165653d93864024d3a2f489b426948e1))))
      (.fork (.fork (.fork (.fork (.leaf 0x137704bc085) (.leaf 0x2f7c085)) (.leaf 0x2e656ad5a99))
      (.fork (.leaf 0x9d2cf61) (.leaf 0xa2edaac6a99628575536e48191f7428901d3fcc127))) (.fork (.fork
      (.fork (.leaf 0x428cc69) (.leaf 0x47d8f63)) (.leaf 0x59e96705998a72)) (.fork
      (.leaf 0x27354dfd359)
      (.leaf 0x2a23a315a765f357aa5e9d79a487120a4814f633d30a4f26b016104940a5))))))

/-- A part of `db7_16`. -/
def db7_16_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c) (.leaf 0x2a22a2ea752))
      (.leaf 0x191b5375463)) (.fork (.fork (.leaf 0x5edcbe3) (.leaf 0xa80a72f)) (.leaf 0x10d5)))
      (.fork (.fork (.fork (.leaf 0x25a90474107) (.leaf 0x1a8726a0918)) (.leaf 0x2e5d9d5673d))
      (.fork (.leaf 0x4dd4fff) (.leaf 0xb3b4f4b)))) (.fork (.fork (.fork (.fork (.leaf 0x644d90f)
      (.leaf 0x2a0948951f6)) (.leaf 0x28a75f0579d)) (.fork (.fork (.leaf 0x1be3373cd6f)
      (.leaf 0x164d)) (.leaf 0xae3eb7e))) (.fork (.fork (.fork (.leaf 0x4be4a63)
      (.leaf 0x275b58a11f6423908b405100a3ffcff33d88084)) (.leaf 0x6a5192c5f112243d50b1b)) (.fork
      (.leaf 0x699d1f7) (.leaf
      (words [0xc82c50a63293c099, 0x8f433a04dbe34c0b, 0x3290a0427902a3d5, 0xe4d9535948511fb4,
      0x38e4e293884e1137, 0x29fe9cca72e5961])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x423d08d) (.leaf 0x2b80a8b2a18a7ed214484920a2c289a2)) (.leaf 0x1bcb58ad5db)) (.fork
      (.fork (.leaf 0x1207374cd29) (.leaf 0xb3ca9f8a2ee8a0a2327493fc8f493d10e803488085))
      (.leaf 0x28c6a3128c0))) (.fork (.fork (.fork (.leaf 0x17612554919)
      (.leaf 0x27409ca6726423c9b7)) (.leaf 0xb3d6b85)) (.fork (.leaf 0x1aa94345031) (.leaf
      (words [0xc304940a30264085, 0x8b1c29d8a3526d88, 0x290bf02f78bad2c7, 0x4058f4c3a04d153,
      0x35a4d612fe48891f, 0x91a925f0966a5991, 0xa7d274b9c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x318411d) (.leaf 0x538412e)) (.leaf 0x2a2d6adda79)) (.fork (.leaf 0x64ecf63)
      (.leaf 0x14f4538100934e0bd0))) (.fork (.fork (.fork (.leaf 0xb974b21)
      (.leaf 0x28a99cbd1f63d8cf59)) (.leaf 0xa832a02a7e109d3738c66)) (.fork (.leaf 0x19154df52f5)
      (.leaf 0xa8bdab05f8936e4db13013ddca63028c085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3590d623580d5e) (.leaf 0x3130c2e)) (.leaf 0x2b7f53f54dd)) (.fork (.fork
      (.leaf 0x28c13284c5b) (.leaf 0x11f73fc8d23050c084)) (.leaf 0xb99ee5db946cff26b89aa))) (.fork
      (.fork (.fork (.leaf 0x3d349ad) (.leaf 0xa2793804dc521c47d908e3d30b202c30a4826d01430444085))
      (.leaf 0x2e5da2d68a7)) (.fork (.leaf 0x1669432d015) (.leaf
      (words [0xac230c12f02bc099, 0x4dd33248a66293c9, 0xd611f74328f773a0, 0xa63e97e0596936c4,
      0x9f6a28275b9cb994, 0x2a0aa7fa]))))) (.fork (.fork (.fork (.fork (.leaf 0xa2968a3)
      (.leaf 0x4874ff2)) (.leaf 0x29fb645590f)) (.fork (.leaf 0x382cdf7)
      (.leaf 0xb3ddab46a71a8f5755512519d0063d70d623580bce29c8926))) (.fork (.fork (.fork
      (.leaf 0x6454b09) (.leaf 0x14dd3d08f40)) (.leaf 0xa82a8a29ce8f552c689b2)) (.fork
      (.leaf 0xae2d213) (.leaf 0x27389cb921447dd08e4220ff9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53154c3) (.leaf 0x2ce248511f6427d08f28a8142)) (.leaf 0x596564f)) (.fork (.fork
      (.leaf 0x593cd45) (.leaf 0x64c19266471028)) (.leaf 0xb99ee5db38aa06a7f1225482d09f37489b2)))
      (.fork (.fork (.fork (.leaf 0xa8249b9) (.leaf 0x59352284890f442ee8a3526948c304bc084))
      (.leaf 0x405900c4008ff83a188e1)) (.fork (.leaf 0xae2d0d3) (.leaf
      (words [0x1c04bc0a30264085, 0xcbad293c9b726889, 0xa1cdba31a8c5d2ee, 0x848391fe47f10a23,
      0x4e44dd13624d6122, 0xea74b9ca18f958a1, 0x2b80ad]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b40a3) (.leaf 0x13072a64085)) (.leaf 0xa7f672d)) (.fork (.leaf 0x2b893da4f41)
      (.leaf 0x2cfab3d967959c565e5961654593964a59110dd4318ff83838d442f70bda))) (.fork (.fork (.fork
      (.leaf 0x4e0cbc7) (.leaf 0x648191e4e393024bc521240d4fff3d08d302f20b09297c084))
      (.leaf 0x8e623488c8)) (.fork (.leaf 0x2a0b4e2d36d) (.leaf 0x3518d362f28bc62f10a660264085))))))

/-- A part of `db7_16`. -/
def db7_16_80 : Bank ℕ :=
  .fork db7_16_78 db7_16_79

/-- A part of `db7_16`. -/
def db7_16_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4929)
      (.leaf 0x59a51f73fe4f770494085)) (.leaf 0x59bd507)) (.fork (.fork (.leaf 0x16693244bdf)
      (.leaf 0x10cb4008ff22e9c9b72688085))
      (.leaf 0x2b8b9d567489ce272e47cd0de43290c8428109e425903440a90164030f6c))) (.fork (.fork (.fork
      (.leaf 0x1ed305340d7) (.leaf 0x6acce08343ca34)) (.leaf 0x2cf39d4e735)) (.fork
      (.leaf 0x130540d4fff) (.leaf
      (words [0x4928ac9a22324111, 0x8f4236f0bc12c28a, 0xd793583d8cf583d4, 0x69c91e9674b938a4,
      0x9f6a7d273a9caa72, 0x29fea7ea]))))) (.fork (.fork (.fork (.fork (.leaf 0x5ef57b9)
      (.leaf 0x2c80b112c30a48)) (.leaf 0x272f5efd791)) (.fork (.fork (.leaf 0x1a753734d5f)
      (.leaf 0xa83aa08a8129fa47d8f593a00dd0)) (.leaf 0x2e5d428508f3d289b62684138))) (.fork (.fork
      (.fork (.leaf 0x10012984a4f) (.leaf 0x29ff3d88d0f)) (.leaf 0x57515ca5700a71)) (.fork
      (.leaf 0x5985229) (.leaf 0x40090012988085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ffcffd) (.leaf 0x536d21b36e8a6726b49a1)) (.leaf 0x1a6758ad5d5)) (.fork (.fork
      (.leaf 0x4084d4f) (.leaf 0x28933fc8b0d)) (.leaf 0x59f967c59e9678))) (.fork (.fork (.fork
      (.leaf 0x56fc919) (.leaf 0x3ff0dbe2eec085)) (.leaf 0x2e57a87ea0b)) (.fork
      (.leaf 0x1a61422502f) (.leaf
      (words [0xad230c12f0444085, 0x102a4058be22f10b, 0x28109e425908e40d, 0xc4bf91f643290c84,
      0x9f8a7da9f4643936, 0x2b94ae3a]))))) (.fork (.fork (.fork (.fork (.leaf 0xb976e59)
      (.leaf 0x11f7314cbba)) (.leaf 0x28b36a8da6d)) (.fork (.leaf 0x5eb4f45) (.leaf 0x4dfc085)))
      (.fork (.fork (.fork (.leaf 0xadf4b07) (.leaf 0x9d24e0a36fcd23))
      (.leaf 0x6a61a8e6a1102f3590bfc)) (.fork (.leaf 0x17b34ded2f1)
      (.leaf 0xa3151fb2f28a6224a40a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x328cca1) (.leaf 0x579409b)) (.leaf 0x2a03539d4d9)) (.fork (.fork (.leaf 0x9cb4c57)
      (.leaf
      (words [0x5d2ff0a4828a88e1, 0x8f4c3d10db8343cc, 0x4d0023fc8f633d5, 0x436d09f42590204,
      0x7389cd9930537539, 0x2]))) (.leaf
      (words [0x522f10bad2324111, 0x8d4434f0d3a3264c, 0x804dfe36f8dba351, 0x19ce12254230ff93,
      0xb976e5])))) (.fork (.fork (.fork (.leaf 0x31948c3) (.leaf 0x2e63a8b2a09))
      (.leaf 0x2ce9a2ce89d)) (.fork (.leaf 0x1633424d011) (.leaf
      (words [0x2f04940f502dc099, 0xbe82f98b0c234c1, 0x19cc542fe8bf22fc, 0x73d8cf443a04c6a3,
      0x36c4d612fe48211f, 0x297cc59914c24e51, 0x2a17a2824728c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x9cde733) (.leaf 0x2e5d3d98f59)) (.leaf 0x246b64c58e3)) (.fork (.leaf 0xadf4df5)
      (.leaf 0x2e5d423c9b3))) (.fork (.fork (.fork (.leaf 0x165f2c7ca77) (.leaf 0xb38cc8e))
      (.leaf 0x7509d3874b8edf)) (.fork (.leaf 0x29ff486d20b)
      (.leaf 0xa82274b9cb97a756f536f485120547f508e3a04dd231a8a4f050c0b902bc099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4e3d38d) (.leaf 0x273a59114f0530d22947c508f36e89a3))
      (.leaf 0x5965645)) (.fork (.fork (.leaf 0x15bd3534d43) (.leaf 0x135b34c0d2c3438085))
      (.leaf 0x43790ca428908e40d102a4058e87))) (.fork (.fork (.fork (.leaf 0x9ce49b7)
      (.leaf 0x648191e4e152f9)) (.leaf 0xb97ee4b)) (.fork (.leaf 0xa7f50a1) (.leaf
      (words [0xb7268812703d4099, 0xbe22f28bc4293c9, 0x6e8d463174c542fa, 0x648391fc4000e813,
      0x4e453714c14e2137, 0xe272e64116465911, 0x29fca7d288c9c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1513058c091) (.leaf 0xb99ecff3d88f583d58f4c)) (.leaf 0x9726461)) (.fork
      (.leaf 0xa7fcf4b) (.leaf 0xa85d66658f93aa4e592063dc8f5e))) (.fork (.fork (.fork
      (.leaf 0x13012fe4bc7) (.leaf 0x5edd22847d8ff23a00dbe2308084))
      (.leaf 0xae5ab8cae0920f2c309a4)) (.fork (.leaf 0x28934ded367)
      (.leaf 0x28b13ddcf5d382cdfa3740dbc))))))

/-- A part of `db7_16`. -/
def db7_16_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb4ba7) (.leaf 0x861c12f))
      (.leaf 0x1aa9543546d)) (.fork (.fork (.leaf 0x68ccbfd) (.leaf 0x2e62b9790dd))
      (.leaf 0xb99eb949d667272c30b0a))) (.fork (.fork (.fork (.leaf 0x29f504bc127)
      (.leaf 0x9d2a748)) (.leaf 0xa806899)) (.fork (.leaf 0x13af436d003) (.leaf
      (words [0x6104bc0b70264085, 0x4bad2c24a66230c1, 0x378e81374cd622f0, 0x44e2936c4d611f74,
      0xa85139]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a7a69e1a7669d1a72)
      (.leaf 0x10de43290a242390344058e80)) (.leaf 0x2a235f757a9)) (.fork (.leaf 0x9c94dbf)
      (.leaf 0xb976b969d7275b9cb508f3a049a2))) (.fork (.fork (.fork (.leaf 0x138d2c84a63)
      (.leaf 0xb962e54b3b10d3)) (.leaf 0x8081eb87541be8)) (.fork (.leaf 0x2725484d1f7)
      (.leaf 0x9c91a4a690161258214c248551f64238e8136f8c5604940cd02dc0a30264085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47dd1f1) (.leaf 0x9d6da9c698166458a15d554493aa47dcf71))
      (.leaf 0x274b599d62f)) (.fork (.fork (.leaf 0x13693714d33) (.leaf 0x4368f6326d88e1))
      (.leaf 0x81140df))) (.fork (.fork (.fork (.leaf 0x643491d)
      (.leaf 0xff23a00c512c74a6729248e02308084)) (.leaf 0xae16b7b)) (.fork (.leaf 0x91f50cf)
      (.leaf 0x190247d908a3fcca4f04b812504440e903040a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40840a5) (.leaf 0x437108c4228ff23d88e80)) (.leaf 0x6a65a87)) (.fork
      (.leaf 0x1eb93d04ee7) (.leaf 0x2cf79ce272459ad62d4e0935b29dca5d28ec8e0))) (.fork (.fork
      (.fork (.leaf 0x31a4bad) (.leaf 0x58d11f63d8cdfa36f0dba3488085))
      (.leaf 0xb982cf8ae410db3820ca0)) (.fork (.leaf 0x4c85307)
      (.leaf 0x275b6ac9ab063ecf723dc092d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37e4df7) (.leaf 0x10ca423903440810164008a4f)) (.leaf 0x2e4f53f54f1)) (.fork (.fork
      (.leaf 0xae3cca1) (.leaf 0x2a08a2827389cb92284234f4c3d28e8126e0110)) (.leaf 0x8f))) (.fork
      (.fork (.fork (.leaf 0x489c9b7) (.leaf 0x4850f633d10d23268c12f)) (.leaf 0x2b7fa85e9f9))
      (.fork (.leaf 0x5eb501d) (.leaf
      (words [0x61050c12f04440b7, 0x8bad2998a4924881, 0xbf91f64328e81328, 0x4eb93a84db13584,
      0xa745f097ae5e9179, 0xa7fa9f69d6d]))))) (.fork (.fork (.fork (.fork (.leaf 0xa83ea0b)
      (.leaf 0x103524a48e0)) (.leaf 0x64a591d)) (.fork (.leaf 0x12fd)
      (.leaf 0x2cf75f1d65e57015be53bd4e54ba101d3538be626d4915))) (.fork (.fork (.fork
      (.leaf 0x6a3cb15) (.leaf 0xa270c57)) (.leaf 0x2c70b122c20a4f)) (.fork (.leaf 0xb955229)
      (.leaf 0x485014d04440a30264085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x57255c5)
      (.leaf 0x428ca48)) (.leaf 0x2e4b59ad65d)) (.fork (.fork (.leaf 0x17a13714d51)
      (.leaf 0xba72920084)) (.leaf 0xb99ee5d9d5108f3d8cb0d))) (.fork (.fork (.fork
      (.leaf 0xb3dc9ad) (.leaf
      (words [0x1424488c304bc085, 0xd2e2e98a4826809, 0xf6335b8d4e353, 0x448910ca42390894,
      0x4564e413884de937, 0x217965e415be5389, 0x29ffa2997cc5f]))) (.leaf 0x59094da4dc920a)) (.fork
      (.leaf 0xb9550d1)
      (.leaf 0x596964458a15ba4dd12144814f443a1cb0c293c9ac050c12704440b7028c085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x190f049c0af) (.leaf 0x4080d503538be82f988cc23080a3))
      (.leaf 0x9cfe725)) (.fork (.leaf 0x2cf73dc4f4b) (.leaf 0x164c489d0173d60b1129dca4f))) (.fork
      (.fork (.fork (.leaf 0x14c3314cbd1) (.leaf 0x485500326d8919)) (.leaf 0xa898f75)) (.fork
      (.leaf 0x2b7b4e5d377) (.leaf 0x28b5))))))

/-- A part of `db7_16`. -/
def db7_16_83 : Bank ℕ :=
  .fork db7_16_81 db7_16_82

/-- A part of `db7_16`. -/
def db7_16_84 : Bank ℕ :=
  .fork db7_16_80 db7_16_83

/-- A part of `db7_16`. -/
def db7_16_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c2) (.leaf 0x1430264085))
      (.leaf 0x2e654eb5391)) (.fork (.fork (.leaf 0x5914bdd) (.leaf 0x12153d88f42))
      (.leaf 0xae56b8ba8ba892a24288c484920747dcf6a))) (.fork (.fork (.fork (.leaf 0x1c0d05640c1)
      (.leaf 0x4814c68314c124)) (.leaf 0x2ce59d2e72f)) (.fork (.leaf 0x120b427cff9)
      (.leaf 0xb3f2cf2b3a121c2c509ac)))) (.fork (.fork (.fork (.fork (.leaf 0x17645d897605d7975c)
      (.leaf 0xf63323cba6)) (.leaf 0x6a1d7b7)) (.fork (.fork (.leaf 0x64b4d57)
      (.leaf 0x28b19cf90a24278e80)) (.leaf 0xb97688c48a508f26a49a3))) (.fork (.fork (.fork
      (.leaf 0x2c1ca35) (.leaf 0xa7fd39126908cd)) (.leaf 0x40b90244068ff23a00a49)) (.fork
      (.leaf 0x15d1) (.leaf 0x12143a18dbe36e0b0c26e412f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d88f603d78f5c) (.leaf 0x2e65a89aa0f)) (.leaf 0x1927593d5c9)) (.fork (.fork
      (.leaf 0x3d64d15) (.leaf 0xb992a06a2810de3fc8f563d50f493738b0d)) (.leaf 0x5189460517145a)))
      (.fork (.fork (.fork (.leaf 0x538c9a3) (.leaf 0x9d6d79c58f15bd3d88f5c2450084))
      (.leaf 0x2cffa8bea03)) (.fork (.leaf 0x19354315025) (.leaf
      (words [0x2f049411103040b7, 0x11f62e9ca4824881, 0xe2137e4db135848a, 0x49ce17a45e4163c4,
      0xa8228a]))))) (.fork (.fork (.fork (.fork (.leaf 0xb3f6cf9) (.leaf 0x5d9c0a2))
      (.leaf 0x27496a85a65)) (.fork (.leaf 0x591cf3f)
      (.leaf 0xb3deb81a24a890537121047ec9b72690099))) (.fork (.fork (.fork (.leaf 0xa7d4b0d)
      (.leaf 0xae392133d8812f)) (.leaf 0x5f197bc5ec901d3538be6)) (.fork (.leaf 0x5985389)
      (.leaf 0x13734d9520b47ecdcf34b0bca2988085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31acc65) (.leaf 0x68dc0b9)) (.leaf 0x28a353c54d1)) (.fork (.fork (.leaf 0x8014c57)
      (.leaf 0x28a89d0272458f909f4238ff23d8cf583a04c6a2f28b202c309b8050c085))
      (.leaf 0xb3d2cecb3aace29d567499cd49ab))) (.fork (.fork (.fork (.leaf 0x2c6c9b3)
      (.leaf 0x14ee53b14e8)) (.leaf 0x2b91a30688f)) (.fork (.leaf 0x15cd40d5011) (.leaf
      (words [0x61050c12f04440b7, 0x4bad292492223241, 0xeb97a45e411f63a0, 0x67b49d6a69d17c25,
      0xa7fa9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x25f697d25f297c25ee) (.leaf 0x3b7cba6))
      (.leaf 0x6a15915)) (.fork (.leaf 0xa834dcf) (.leaf 0xae2e8bb9cb108f3d10f423d04b0c26909a2)))
      (.fork (.fork (.fork (.leaf 0x16492c34a77) (.leaf 0xf63343ca352330084))
      (.leaf 0x53594cc5308a68)) (.fork (.leaf 0xa2d51fd) (.leaf 0xeeb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4dcd36f) (.leaf 0x2ceeb39d51253e49ad)) (.leaf 0x2a11597d641)) (.fork
      (.fork (.leaf 0x14d53734d37) (.leaf 0x10c9343cc8f)) (.leaf 0x151253f8a68))) (.fork (.fork
      (.fork (.leaf 0x7a84945) (.leaf 0xb962e54b38922648490dc4320ff33d60f563d10f42))
      (.leaf 0xb3dece5)) (.fork (.leaf 0xa25d095)
      (.leaf 0x272e530521447ece862eb0a4f247014304bc12702dc0af0264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x147d0334091) (.leaf 0x2a04a2727343d2cb14)) (.leaf 0x805e003)) (.fork
      (.leaf 0xa29cf57) (.leaf 0x47dd0172e9ca77))) (.fork (.fork (.fork (.leaf 0x11fb316cbbb)
      (.leaf 0xff23d60f563d10f422eecb1c2c30b082c189a8)) (.leaf 0x9d7a7549d291f7)) (.fork
      (.leaf 0x274b4e6d35b) (.leaf 0x2a23a85e8b1599d62b4db135847c0f62292414d04941110264085))))))

/-- A part of `db7_16`. -/
def db7_16_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c34b07) (.leaf 0x64c19266471025))
      (.leaf 0x1a71533d46b)) (.fork (.fork (.leaf 0x190d3194bed) (.leaf 0x2b8e3d88f553a008e1))
      (.leaf 0x2e67b976e51b3fecf5b3a675b9d2e72e4895214))) (.fork (.fork (.fork
      (.leaf 0x2739050c113) (.leaf 0xb97c8c3)) (.leaf 0x9d4e743)) (.fork (.leaf 0x4e3d003) (.leaf
      (words [0x2504440cd028c085, 0x8c9058414304bc1, 0x7dce80343ca4826b, 0xe59e166458f16284,
      0xb7c6ac1a9c6a49a7, 0xb38a]))))) (.fork (.fork (.fork (.fork (.leaf 0x64ed935)
      (.leaf 0x1659050c085)) (.leaf 0x2a035edd7a5)) (.fork (.leaf 0x22f7)
      (.leaf 0x2e5dadea75c9cb508f3d9cf63))) (.fork (.fork (.fork (.leaf 0x137f2c4ca5d)
      (.leaf 0x19285f0108e315cbbb2c7c8e0)) (.leaf 0x255094a250093623988c3)) (.fork
      (.leaf 0x1bcf47dd1a3) (.leaf 0x2a09428109e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x43510d243410ce) (.leaf 0xa6826b4113)) (.leaf 0x2737594d62f)) (.fork (.fork
      (.leaf 0x130735bcd2d) (.leaf 0x3d8cf442e9c084)) (.leaf 0x53ac13b))) (.fork (.fork (.fork
      (.leaf 0x17bd26b4919) (.leaf 0x3d8cc902f3cbc42e98a6628a88c2)) (.leaf 0xb94eb83)) (.fork
      (.leaf 0x7b750cf) (.leaf 0x5eb162b408101a36f0be828d49b2239c0a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x37ec14f) (.leaf 0x4e84084)) (.leaf 0x2b856a9da81)) (.fork (.leaf 0x6ac4f71)
      (.leaf 0x2cf79d0273e9cf165c58a4b2029dc9b62688113))) (.fork (.fork (.fork (.leaf 0x37d4c8d)
      (.leaf
      (words [0x1223808c204bc085, 0x4df836f8dbc3198b, 0xfc8f633d30f4a3a0, 0x69cba72448510a03,
      0x2ce8a822a0]))) (.leaf 0xb942ce8ae010c737e0c90)) (.fork (.leaf 0x1a614d652ff)
      (.leaf 0xa3017d75e9121c47e908d3d8ce8637e0d443234bc129dc9122324113)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36fcdbd)
      (.leaf 0x163c535536f4d6921447e91f642810964048dbc34c0ba72924111)) (.leaf 0x53dd4e7)) (.fork
      (.fork (.leaf 0x2a17323cc67) (.leaf 0x47dcff2)) (.leaf 0x2e51a866a0ca82aa08))) (.fork (.fork
      (.fork (.leaf 0x103524a48e7) (.leaf 0x12143d8cf44348cb0d268c12f)) (.leaf 0xa8169f5)) (.fork
      (.leaf 0x5d9d01d) (.leaf 0x11f7050c12f049411103d40c102dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa31e8c5) (.leaf 0x1a852684918)) (.leaf 0x2a0f64bd913)) (.fork
      (.leaf 0x3d0ce87) (.leaf
      (words [0x34233014d050c111, 0xdbc348cc9a3150a, 0x7dd0c5423908c37d, 0xc9cda72c9caa7264,
      0xb3deb7])))) (.fork (.fork (.fork (.leaf 0x68f4ac7)
      (.leaf 0x598165659194de53713764dd10144048f3e2f74b0c2c289a42680084)) (.leaf 0xa8728b49d30f6b))
      (.fork (.leaf 0xb3cd21d) (.leaf 0x135b48290a236f0d3234c0bca2f20a6328c4125))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x53bd4ed) (.leaf 0x2a09481908f3d00dd23454c66))
      (.leaf 0x2ce959a5655)) (.fork (.fork (.leaf 0x167b382cd43) (.leaf 0x69e51f336ec084))
      (.leaf 0xb992e5da8028baa2c289da256740483d1f0436d09f3d54dcc3290c64))) (.fork (.fork (.fork
      (.leaf 0xae149a5) (.leaf 0x4de937648a122447dcff23d10f4228d4085)) (.leaf 0x575146c4c10927))
      (.fork (.leaf 0xb3b50d1) (.leaf
      (words [0x43049c0f502dc099, 0x89b626b092224701, 0xfa0be62f28bc629d, 0x34000e8131a0bfa2,
      0x2fe485120540c501, 0x9190e59114c14dd1, 0x9cea72e9c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17b704ec0a3) (.leaf 0x47d8f583740d2228d0143)) (.leaf 0xa83e739)) (.fork
      (.leaf 0x3d4cf49) (.leaf
      (words [0x7726d48e705340b7, 0xcd372f64bd22c6ca, 0x3250174024f5c350, 0x53f54f653cd2244,
      0x6a7993])))) (.fork (.fork (.fork (.leaf 0x13a3326cbcb) (.leaf 0x11f640d501229c8085))
      (.leaf 0x120a4288dd231a8125)) (.fork (.leaf 0x2a2f4ead373) (.leaf
      (words [0x923230b0a2c20a49, 0xcf673d60f443804c, 0x5101040090003fc, 0x7593164659110dc4,
      0x2b7a59c566])))))))

/-- A part of `db7_16`. -/
def db7_16_87 : Bank ℕ :=
  .fork db7_16_85 db7_16_86

/-- A part of `db7_16`. -/
def db7_16_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49a9) (.leaf 0xad))
      (.leaf 0x17bf53b5457)) (.fork (.fork (.leaf 0x17913144be3) (.leaf 0x27549d251f3))
      (.leaf 0xae5ab8cae0a88d4851212))) (.fork (.fork (.fork (.leaf 0x219b050c0e9)
      (.leaf 0x51b146a24a4085)) (.leaf 0x2cff9d6e737)) (.fork (.leaf 0x135d423d001) (.leaf
      (words [0x4d050c12f04940af, 0xca2b26b08c905841, 0x8a11f73a04d0f293, 0xc596964e591963c5,
      0xa9c6889a1863e57c, 0x9cb9]))))) (.fork (.fork (.fork (.fork (.leaf 0x5f6d7d9)
      (.leaf 0x12143148ba6230812f)) (.leaf 0x275b5f8d793)) (.fork (.fork (.leaf 0x1a9f37dcd61)
      (.leaf 0x109e425c9b9)) (.leaf 0xb9769f4486d0a1423cf49))) (.fork (.fork (.fork
      (.leaf 0x2c7ca4f) (.leaf 0x10de43710cf43290c8)) (.leaf 0x6a0991a5ec92123d08b07)) (.fork
      (.leaf 0x63fd1f7) (.leaf 0x9cb979d48511fb3d34f423a04d4e050c110))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x407d01d) (.leaf 0x121b3d10b0c29c49ad)) (.leaf 0x1a8d59555d5)) (.fork
      (.fork (.leaf 0x4374e0d) (.leaf 0xa7ee89248a121247d8ff23d58f412c34b0a))
      (.leaf 0x6a89aa06a79a9c))) (.fork (.fork (.fork (.leaf 0x593c9a9)
      (.leaf 0x2a184d68a5e0534084)) (.leaf 0x2e67a8b6a0f)) (.fork (.leaf 0x6a15033) (.leaf
      (words [0xc904940cd02dc0af, 0x8e812e9ca4826b08, 0xd6122947dd0143fc, 0x456e94c14dd136c4,
      0x7c25ed97a45e4164, 0x8272e9cb27246a49, 0x29f4a2]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x26e4145) (.leaf 0x48a4142)) (.leaf 0x2a056a1da75)) (.fork (.leaf 0x6364f03)
      (.leaf 0xb38c14d))) (.fork (.fork (.fork (.leaf 0xb38cb13) (.leaf 0x274948a4f62))
      (.leaf 0x9cfa7349ca908936f0c54)) (.fork (.leaf 0x17d34e652ef)
      (.leaf 0x2f28a6224a40a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34e4d37) (.leaf 0x6464131)) (.leaf 0x2a2d54554db)) (.fork (.fork
      (.leaf 0x27593284c51) (.leaf 0xff23d8cf44268812f))
      (.leaf 0x9cfa73c9ccd22848991f73d60f563d10f4236f8c51))) (.fork (.fork (.fork
      (.leaf 0xd7324ec8cd) (.leaf 0x2cfda8b2a05)) (.leaf 0x2cfda31e89d)) (.fork (.leaf 0x5915017)
      (.leaf 0x2b8443710c63fccf633d58f423838ca62e9c8c30534143)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2894a24a890a23a88c) (.leaf 0x163f0490085)) (.leaf 0x28936455903)) (.fork
      (.leaf 0xb3ece0b) (.leaf 0x9d6d3ab4db9364))) (.fork (.fork (.fork (.leaf 0x5edcb11)
      (.leaf 0x28a1343cc57)) (.leaf 0xa7ea8929ca8f412c289a2)) (.fork (.leaf 0xa89d205)
      (.leaf 0x5e4165858a135847ed08c3a04b0d293c0b9028c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x145851594545149450) (.leaf 0x2e5eb962e54b92ace2489921447d909f423cf583d58f442c3012f))
      (.leaf 0x2b8559c5645)) (.fork (.fork (.leaf 0x162b36fcd47)
      (.leaf 0x192e648191e53d94e851850284028d5834e8bf0)) (.leaf 0xb94ae50b92a73c9ce108f3d8c143)))
      (.fork (.fork (.fork (.leaf 0xa2849b7) (.leaf
      (words [0x3426d89a2050c084, 0xcb1e2c74b0d2924a, 0xd50e80348cc8f314, 0xb40d10163d88f563,
      0x1f6431d096423108, 0x75226489121c4845, 0xb3f9a8564c192864, 0x2e5ab952e50])))
      (.leaf 0xa702998a5c)) (.fork (.leaf 0x2a17431d09f)
      (.leaf 0x699962e58a11fb42890a042590204008e802e9ca6629208e00444085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x163f049c09b) (.leaf 0x6a2c0b6)) (.leaf 0xa27672f)) (.fork (.leaf 0x3d24f3f)
      (.leaf 0x64bd5c853dd3912488920))) (.fork (.fork (.fork (.leaf 0x1363316cbc5)
      (.leaf 0x5ed921547d8ff23d58084)) (.leaf 0xb982e56b9312232c689b2)) (.fork
      (.leaf 0x29f54ded36d) (.leaf
      (words [0xf726909a20294099, 0xcdd036f0c683150b, 0x7e90c8407cff33dd, 0xe5979658572521c4,
      0xb7a6a9da6b64a191, 0xb92acecae3a])))))))

/-- A part of `db7_16`. -/
def db7_16_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbd9) (.leaf 0x15f44c90953))
      (.leaf 0x2733539d4c5)) (.fork (.fork (.leaf 0x6a14bfd) (.leaf 0xff226dc9a2)) (.leaf 0x121f)))
      (.fork (.fork (.fork (.leaf 0x2b7b0534131) (.leaf 0x274837ecdbb)) (.leaf 0xa25e891)) (.fork
      (.leaf 0x14d54275007) (.leaf
      (words [0x2f04440b7028c099, 0x4a31247014d050c1, 0x240c542f10bad292, 0x63a04df83510d293,
      0x38a4dd936c48951f, 0x397a459e13a84e51, 0xae42a17a7da4368b, 0x2e60]))))) (.fork (.fork (.fork
      (.fork (.leaf 0x1aa26a81a9e6a71a9a) (.leaf 0x4eb93a44e68084)) (.leaf 0x2b975f957b3)) (.fork
      (.leaf 0x27553804dbf) (.leaf 0x2e5db3f272d423c9a9))) (.fork (.fork (.fork
      (.leaf 0x14dd2c34a69) (.leaf 0x4238f4b3a00d0e315cb1b)) (.leaf 0x25a891022d885c0dc7)) (.fork
      (.leaf 0x274148a51f3) (.leaf 0x109))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4855211)
      (.leaf 0x9cf108c299c9ad)) (.leaf 0x28a95985635)) (.fork (.fork (.leaf 0x4e1cd33)
      (.leaf 0xf71)) (.leaf 0x29d8a62))) (.fork (.fork (.fork (.leaf 0x1a7d2694927)
      (.leaf 0x2e59b3dea0ea832a08a7f29fa481d09f3748dd031a8c68)) (.leaf 0xae5eb83)) (.fork
      (.leaf 0x9cbd08b) (.leaf 0x482d00234c0d152f28a3b050c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12e90294085) (.leaf 0x2f2c084)) (.leaf 0x2cf96ac5a89)) (.fork (.leaf 0x9cb4f43)
      (.leaf
      (words [0x353cfcb1b29dc8e0, 0x97b05e994f94ded0, 0xa89a9c6a51a9264b, 0x1b3dea0fa23a7266,
      0x2e5])))) (.fork (.fork (.fork (.leaf 0x4054bdd) (.leaf 0x47d8f6336fc084))
      (.leaf 0x3820dfe37d0d2928d08cc)) (.fork (.leaf 0x202b4e0d329) (.leaf 0x4e5ca770264085))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b58ed43b48ed0)
      (.leaf 0x2e5ea8bea03539d1fa43749ad)) (.leaf 0x2e5f544d4f3)) (.fork (.fork (.leaf 0xb92cc8f)
      (.leaf 0x1931649d91b4be10134028d4434e8bdc2f4891d)) (.leaf
      (words [0x1a2c50b122c189b8, 0x4dbb3198c532eecb, 0x590103ddcf563d0, 0x427909540d102e4,
      0x4c2484920b47f90a, 0x27289c9da865939, 0xa28289ea27288e9d, 0x2e67a29a8a2])))) (.fork (.fork
      (.fork (.leaf 0x4dd49a1) (.leaf 0x11f63d8c8e1)) (.leaf 0x2b97a8be9f9)) (.fork
      (.leaf 0x17cd431501b) (.leaf 0xa8227389cb97a45e4122847dce812e9cb20293c92204bc12503340b7))))
      (.fork (.fork (.fork (.fork (.leaf 0xae0eb7d) (.leaf 0x29ff8065bf2)) (.leaf 0x2ce364ed925))
      (.fork (.leaf 0x4e34f55) (.leaf 0x2cf74d7d0883ffca63))) (.fork (.fork (.fork
      (.leaf 0x24672c54ad9) (.leaf 0x11f62f98ba6230c085)) (.leaf 0x4e413864df0ffd34c8bca)) (.fork
      (.leaf 0x5385375) (.leaf 0x179358a15bd4d693584bc51f22eec8c9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1642590163e58f163a) (.leaf 0x9b626888e1)) (.leaf 0x2e6559e5659)) (.fork
      (.fork (.leaf 0x5f04d4b) (.leaf 0x12e9)) (.leaf 0xb992e60ae52b90a8be9ff436d08f3830c56)))
      (.fork (.fork (.fork (.leaf 0xbc52974a2b) (.leaf 0xa7fdbd66f30f413b48d6f))
      (.leaf 0x59514ec4e1121c3d309ab)) (.fork (.leaf 0x4d8d1fb)
      (.leaf 0x64356444df93744db13584bf921447e8e81293c14304400f503340b702bc099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a4103d40b7) (.leaf 0x2cf76a09a7e69f1652592d0113508bda2688918))
      (.leaf 0x2b839d2672b)) (.fork (.leaf 0x2e573d9cf53) (.leaf 0x59ecf77382cd44))) (.fork (.fork
      (.fork (.leaf 0x15093264bd1) (.leaf 0x12154814085)) (.leaf 0x275e9d5274a47d91f4)) (.fork
      (.leaf 0x4e2d381) (.leaf 0x6aa1aa24eb93a84e5d3014bc4f623d789282460916))))))

/-- A part of `db7_16`. -/
def db7_16_90 : Bank ℕ :=
  .fork db7_16_88 db7_16_89

/-- A part of `db7_16`. -/
def db7_16_91 : Bank ℕ :=
  .fork db7_16_87 db7_16_90

/-- A part of `db7_16`. -/
def db7_16_92 : Bank ℕ :=
  .fork db7_16_84 db7_16_91

/-- A part of `db7_16`. -/
def db7_16_93 : Bank ℕ :=
  .fork db7_16_77 db7_16_92

/-- A part of `db7_16`. -/
def db7_16_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x1a9f3d88c93244c0a5))
      (.leaf 0x2cf34e9537f)) (.fork (.fork (.leaf 0x5774bdd) (.leaf 0xae269f8a2427283d10f42))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2eb83a8bd20b))) (.fork (.fork (.fork
      (.leaf 0x1a8704ec0b7) (.leaf 0x11f73fc8f620494085)) (.leaf 0x2b859d3e72d)) (.fork
      (.leaf 0x2e633ddcf59) (.leaf 0x167d59bd667405cf6637f8d433288a77)))) (.fork (.fork (.fork
      (.fork (.leaf 0x595d653) (.leaf 0x47ed0953fcc1250444084)) (.leaf 0x63e5791)) (.fork (.fork
      (.leaf 0x17e13824d4b) (.leaf 0x6aa1a9e64d8e0c343ca3424488cd)) (.leaf 0xb975229423ca2b)))
      (.fork (.fork (.fork (.leaf 0x3144a2b) (.leaf 0x29ff348c8c2)) (.leaf 0x59914fc4e50f5c))
      (.fork (.leaf 0x1451) (.leaf 0x29fe9ce121447f91fd47c4e81374cb142924143))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c70f1a3c60f16) (.leaf 0x54494c2482ca68))
      (.leaf 0x179d58d55bd)) (.fork (.fork (.leaf 0x328cc8f) (.leaf
      (words [0xc63488c9a2c789b8, 0xcff23d7cf563740d, 0x2c28a6a26289647e, 0x4b982b8aa83a8b6a,
      0x2e6]))) (.leaf 0xc9a3260c96))) (.fork (.fork (.fork (.leaf 0x4e3c9b7)
      (.leaf 0x11fa47d90dd428909e4248f623a00dcd3508084)) (.leaf 0xa826a03)) (.fork
      (.leaf 0x18f94225025) (.leaf 0x47dca48051412f049411103d40cd02dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2b96ae52b92ae42b8e) (.leaf 0xd6e25448cc)) (.leaf 0x652d937)) (.fork
      (.leaf 0x5374f3f) (.leaf 0x2cf79cf5228489520b47e909d36fcb0c2690111))) (.fork (.fork (.fork
      (.leaf 0x9ce4b21) (.leaf 0x166653f94fc3d8c084)) (.leaf 0x53c94e8537900934d8bce)) (.fork
      (.leaf 0x57dd325) (.leaf
      (words [0x6629889a22464085, 0x100a4000bce2f28a, 0x28108e4231016405, 0xf4dd935b48391f74,
      0x591963]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc4bef)
      (.leaf 0x97c4161)) (.leaf 0x273d53c54c5)) (.fork (.fork (.leaf 0x1aa13244bfd)
      (.leaf 0x12293fc8f633d54f44))
      (.leaf 0x27289c9921243290c83fc8f733d8cf583d58e802c409b626ac13b))) (.fork (.fork (.fork
      (.leaf 0x2cf7058413b) (.leaf 0x274859ad62b)) (.leaf 0x2b83a2ce891)) (.fork (.leaf 0x53c5009)
      (.leaf
      (words [0x1103340b7028c085, 0x91c230c14d050c1, 0xe8736f0bad26b, 0x4423908b405100a4,
      0x3a84db11f643290c, 0xe166458f162856e9, 0x9d627266ac190e59, 0xb982cf6ae42b7c]))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1be26f81bde6f71bda) (.leaf 0x11f6373cd22))
      (.leaf 0x2cfb5f857b7)) (.fork (.leaf 0x28ad37d4dc3) (.leaf 0xa892a1a9d090c7427d08f))) (.fork
      (.fork (.fork (.leaf 0x14f92c74a6d)
      (.leaf 0x9ca5a8864797b659111f7423901e3a00c572e9cb1b2c289a2238012f))
      (.leaf 0x31a8c603158ba728c08c8)) (.fork (.leaf 0x9d751f5) (.leaf 0xc0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12f04bb92ec4ba92e8) (.leaf 0xb39da6658f91f729749ad))
      (.leaf 0x28c559f5639)) (.fork (.fork (.leaf 0x13a13804d2f)
      (.leaf 0xb95ace3adf522648490c93830df7348cd0e3288b1a23808cc)) (.leaf 0x1aac65117dc))) (.fork
      (.fork (.fork (.leaf 0x1a9526e492d) (.leaf 0x2e4fb3dc9b8)) (.leaf 0xb94ece3)) (.fork
      (.leaf 0x2743431d08d) (.leaf 0x9c99a6063e57ae58a14c14814e872e9ca4826b014304bc12702dc0af))))
      (.fork (.fork (.fork (.fork (.leaf 0x13650474087) (.leaf 0x16584e093744058f4d2c40a4826a09a3))
      (.leaf 0x2e5d6aa5a99)) (.fork (.leaf 0x9d0cf5d) (.leaf 0xb3dea2c481d01734a4a7724b48e0)))
      (.fork (.fork (.fork (.leaf 0x423cc55) (.leaf 0x47ed1f63fc8f632330085))
      (.leaf 0x544150653f0a66)) (.fork (.leaf 0x272f4e0d359) (.leaf
      (words [0x103d98f633150161, 0x50a3423908840510, 0x99164358ad4fd530, 0x3a31675b90da2ce5,
      0x2a2])))))))

/-- A part of `db7_16`. -/
def db7_16_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e8a34)
      (.leaf 0x43790ca428908e40d10204059002)) (.leaf 0x191b538d461)) (.fork (.fork
      (.leaf 0x5eb4be3) (.leaf 0x28b29d24f5f)) (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2d20f))) (.fork
      (.fork (.fork (.leaf 0x246304ec0ff) (.leaf 0x59594ee4e189a8)) (.leaf 0x2e519d26741)) (.fork
      (.leaf 0x136f428d003) (.leaf
      (words [0x4304bc11102dc099, 0xc92224708c905841, 0x540d322fe8a4f28a, 0x13740dc636f0d623,
      0x36c4d611f63d60e8, 0xb97a45e4163c4df9, 0xa7fa9f664397c25e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x6425903) (.leaf 0xa89d1f6)) (.leaf 0x289f5efd79d)) (.fork (.fork
      (.leaf 0x1bc736e4d6f) (.leaf 0x11f6)) (.leaf 0xb3f68c5a262896))) (.fork (.fork (.fork
      (.leaf 0x4ba4a5d) (.leaf 0xff23d04d0e315ca34)) (.leaf 0x6a319245ef121c3d30b13)) (.fork
      (.leaf 0x64a5229) (.leaf 0xa7da9f469f9a7c69dd37a4dd93744dc53012c34a63))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4235089)
      (.leaf 0x53e146a5199456486d0273d08d643560bfc2fc0b0c29cca6726b4929)) (.leaf 0x1aad59c55d5))
      (.fork (.fork (.leaf 0x11f336fcd29) (.leaf 0x47e908b3fc8a49)) (.leaf 0x27549d4a74e))) (.fork
      (.fork (.fork (.leaf 0x1677) (.leaf
      (words [0xda2c409a82688084, 0x8d423238c5e2fe8b, 0xd20f443808dc6358, 0x2432108f40d10113,
      0x3624871212481d0d, 0xc565c53b14e24e11, 0x6a59a8e6a21a6659, 0x84a86275b9d3e72d,
      0xab96ae52b8aae1ab, 0x2cf6b3a]))) (.leaf 0xb3aeb7b)) (.fork (.leaf 0x1a9f431d031)
      (.leaf 0x9cea72e9c9122848611fa47dd02a3fe4f633d10a4f26b09a426888e1050c125)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2ff40b9) (.leaf 0x13752c24085)) (.leaf 0x2a196a85a7b)) (.fork
      (.leaf 0x64a4f59) (.leaf 0x2a029cc8f4b2c489aa))) (.fork (.fork (.fork (.leaf 0xb954b1b)
      (.leaf 0x27493d888cd)) (.leaf 0xa29a89ca2490953718c5e)) (.fork (.leaf 0x19074da52f9) (.leaf
      (words [0xac04400b9028c099, 0x4e8137d8bcb29889, 0x35535e48710163dc, 0x28c298fc59ed63f5,
      0x9d2e47]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3568d583558d54)
      (.leaf 0x3bd0ed63a18bad)) (.leaf 0x53c54df)) (.fork (.fork (.leaf 0x28ad3234c5b)
      (.leaf 0x273947dcff2)) (.leaf 0xb99ee5db946cff9cb8b10))) (.fork (.fork (.fork
      (.leaf 0x3bcc955) (.leaf 0x162a53091f647c908e3ffcff3)) (.leaf 0x2e5da2f68a5)) (.fork
      (.leaf 0x5965017) (.leaf
      (words [0x4926b014304bc111, 0x90de4370f632e9ca, 0xdb13584d0933847d, 0x65ed94fe535938a4,
      0x9fea7d9e9674b9a8, 0xb38aa17a82a]))))) (.fork (.fork (.fork (.fork (.leaf 0xa27e899)
      (.leaf 0x17cf05300a2)) (.leaf 0x29f9645590d)) (.fork (.leaf 0xb97ce0f)
      (.leaf 0xb97675b9ca5214437509f40d50163a1cca32c40b0c293c9aa))) (.fork (.fork (.fork
      (.leaf 0x17df) (.leaf 0x59114dc4000bc82f18bc423848c3)) (.leaf 0xa82a8a29ce8f532c689b2))
      (.fork (.leaf 0xaded215) (.leaf 0x12143a04a4f04440a30264085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x14945249490523948c) (.leaf 0x2a179d09a9c69e9a7069b1a666989a60))
      (.leaf 0x2b8f59e564b)) (.fork (.fork (.leaf 0x5914d45) (.leaf 0x64bd1f32c4091d2330084))
      (.leaf 0x2e67b9767549ced1fa423cf6326dc145))) (.fork (.fork (.fork (.leaf 0xa7fc9ad)
      (.leaf 0x593521147d8f442ee8a3526948c304bc084)) (.leaf 0x3508d3834b88d3)) (.fork
      (.leaf 0xae050c9)
      (.leaf 0x59194e453713884dd920e40590003518d442f28bc4298ca4f26e09a2230c099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1667053c09b) (.leaf 0x16552c54084)) (.leaf 0xa7d672b)) (.fork
      (.leaf 0x2b7f3d8cf45) (.leaf 0x16784e5d0173dc0f5e29dc8e7))) (.fork (.fork (.fork
      (.leaf 0x4dd4bc9) (.leaf 0xb962e54b38921543710353fccf673d609b826d89a82460142)) (.leaf
      (words [0x4456f94564bb80a3, 0x976c5d897585d397, 0xe797945e297805dd, 0x5f197bc5ec97a85,
      0x17e45f697d]))) (.fork (.leaf 0x2a054e15371) (.leaf 0x16673ddcf5d3824c922f04a7629c4099))))))

/-- A part of `db7_16`. -/
def db7_16_96 : Bank ℕ :=
  .fork db7_16_94 db7_16_95

/-- A part of `db7_16`. -/
def db7_16_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926)
      (.leaf 0x4d693584235001)) (.leaf 0x59654f5)) (.fork (.fork (.leaf 0x16653234bd9) (.leaf
      (words [0xcf2e9cb2029709b8, 0xf4c323cc523140b, 0x27d0953ff4f633d6, 0x8483d1f0436d0d24,
      0x7409cd967a59c135, 0x2a17a7ea892a232])))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8ba2ee75c9d3e74b481cf60))) (.fork (.fork (.fork
      (.leaf 0x1eab04940d7) (.leaf 0xa8be75b4ea136c4d6c085)) (.leaf 0x2cf59d3e72f)) (.fork
      (.leaf 0x12f14075003) (.leaf
      (words [0xa1248814304440b7, 0xcc502fd8bc129249, 0xd10f42373cc56314, 0x45e4121240d102e3,
      0xa745ec97ae5eb17a, 0x9a7246a09a7e69f1, 0x9c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x324c8c2)) (.leaf 0x272b5ecd795)) (.fork (.fork
      (.leaf 0x1a6336ecd61) (.leaf 0xb3a68b1a262896)) (.leaf 0x2e5d48a508f3d2c9a0))) (.fork (.fork
      (.fork (.leaf 0x3d5cb21) (.leaf 0xa7fca35)) (.leaf 0x519945c5148a69)) (.fork
      (.leaf 0x5965223) (.leaf
      (words [0x23ff0a7024888e7, 0x101d405901240290, 0xbf91fc425508e423, 0x4590963c57554d64,
      0x69e9a7])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ddcf73)
      (.leaf 0x9ca12143d0cb0a2c20111)) (.leaf 0x194359d55c9)) (.fork (.fork (.leaf 0x4054d47)
      (.leaf 0x2cfcb3e92183d88f4c3d20b10)) (.leaf 0x58e163658d1632))) (.fork (.fork (.fork
      (.leaf 0x53e49b7) (.leaf 0xb98da8e48a121043710353fccf673d60f442c80b1e26e09b626a0918))
      (.leaf 0x2e51a866a11)) (.fork (.leaf 0x68dd031) (.leaf
      (words [0xad2c808c304bc111, 0x903440a90163d60b, 0x7d90ca432109e423, 0x48a122648512124,
      0xa06a7fa9f66a417c, 0xa822]))))) (.fork (.fork (.fork (.fork (.leaf 0xb96ee55)
      (.leaf 0x6f6c124)) (.leaf 0x28996a1da71)) (.fork (.leaf 0x5d84ef1) (.leaf 0xf4c3d28f48)))
      (.fork (.fork (.fork (.leaf 0x2a2b) (.leaf 0x2e639d25a986a4166459816583d881430440084))
      (.leaf 0x64a191e6451029)) (.fork (.leaf 0x17ab4dbd2f1)
      (.leaf 0xa82a73848991fb47cd08d407cf5636f8d442fa0be629dc91923240a3)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3264c97) (.leaf 0x7a5c111)) (.leaf 0x29f753754db)) (.fork
      (.fork (.leaf 0x9c94c51) (.leaf 0x2e549ce92293fc8f633d10e80)) (.leaf
      (words [0xb326b49a1058c13b, 0x8c542c74b132c409, 0xd58f4236f0dba315, 0x440810023d8cf583,
      0x20f47dd0d1431503, 0x3d228489921c4849, 0x2e4eb3fecee9d])))) (.fork (.fork (.fork
      (.leaf 0x24fc8c9) (.leaf 0x2b8fa8b29f9)) (.leaf 0x2ce5a2c6897)) (.fork (.leaf 0x162d4235015)
      (.leaf 0x2ce25f497c25eb922648490204078ff33540d4a328c9ac24708d303d40a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x9cce731) (.leaf 0x3dc4f62)) (.leaf 0x22f9649d8d9)) (.fork
      (.leaf 0x2a2f382cdd3) (.leaf
      (words [0xc26dc9a0238412f, 0x8f523d08f3e3298b, 0x3210c63dd8f743d5, 0x69cd272e48512124,
      0xb7a9cfa73c9ce273, 0x2b8cae0a])))) (.fork (.fork (.fork (.leaf 0x16592c6ca73)
      (.leaf 0x11f7343cc5724648e00508085)) (.leaf 0x69e9a70699892c)) (.fork (.leaf 0x29ff486d205)
      (.leaf 0x9d2d7d25e9d20543790a2423903440c502a40a101e40590023748d23))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4e1d385) (.leaf 0x120747dc9ad)) (.leaf 0x5945647)) (.fork (.fork
      (.leaf 0x15093804d39) (.leaf 0xc8e230c084)) (.leaf 0x29ff487120b))) (.fork (.fork (.fork
      (.leaf 0x9cbc9ad) (.leaf 0xa8229f4a2327246a1565a48a4f422fa0b1d28d09a42688085))
      (.leaf 0xb95ee4d)) (.fork (.leaf 0x28c5437d097)
      (.leaf 0xa8229f49cb9214481d1fe47dd0a23d10e813748c6a31a0c5e31509ac238412f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14f1050c091) (.leaf 0x5f9cf62)) (.leaf 0x272f864616d)) (.fork
      (.leaf 0xa7d4f45) (.leaf 0x405cf632e9ca77))) (.fork (.fork (.fork (.leaf 0x2f7cbcb)
      (.leaf 0x48a11f63fc8e8036f8b212308084)) (.leaf 0xa89aa1ca849209)) (.fork
      (.leaf 0x288d4df5363) (.leaf 0x1aa8599c14d0264085))))))

/-- A part of `db7_16`. -/
def db7_16_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c7cb1d) (.leaf 0x19086419902))
      (.leaf 0x1a9753dd46d)) (.fork (.fork (.leaf 0x194b328cbef)
      (.leaf 0xa7da7399c9121247ed1f32c2c12f)) (.leaf 0xb99ee5db946cffb3d6ce99d6e74b9cb8f4a)))
      (.fork (.fork (.fork (.leaf 0x28a1050c11d) (.leaf 0x11f5)) (.leaf 0xa7fe897)) (.fork
      (.leaf 0x13ab436cfff) (.leaf 0x9d6da774eb93a84db13584bf8ca52f28bc4298ca31)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a7069b9a6c69a9a68) (.leaf 0x37ec8cc)) (.leaf 0x2a175f3d7a7)) (.fork
      (.leaf 0x374cdbf) (.leaf 0x2e5dae5ab94ae0e75c9d6e72d591108f3d10e81))) (.fork (.fork (.fork
      (.leaf 0x138d2c74a5f) (.leaf 0x48610d94238f4b3d10d0e315cb1b)) (.leaf 0x1ffe7a59d2e6f18c55))
      (.fork (.leaf 0x272948451f3) (.leaf
      (words [0xa2050c0b7028c099, 0x8b0a2998a4f26b09, 0x1a0c5e2fe8be82f2, 0x14040ff93588d223,
      0x228484120b47ed03, 0x19644535536c4d61, 0x1a7e643564c59])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x47111c247011be) (.leaf 0x12293fcc9ad)) (.leaf 0x2741597562f)) (.fork (.fork
      (.leaf 0x135d36f4d33) (.leaf 0xb3f2b8648710db3d8c085)) (.leaf 0x6aa40b9))) (.fork (.fork
      (.fork (.leaf 0x5f74919) (.leaf 0x2a1e544d4d747d8f62)) (.leaf 0xb98eb93)) (.fork
      (.leaf 0x8b65093) (.leaf 0xa82a73a5f011fa4080f563740dbc3538be82f989b7232414303a40a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x3ddc163) (.leaf 0x34ec8cc)) (.leaf 0x2b976acda85))
      (.fork (.leaf 0x3bc4edd) (.leaf 0xb3de72457553823dc4d6235088e7))) (.fork (.fork (.fork
      (.leaf 0x3ba4bad) (.leaf 0x2cf458d11f63d8cdfa36ecd22)) (.leaf 0xb982cf8ae410d93820ca0))
      (.fork (.leaf 0x1a9f4e5d301)
      (.leaf 0x9d6daa26a81a6269817d858b162854493aa4c04f6229c092824980b7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37e8df837d8df4) (.leaf 0x2a1764dd8fa)) (.leaf 0x2cf954454e9))
      (.fork (.fork (.leaf 0xadfcc8f) (.leaf 0xb3fa8b6a2a28a4a28a72f47ed1f34254ff23808df83268c90))
      (.leaf 0x2e67b976e519cca72e47dcf62))) (.fork (.fork (.fork (.leaf 0x484c9a3)
      (.leaf 0x272d48511f6436d0c83d8c8e1)) (.leaf 0xa8269fb)) (.fork (.leaf 0x179d425501d)
      (.leaf 0xb996a0a9d6e73a58a94c24eb93a84e292244810f583d54b202c68143)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa81ea05) (.leaf 0x69e9a706998919)) (.leaf 0x64ad915)) (.fork
      (.leaf 0x4864f49) (.leaf 0x2e51b3de72948948e7))) (.fork (.fork (.fork (.leaf 0x6a14b0b)
      (.leaf 0xa271015315c084)) (.leaf 0x26d09aa26808e7)) (.fork (.leaf 0xb955223)
      (.leaf 0x69dda66427d08923840b9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x545d511)
      (.leaf 0x29d8084)) (.leaf 0x2cf759e5655)) (.fork (.fork (.leaf 0x179536f4d4f)
      (.leaf 0x47cc084)) (.leaf 0x2727423cb08))) (.fork (.fork (.fork (.leaf 0xb3b49ad) (.leaf
      (words [0xa02450912230c085, 0xd2e2e98b0729209, 0xff8ff23d04d4e353, 0xa423908940090003,
      0x2f14bb922347dd0c, 0x494e253714564de9, 0x5e4167a58f95be54, 0x6c64397d25f31796,
      0x29ffa7e273e9ce9a]))) (.leaf 0x58d14cc4d911fc)) (.fork (.leaf 0xb9450c9)
      (.leaf 0x190e5e415ba53593584bf920a481509f404ce872998a4f24708e1028c085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18cf03a40af) (.leaf 0x2a06a7fa7369cb921b425cff2)) (.leaf 0x9cbe72b))
      (.fork (.leaf 0x2cf33dacf4d) (.leaf 0x1658489121c3fccf4426dc087))) (.fork (.fork (.fork
      (.leaf 0x145d2fb4bcf) (.leaf 0x12153fcc919)) (.leaf 0x5168a6b)) (.fork (.leaf 0x4e35379)
      (.leaf 0x10dc4324f673d60d152eb41430264085))))))

/-- A part of `db7_16`. -/
def db7_16_99 : Bank ℕ :=
  .fork db7_16_97 db7_16_98

/-- A part of `db7_16`. -/
def db7_16_100 : Bank ℕ :=
  .fork db7_16_96 db7_16_99

/-- A part of `db7_16`. -/
def db7_16_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf
      (words [0xca298c14304940a5, 0xf77323cc683150b, 0xd612f14829205432, 0x454454c14ead36f4,
      0x67859c566658f163, 0x2a1869d98fa5e49]))) (.leaf 0x2e634ead38d)) (.fork (.fork
      (.leaf 0x163f31acbdf) (.leaf 0x48548c3)) (.leaf 0x43790d443290a2423903440a90164030e87)))
      (.fork (.fork (.fork (.leaf 0x1bd104740c1)
      (.leaf 0xb39ab7a9cb921447dd0de428908e42290163fc8f413a009b7)) (.leaf 0x9cee731)) (.fork
      (.leaf 0x11fb424cff3) (.leaf 0x53c94e8537900a34d8bce)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167e59f167a59e1676) (.leaf 0x272904b8110)) (.leaf 0x6a057b1)) (.fork (.fork
      (.leaf 0x6454d57) (.leaf 0xb992cfcae52b8ea2311f63d7ce803740a35))
      (.leaf 0xb976a1aa8628b09d3938f4db9229482908f3da8f533238c57))) (.fork (.fork (.fork
      (.leaf 0xd6f2a6ca3b) (.leaf 0x4e313824de0ffe34b8bc6)) (.leaf 0x2ff0bf22fa0bc02eb0a2b)) (.fork
      (.leaf 0x53c5229) (.leaf 0x272853291fc4278f433a04dbe3510d302c50a772924143))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d64f53) (.leaf
      (words [0xe62f90bd22f148cd, 0x920f47c10093438b, 0x6f94f653b14db515, 0xc69d9a6c643964f5,
      0x2892a24288]))) (.leaf 0x191b592d5c9)) (.fork (.fork (.leaf 0x36f4d15)
      (.leaf 0x2b94a2da8933fc8f5f2c289a2)) (.leaf 0x4e693984e59394))) (.fork (.fork (.fork
      (.leaf 0x14d3) (.leaf 0x275b58ac1610494084)) (.leaf 0x2cf3a88ea07)) (.fork (.leaf 0x64a5025)
      (.leaf 0x4db135847ecff30494111)))) (.fork (.fork (.fork (.fork (.leaf 0xb3d6cf1)
      (.leaf 0x967c110)) (.leaf 0x273f6a65a65)) (.fork (.leaf 0x575ced3)
      (.leaf 0x2cf79d4921047ed1f629dca4f26888e7))) (.fork (.fork (.fork (.leaf 0xa2a4b21)
      (.leaf 0x191d5edd4f8538d46a4024a67)) (.leaf 0x5f117ba5ec101b3530be4)) (.fork
      (.leaf 0x5965389) (.leaf 0xa7fa9f4643d64e591163f572d02a405491d)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x317cc5d) (.leaf 0x8b8c125)) (.leaf 0x2893538d4d1)) (.fork
      (.fork (.leaf 0x7a84c5b) (.leaf 0x135a404d0003fc8f633a04084))
      (.leaf 0x2e5db3ce8a0a26a7529ce108a3da8f57))) (.fork (.fork (.fork (.leaf 0x28d48cd)
      (.leaf 0x2cf7a8b2a05)) (.leaf 0x2b8ba2d6895)) (.fork (.leaf 0x15bf407d017) (.leaf
      (words [0x31248891c23348c9, 0x4bfc2fd8bdb28eca, 0xea136c4bf9206353, 0x69dd67856e94d64,
      0xa8bdab]))))) (.fork (.fork (.fork (.fork (.leaf 0x22fe8bf22fa8be22f6) (.leaf 0x3744d0e))
      (.leaf 0x69d590d)) (.fork (.leaf 0xa7fcdd1) (.leaf 0x2e5d9ca508f3d20e87))) (.fork (.fork
      (.fork (.leaf 0x16452c34a73) (.leaf 0x47dce81343cc57)) (.leaf 0x4db13624d60a5c)) (.fork
      (.leaf 0x28a548951fd) (.leaf 0x2045))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13724dc136e4db136a) (.leaf 0x2ce6481d1f742249ad)) (.leaf 0x2a11596563f)) (.fork
      (.fork (.leaf 0x14c336ecd39) (.leaf 0x2e4ab3890c93d7cf5826e09a8)) (.leaf 0x58014c))) (.fork
      (.fork (.fork (.leaf 0x1bff26dc937) (.leaf 0x2cf7268c12f)) (.leaf 0xb3dece3)) (.fork
      (.leaf 0xa235095) (.leaf 0x47e812f049c11103d40cd02dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x13a90584085) (.leaf 0x371cd0e)) (.leaf 0x29ff6fc5be1)) (.fork
      (.leaf 0xa27cf4d) (.leaf 0x11f7323cbc529dca2b))) (.fork (.fork (.fork (.leaf 0x2ff4bc1)
      (.leaf 0x25d296f9a473564bed2c54ae22b10a35)) (.leaf 0x9d7a7549d291f1)) (.fork
      (.leaf 0x27414e3d35d) (.leaf 0xa88dab05ea97a65e917923dc00a5))))))

/-- A part of `db7_16`. -/
def db7_16_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b90ae22b80ade) (.leaf 0x191264218fe))
      (.leaf 0x192f53dd463)) (.fork (.fork (.leaf 0x18d130a4bed) (.leaf 0x27409cda72c4224dbe))
      (.leaf 0x2e67b976e51b3fecf5b3a6b954814f58))) (.fork (.fork (.fork (.leaf 0x273104e4111)
      (.leaf 0x2cfab39921b2c489a9)) (.leaf 0x2e639d6e73d)) (.fork (.leaf 0x4e24fff)
      (.leaf 0x11f72f04bad232412f)))) (.fork (.fork (.fork (.fork (.leaf 0x64bd92d)
      (.leaf 0x11f74288dd231a8125)) (.leaf 0x29f95ec57a7)) (.fork (.leaf 0x86dce0f)
      (.leaf 0xb976cffae228b6a276890a23275c487121248410c84318f733d8cc5a2c509ac))) (.fork (.fork
      (.fork (.leaf 0x13752c24a63) (.leaf 0x12273d60f4428d49a2)) (.leaf 0x6ab19445f70f6c)) (.fork
      (.leaf 0x6a45227) (.leaf 0x59413714850e8636f8db83198b142c30a76292414304bc099))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x431d0c5) (.leaf 0x9ce121b3d109ad))
      (.leaf 0x27315945629)) (.fork (.fork (.leaf 0x12f13534d33)
      (.leaf 0x11f73d8cf5c3d14e802330084)) (.leaf 0x530c113))) (.fork (.fork (.fork
      (.leaf 0x17b726ac913) (.leaf 0x2a079cf565848710143a00c512c809b726848c2)) (.leaf 0xb936b7b))
      (.fork (.leaf 0x75fd0d9) (.leaf 0x272e9c91a8669f18f95eb108d3150a4926b09a4050c0a3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x360c0d7) (.leaf 0x2b7b053012f)) (.leaf 0x2b816a85a83)) (.fork
      (.leaf 0x6a44f59) (.leaf 0xb3baceca88ea05))) (.fork (.fork (.fork (.leaf 0x357cbf7)
      (.leaf 0x136547ecdfa3738d23)) (.leaf 0xb942ce8ae010c537e0c90)) (.fork (.leaf 0x19314e3d2f9)
      (.leaf 0x13732f2c0a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x36f4db9)
      (.leaf 0xb966cf79d6d92e647191a)) (.leaf 0x2b95545d4e3)) (.fork (.fork (.leaf 0xa82cc65)
      (.leaf 0x47dcff2050c084))
      (.leaf 0xb96acf2a8268bba2a288c5961228489521247dd0d142550103fe4c5a232412f))) (.fork (.fork
      (.fork (.leaf 0x102524748e1) (.leaf 0x11f6436d08f3d8c8e1)) (.leaf 0xa31e8b3)) (.fork
      (.leaf 0x40c501d) (.leaf
      (words [0x49230c14304bc0a3, 0x11f74328f773248a, 0xb39ab06a198fa5f8, 0xaadea75b9cea4368,
      0x2e4]))))) (.fork (.fork (.fork (.fork (.leaf 0xa2f68bb) (.leaf 0x6ab4918))
      (.leaf 0x2a1164a590d)) (.fork (.leaf 0x3c5ce81)
      (.leaf 0x2e4cb3deb7c9d7a73a9c991f7431508937d0d233268c5728d08cc))) (.fork (.fork (.fork
      (.leaf 0x64c4b1f) (.leaf 0x2e583d88f3f3a00c572e98b1a)) (.leaf 0xa8928bc9d50f67)) (.fork
      (.leaf 0xb3ad21d) (.leaf 0x163c56f521447d90a0425908e42310204008ff32464111028c085))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x538d4e1) (.leaf 0x48551f6423c9b7))
      (.leaf 0x2ce55995651)) (.fork (.fork (.leaf 0x166f37fcd41)
      (.leaf 0x2a025f857c047cd09e40c10283a00dbb2c40b0a28d4084))
      (.leaf 0x167a59b951254193944338f663d8cdf837d8d3234b8c96))) (.fork (.fork (.fork
      (.leaf 0xae0c9a5) (.leaf 0x1a9064a17b648a12244058ff23d48f443a00bba2c189b526948e0230c12f))
      (.leaf 0x57214604be091f)) (.fork (.leaf 0xb3a50c9)
      (.leaf 0x272e64617c2596921448151fd40c4e8136e8d622fe8b0c2c289b7050c0b7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17a504940a3) (.leaf 0xf443238bba230812f)) (.leaf 0xa82673f)) (.fork
      (.leaf 0x2b8f3dccf45) (.leaf 0x6ac166f59994fd43190173dd8f723d98d4229dc8e7))) (.fork (.fork
      (.fork (.leaf 0x1399324cbc9) (.leaf 0x4854ff33d8cb1d2978a5d2308084))
      (.leaf 0x4688ed235a8a9a24c80c1)) (.fork (.leaf 0x2a234e8d373) (.leaf
      (words [0xa63248a7602dc099, 0xd4034c8d30348cc, 0xddcf663830e0a351, 0xc535930143710ca3,
      0x599d5c])))))))

/-- A part of `db7_16`. -/
def db7_16_103 : Bank ℕ :=
  .fork db7_16_101 db7_16_102

/-- A part of `db7_16`. -/
def db7_16_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26949a1) (.leaf 0x14ff37e0d3a299ca35))
      (.leaf 0x17b3538d459)) (.fork (.fork (.leaf 0x5d14be9) (.leaf 0xe8126dc12f))
      (.leaf 0xae0ab7a9d2e725))) (.fork (.fork (.fork (.leaf 0x4240eb)
      (.leaf 0x2a104d6121447c109f3ff4ff23d54f4536e8c5229709b82684111)) (.leaf 0x2cf79d6e735))
      (.fork (.leaf 0x13594224ffd) (.leaf 0x48a0b2026dc143)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f4d7cd) (.leaf 0x164704bc084)) (.leaf 0x274b5f3d797)) (.fork (.fork
      (.leaf 0x6a44d63) (.leaf 0x2894a24288e9cbd0953fc8a48)) (.leaf 0xf4f))) (.fork (.fork (.fork
      (.leaf 0x4224a49) (.leaf 0x12243d04d0e315ca4828d08e0)) (.leaf 0x69d990e5e99206)) (.fork
      (.leaf 0x5f05227) (.leaf 0x8599bc65259358485011003d40cd02dc0a30264085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x405d015) (.leaf 0x121b26b49a1)) (.leaf 0x1a8f593d5d3)) (.fork
      (.fork (.leaf 0x4324df9) (.leaf 0x29fba2491f63d58f412c34b0a2330084))
      (.leaf 0x653994c6529948))) (.fork (.fork (.fork (.leaf 0x59149a5)
      (.leaf 0x599965858a951253593aa4db9224423d0113fc8f5437d08e1050c084)) (.leaf 0x2e67a8bea0d))
      (.fork (.leaf 0x1a7b427d035) (.leaf 0x48290a24284125)))) (.fork (.fork (.fork (.fork
      (.leaf 0x25040cd) (.leaf 0x485412e)) (.leaf 0x29fb6a15a79)) (.fork (.leaf 0x5f4cf63)
      (.leaf 0x9cbc111))) (.fork (.fork (.fork (.leaf 0xae3cb0d) (.leaf
      (words [0x1d297c9a42330084, 0x8c542fe0bd22f20b, 0xd10e0a3580ca2317, 0xa42390303d9cf483,
      0x4c04d8930248a50d, 0xb9a8e6a19a7c53f9, 0xa29289ca2327499c, 0x52ae5ab8ea2ce8a6,
      0x2e62b976e]))) (.leaf 0x866a1908618c28)) (.fork (.leaf 0x17c74e252f1)
      (.leaf 0x29fea7d28a069c59045ed97ac5e9163f47e908c3a04dcc3510a492448113)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34ccd2d) (.leaf 0x2d80a2)) (.leaf 0x2a1f541d4d5)) (.fork
      (.fork (.leaf 0x274b323cc57) (.leaf 0x9d0273c9cda73247dd0893748d2e28ac9a22680085))
      (.leaf 0xb99ee5db946cff9cce72e3264bbb2eb49aa))) (.fork (.fork (.fork (.leaf 0xd5f249c8cd)
      (.leaf 0x2b93a8b29fd)) (.leaf 0x2cf9a306899)) (.fork (.leaf 0x5915011)
      (.leaf 0x599162b53f54c143250144048f633158c542f70ba7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d4e74f) (.leaf 0xbe524648c2)) (.leaf 0x275365158fd)) (.fork (.leaf 0xb3b4dff)
      (.leaf 0x2e5d9ca52142c40b0c293c9b7))) (.fork (.fork (.fork (.leaf 0x5eb4b0d)
      (.leaf 0xa2817bc343cc572448085)) (.leaf 0xa7ea8929ca8f3f2c289a2)) (.fork
      (.leaf 0x2a0d48a520b) (.leaf 0x56f52144054f4c3a04b0c2c28a7726b00b902bc099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13ae4eb13aa4ea13a6)
      (.leaf 0x4851210482d1fa427d096423cf423d00dd22690142)) (.leaf 0x2b8159ad64b)) (.fork (.fork
      (.leaf 0x162936e4d41) (.leaf 0x11f3358cd432330084)) (.leaf 0x28a8a282894a23272f))) (.fork
      (.fork (.fork (.leaf 0xa25c9a9) (.leaf 0xb3a54fe53f14ed)) (.leaf 0xb97ee59)) (.fork
      (.leaf 0xa8450a1) (.leaf 0x164653793764838f3e268899e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16290444099) (.leaf 0x6aa40b6)) (.leaf 0xa25e735)) (.fork (.leaf 0xa89cf71)
      (.leaf 0x58a94c247d91f447c908e3ffcff3))) (.fork (.fork (.fork (.leaf 0x135b314cbc7)
      (.leaf 0xa80921547d8ff23d58c662c7c084)) (.leaf 0xb3eacf0b39921b2c489aa)) (.fork
      (.leaf 0x28b74e7d363) (.leaf 0x2b8eade9aa764a191e59796585725213407cff33d109a40294099))))))

/-- A part of `db7_16`. -/
def db7_16_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f4cbd1) (.leaf 0x1a545e10ae3))
      (.leaf 0x273153a54c1)) (.fork (.fork (.leaf 0x1a7b319cbfd)
      (.leaf 0x2a10a8229fc6a19226487121247d90a33d60f443748c662c80a4926e09a4))
      (.leaf 0xb99ee5db946cffb3d6ce99d2e72e))) (.fork (.fork (.fork (.leaf 0x4e412f)
      (.leaf 0x2b7f9d2272d)) (.leaf 0xa25e88d)) (.fork (.leaf 0x14c3422d009)
      (.leaf 0x29f6a2812284851210482ce81315c12f)))) (.fork (.fork (.fork (.fork (.leaf 0x6a3da8d)
      (.leaf 0x135b0440084)) (.leaf 0x2b7d5f357af)) (.fork (.leaf 0x274b37e4dbd)
      (.leaf 0x2e5dae3921c4370ff33dc4ca6269012f))) (.fork (.fork (.fork (.leaf 0x535ca69)
      (.leaf 0x10d83fccf4b3a00d0e315cb1b)) (.leaf 0x18ec63898d86338d59)) (.fork
      (.leaf 0x273948951f1) (.leaf 0x21ad))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x484520f)
      (.leaf 0x27419caa7246a09a7c699d4c348a0dbc36e8c5431489b826b40b7)) (.leaf 0x28a3596d633))
      (.fork (.fork (.leaf 0x4dfcd2d) (.leaf 0xf63)) (.leaf 0xb3c413b))) (.fork (.fork (.fork
      (.leaf 0x698c929) (.leaf 0xae590dc3d88f553d2ce803838ca6)) (.leaf 0xae3eb7d)) (.fork
      (.leaf 0x9cb508d) (.leaf
      (words [0x49230c1430334085, 0xca231a0be82f28a, 0x82d08b4008ff936f, 0xe4ea136c4d612fe4,
      0x90e58f162854453a, 0x275b9d61]))))) (.fork (.fork (.fork (.fork (.leaf 0x4854131)
      (.leaf 0x4dcc085)) (.leaf 0x2cfb6ac5a87)) (.fork (.leaf 0x9c94f41) (.leaf 0xb3dea2c9d68a68)))
      (.fork (.fork (.fork (.leaf 0x4004bc9) (.leaf 0x11f636f8d2328d0085))
      (.leaf 0x3820dfe37d0d2328d08cc)) (.fork (.leaf 0x20034d7d325)
      (.leaf 0x167a59e0a770264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x383ce0b)
      (.leaf 0x2e5f9cdd21b47d91f4423cff32c489aa)) (.leaf 0x2e5954354f9)) (.fork (.fork
      (.leaf 0xb3dcca5) (.leaf 0x4094d59)) (.leaf 0xb1c2c48b08))) (.fork (.fork (.fork
      (.leaf 0x1357) (.leaf 0x2cf6a85d22648510c93d8cdbc31a0a4826dc110)) (.leaf 0x2b8ba88e9fd))
      (.fork (.leaf 0x5f1d01f) (.leaf 0x29f4a23273859614c14e20f4c3a049b7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2b82ae02b7eadf2b7a) (.leaf 0x9714c2e)) (.leaf 0x64b591f)) (.fork
      (.leaf 0x4e0cf4b) (.leaf 0x135b42310883ffca63))) (.fork (.fork (.fork (.leaf 0x21892c24ac3)
      (.leaf 0x643cd6024748cd)) (.leaf 0x48a121e4850ff934a0bc0)) (.fork (.leaf 0x535536d)
      (.leaf 0x4d6cc502eec8c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x58d5633)
      (.leaf 0x26dc8e0)) (.leaf 0x2e5959c565d)) (.fork (.fork (.leaf 0x5eecd4d) (.leaf 0x1343))
      (.leaf 0x2e67b9767319cb6726485108f))) (.fork (.fork (.fork (.leaf 0xb97c9b5)
      (.leaf 0xa7fdbf36f30f413b48d6f)) (.leaf 0x59494ea4e0921a3d289a9)) (.fork (.leaf 0x43650cf)
      (.leaf 0xdd23730dbe36e0d15)))) (.fork (.fork (.fork (.fork (.leaf 0x1a1903340b7)
      (.leaf 0x405cf5e3d74084)) (.leaf 0x2b839d2e729)) (.fork (.leaf 0x2e4b3d7cf59)
      (.leaf 0x2ced434cf673d60f563d10f42))) (.fork (.fork (.fork (.leaf 0x53c4bd1)
      (.leaf 0x48551fa26dc085)) (.leaf 0x2a08a7ea9f6a7d10a1)) (.fork (.leaf 0x4e2537f)
      (.leaf 0x6acd67b4320ffe3dc4d0f29d8a7124b4099))))))

/-- A part of `db7_16`. -/
def db7_16_106 : Bank ℕ :=
  .fork db7_16_104 db7_16_105

/-- A part of `db7_16`. -/
def db7_16_107 : Bank ℕ :=
  .fork db7_16_103 db7_16_106

/-- A part of `db7_16`. -/
def db7_16_108 : Bank ℕ :=
  .fork db7_16_100 db7_16_107

/-- A part of `db7_16`. -/
def db7_16_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0xc8e2eb41430264085))
      (.leaf 0x2e4f4e5d38d)) (.fork (.fork (.leaf 0x162b315cbdf)
      (.leaf 0xb3bacecb3a28b6a276898a2592193d8cb14)) (.leaf 0xdc9))) (.fork (.fork (.fork
      (.leaf 0x1aa905640b9) (.leaf 0x9cb921847dcf633d50e8026dc9a0)) (.leaf 0x2b939d6e729)) (.fork
      (.leaf 0x405cff9) (.leaf 0xb952cec59e9678405cf763dc8f693454a77)))) (.fork (.fork (.fork
      (.fork (.leaf 0x599d665) (.leaf 0x26e48cc)) (.leaf 0x649d7b7)) (.fork (.fork
      (.leaf 0x63d4d59) (.leaf 0xb992b82a7e289547d8f583a00dfa2c78b1c2c289a8))
      (.leaf 0x2e5d48a508f268c8c9))) (.fork (.fork (.fork (.leaf 0xd33297ca3b)
      (.leaf 0xa7fced435bcd0e26848cd)) (.leaf 0x59f95164eb8f76)) (.fork (.leaf 0x5375213)
      (.leaf 0x121447f51f13a18d442f70a49050c11002dc0a30264085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d38f4c3d28f48) (.leaf 0x2a0853e54db3d50f5226d89b4)) (.leaf 0x17cd59955bb))
      (.fork (.fork (.leaf 0x357cd0f) (.leaf 0xb3ceb8ca88a8a19cdd0d1)) (.leaf 0x11fe47f11fa)))
      (.fork (.fork (.fork (.leaf 0x516c91f) (.leaf 0x47d90dd4248ff33d88d0e))
      (.leaf 0x2ce9a866a07)) (.fork (.leaf 0x6455025)
      (.leaf 0xa89a75e9d7163c58ad21443290c43a1cbc82eb48c3051412f0444099)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb3a6ce5) (.leaf 0x1fff36e4d6e)) (.leaf 0x272b6a0da65)) (.fork
      (.leaf 0x53e4f59) (.leaf 0xb976e51b3deb7f59716584048f673508bda29dc8e7))) (.fork (.fork (.fork
      (.leaf 0xa254b0d) (.leaf 0x2a0d428cff22ee8b07)) (.leaf 0x598165659310113518bde)) (.fork
      (.leaf 0x5925379) (.leaf 0x47ccbc723240a30264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3154c51) (.leaf 0x912c125)) (.leaf 0x275354354c5)) (.fork (.fork
      (.leaf 0x6f84c6b) (.leaf 0x2a0f9cd922847dd0893d0ce8136e8d0f3148143))
      (.leaf 0xb946a1aa862a09))) (.fork (.fork (.fork (.leaf 0x2e5f058c143) (.leaf 0x2e67a8b2a0d))
      (.leaf 0x2b8ba2f688d)) (.fork (.leaf 0x150d434d00b)
      (.leaf 0x11f7058414d050c12f049411103d40c102dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x200680120028001ffe) (.leaf 0x4234e80)) (.leaf 0x2e635f857c1)) (.fork
      (.leaf 0x28c53834dc7) (.leaf 0x2a269d790c7423ce87))) (.fork (.fork (.fork (.leaf 0x574ca77)
      (.leaf 0x121547dd0973a04d0f315cb20)) (.leaf 0x42710924220e8129208e0)) (.fork
      (.leaf 0x289948651fb) (.leaf 0xee1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x132c4ca93284c99324) (.leaf 0x69991f729749ad)) (.leaf 0x2a03593d643)) (.fork (.fork
      (.leaf 0x13af382cd33) (.leaf 0x3fccdbe2380085)) (.leaf 0x2a06a27a7363d24b16))) (.fork (.fork
      (.fork (.leaf 0x251c933) (.leaf 0x2e4eb3dd2253514a5f26d0084)) (.leaf 0xb97ecfb)) (.fork
      (.leaf 0x2755434508f) (.leaf
      (words [0x522eb49ac248812f, 0x508a40c4f423a04c, 0xe21228485120547f, 0xe643979059614c14,
      0x29f49ce272]))))) (.fork (.fork (.fork (.fork (.leaf 0x138304ec087) (.leaf 0x162b0440085))
      (.leaf 0x801dbcf)) (.fork (.leaf 0xa234f45)
      (.leaf 0xae52b8aa7f68929d2d21248412073d10f422c289a2))) (.fork (.fork (.fork (.leaf 0x434cc9b)
      (.leaf
      (words [0x1e2c30b0a2924a35, 0x8e023588c9a2fb8b, 0xd9cf583d58f443d0, 0xe64711f643490303,
      0xaac6a19a8464b191, 0x22b84a83a8b69d39, 0x2b8eae]))) (.leaf 0x5f997dc5f48918)) (.fork
      (.leaf 0x27374dfd35b) (.leaf 0xa31275c69d993e63f97dd4814f713d8c0af))))))

/-- A part of `db7_16`. -/
def db7_16_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66)
      (.leaf 0x28a6a29289948a5219)) (.leaf 0x192753b5461)) (.fork (.fork (.leaf 0x17cd3234be3)
      (.leaf 0x2cecb38921d)) (.leaf 0x2e67b976e51a2e92054378e87))) (.fork (.fork (.fork
      (.leaf 0x25f10584107) (.leaf 0x539c9a8)) (.leaf 0x2e5d9d4e73f)) (.fork (.leaf 0x4ded003)
      (.leaf
      (words [0x4304bc111028c085, 0x4a4828ac9a405341, 0x454c922f70bc82f0, 0x84db120b3a00d4e3,
      0xa1759e166459393a, 0xb3da]))))) (.fork (.fork (.fork (.fork (.leaf 0x647591b)
      (.leaf 0xa7d1228489921c47d90a24270ff2)) (.leaf 0x28a75f1d7a1)) (.fork (.fork
      (.leaf 0x200536f4d8d) (.leaf 0xb0c)) (.leaf 0xae32b8248512123dccb0c269012f))) (.fork (.fork
      (.fork (.leaf 0x4d94a5f) (.leaf 0x47dd0c53d04d0e315cba6)) (.leaf 0x6a5192c5f112243d50b1d))
      (.fork (.leaf 0x69f5213) (.leaf 0x4d65214404ce86293c11003d40cd02dc0a30264085))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x425d095) (.leaf
      (words [0xad2c20a3426b48cc, 0xf4236f8d293238b, 0x85108c40810023d1, 0xf4df535c488d21b4,
      0x9f8a29a8a04e6938, 0x32ceeb39ab92a8b6, 0xb9]))) (.leaf 0x2727591d629)) (.fork (.fork
      (.leaf 0x48a4d29) (.leaf
      (words [0x4537e0d302c68a73, 0x10c74008f553d30f, 0xda13044c092f8484, 0xe4e5538e4e113824,
      0x921642164857015b, 0x2673a6a79a8f6a0d, 0xa2928a0a2668959d, 0xb962e54b942a06])))
      (.leaf 0x4d94087))) (.fork (.fork (.fork (.leaf 0x5e74915) (.leaf 0xb99e75b9cb508f314c9b7))
      (.leaf 0xb3deb97)) (.fork (.leaf 0x6f1d08b) (.leaf 0x43790d83ddce873280bad)))) (.fork (.fork
      (.fork (.fork (.leaf 0x329c163) (.leaf 0x164504b8084)) (.leaf 0x6a1da83)) (.fork
      (.leaf 0x69f4f41) (.leaf 0xb3facf4b3a9219))) (.fork (.fork (.fork (.leaf 0xb99cb21)
      (.leaf 0x28a99cbd21447d8f63)) (.leaf 0xa832a02a7e109f3738c66)) (.fork (.leaf 0x191b4ded2fb)
      (.leaf 0xa8bea186ac1a775170a66298c92804940b9028c085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x358cd61) (.leaf 0x93e24f093a)) (.leaf 0x2b7b53fd4e5)) (.fork (.fork
      (.leaf 0xa7e4c67) (.leaf 0x11f73fc8a49)) (.leaf 0x2e67b976e51b3fcf56))) (.fork (.fork (.fork
      (.leaf 0x3d5c9b9) (.leaf 0x58fd1f647c90a3423908b405100a3ffcff3)) (.leaf 0x2e61a3068a3))
      (.fork (.leaf 0x16714345013) (.leaf
      (words [0x2f04940b702bc099, 0xca4f28c49a424b01, 0x158c522f90bde2e9, 0xa3a04dbc3540d323,
      0x79056f536c4d6120, 0xb27269c91a605e91, 0x29f49c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa2a68a7) (.leaf 0x24a4918)) (.leaf 0x2a07647d90d)) (.fork (.leaf 0x400ce87)
      (.leaf 0xb976cf648510dd40d4e872c40b0c293c9b626808e7))) (.fork (.fork (.fork (.leaf 0x6474b0b)
      (.leaf 0xb3a921c43790c83fccf633298161)) (.leaf 0xa8228a09ce0f57)) (.fork (.leaf 0xae55213)
      (.leaf 0xa7fa9f45e9120b4284ff93588d5a3560d4e2c800b9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53454cb) (.leaf 0x47d908f3d8ca2a)) (.leaf 0x596d651)) (.fork (.fork
      (.leaf 0x5974d43) (.leaf
      (words [0x1326e091d05300b7, 0xcd603438bf82e98b, 0xc10294048ff23d9, 0xc595965057551f64,
      0x8b66aa5a8e652d79, 0x2]))) (.leaf 0xb976b88adf2b7a9cb52154338f633d10c96))) (.fork (.fork
      (.fork (.leaf 0x2a29) (.leaf 0xae3164a591137a48a12244848f443d08d0e2eeca3523808c304bc084))
      (.leaf 0x57014584bc0913)) (.fork (.leaf 0xae3d0db) (.leaf 0x13644d8935a4d60a63)))) (.fork
      (.fork (.fork (.fork (.leaf 0x175f037c0a3) (.leaf 0x9d2cdf636f0d4334c8084))
      (.leaf 0xa7fe737)) (.fork (.leaf 0x2b8f3ddcf3f) (.leaf 0x4324df837d8c8e))) (.fork (.fork
      (.fork (.leaf 0x4e2cbc5) (.leaf 0x121547d90352c74a6824608cc)) (.leaf 0xff834a0bc0)) (.fork
      (.leaf 0x2a0f4e3d371) (.leaf 0xade9667489921c3834e0a3518d4029d8099))))))

/-- A part of `db7_16`. -/
def db7_16_111 : Bank ℕ :=
  .fork db7_16_109 db7_16_110

/-- A part of `db7_16`. -/
def db7_16_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x47dcff93ddca660494085)) (.leaf 0x1793531d459)) (.fork (.fork (.leaf 0x16753264bdf)
      (.leaf 0xa24288c9c90ff23d8cf443168b0c26dc085))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2e8bba2311fc))) (.fork (.fork (.fork
      (.leaf 0x200904740df) (.leaf 0x58a935e47d91f22eec8c2)) (.leaf 0x2cf99d6e72f)) (.fork
      (.leaf 0x4c1d003) (.leaf
      (words [0xc9053412f03340a3, 0x8bc72eb4a4928ac8, 0x8891f737e0d0f2f8, 0x2599165a53092284,
      0x72e6ac1a9c6a197c, 0x2e4cb3da]))))) (.fork (.fork (.fork (.fork (.leaf 0x17c85f197c45f097c0)
      (.leaf 0x2a74a2a)) (.leaf 0x27375ef5795)) (.fork (.fork (.leaf 0x1a7b373cd65)
      (.leaf 0x2a08a29a8a5a2551f6428ce80)) (.leaf
      (words [0x522e9cb1626d89a1, 0xcf493808dd23730c, 0xde520f47c109f423, 0xa24a73658f94d64,
      0xb9769faa7da8b])))) (.fork (.fork (.fork (.leaf 0x101129c4a49) (.leaf 0xa7fcd0f))
      (.leaf 0x68d98ce5d98ac5)) (.fork (.leaf 0x5eb5211)
      (.leaf 0x2cf6596962e40510104000e872c50b0c29dca4f26b08e1050c085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x403100a4021006) (.leaf 0x272b3d00f3e)) (.leaf 0x1a7959055d5)) (.fork
      (.fork (.leaf 0x40d4d63) (.leaf 0x4ea13784dd92283d88f563d24e0c34c0d2e3438ca43288b0d26e0110))
      (.leaf 0x5f497d05f397cc))) (.fork (.fork (.fork (.leaf 0x5774935)
      (.leaf 0xff33294bc62eec8e0230c084)) (.leaf 0x2e5ba896a0f)) (.fork (.leaf 0x1a674235033)
      (.leaf 0x53591f647d11f2423908b405100a3ffcff32f20bad230c111)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb996e61) (.leaf 0x273d0508110)) (.leaf 0x28c76adda6d)) (.fork (.leaf 0x5edcf4d)
      (.leaf 0x5edc0a3))) (.fork (.fork (.fork (.leaf 0xae14b07) (.leaf 0x103240c0e81))
      (.leaf 0x6a41a8669f1033)) (.fork (.leaf 0x17bf4e152ef)
      (.leaf 0x121c47c508d3d8ce863510d142f04a772324113)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x329cca3) (.leaf 0x75fc161)) (.leaf 0x2a0953dd4d5)) (.fork (.fork
      (.leaf 0x9cbcc57) (.leaf 0x9ce14dc48a109f4048ff23d8cf563d30f443d08b1e28d08e1050c084))
      (.leaf 0x2e67b976e51b3fe7339cb8dfe3288c992eecbad26a88d3))) (.fork (.fork (.fork
      (.leaf 0x324c8c9) (.leaf 0x275e9d7274f47d91f3)) (.leaf 0x2cf3a2f6897)) (.fork
      (.leaf 0x163f427d013) (.leaf 0x47dcf633a04a4f232414d050c12f049411103d40cd02dc0a30264085))))
      (.fork (.fork (.fork (.fork (.leaf 0x9cfe73b) (.leaf 0x4854bba)) (.leaf 0x272964558f9))
      (.fork (.leaf 0xae3ce0d) (.leaf 0x272c699921547c908f40a901c))) (.fork (.fork (.fork
      (.leaf 0x59d4a77) (.leaf 0x3a00d0f315c085)) (.leaf 0x860217685b0efb2b1095c)) (.fork
      (.leaf 0x2a0948a5205) (.leaf 0x4df92144054f4c3a04b202c30a4f26d8099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4e5d395) (.leaf 0x58fd4f0482d08f2f48bce2c30a6628ec9b7))
      (.leaf 0x5965647)) (.fork (.fork (.leaf 0x15d53594d43) (.leaf 0xbc9))
      (.leaf 0x2a0ca28288c9d0273e9cf272e428108c4228e81))) (.fork (.fork (.fork (.leaf 0x2747)
      (.leaf 0x4e5935a2978084)) (.leaf 0xb97ee4d)) (.fork (.leaf 0xa7fd09f) (.leaf
      (words [0x903174bde2f709b5, 0xcf543714d4434bcc, 0x3d122447f10c7404, 0x3b941664593564a5,
      0x2e5]))))) (.fork (.fork (.fork (.fork (.leaf 0x15e10334099) (.leaf 0x15bb028c084))
      (.leaf 0x2cfb97ce5cb)) (.fork (.leaf 0xa824f53) (.leaf 0xa24d37b4d91362))) (.fork (.fork
      (.fork (.leaf 0x4c1cbc5) (.leaf 0xa8097b648551f63fc8b1e)) (.leaf 0xae5ab8cae092112c309a4))
      (.fork (.leaf 0x28a14e35363) (.leaf
      (words [0x563150bdc298c14f, 0xdbc34c8d3031a0c, 0xfccf663d60e09374, 0x747e91f743690d23,
      0x28c19d6d66])))))))

/-- A part of `db7_16`. -/
def db7_16_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f1cbc5) (.leaf 0x20127ff8ef3))
      (.leaf 0x535d4c3)) (.fork (.fork (.leaf 0x1a63315cbfd)
      (.leaf 0x1a825ec93784dd12f948492103d08b09))
      (.leaf 0x2e67b976e51b3a6b949d727599d2e7243d8cf4c))) (.fork (.fork (.fork
      (.leaf 0x2a090514125) (.leaf 0x2748432508d)) (.leaf 0xa8268a1)) (.fork (.leaf 0x146d40d5009)
      (.leaf 0x163c58a120a3748c662eeca3104bc1250444085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a846a09a8069f9a7c) (.leaf 0x383c160)) (.leaf 0x5edd7ad)) (.fork (.leaf 0x9cbcdbf)
      (.leaf 0xb3facfab3daa26a80a9fea3168969d6e732423c9a9))) (.fork (.fork (.fork (.leaf 0x4e84a5f)
      (.leaf 0x436508e3d2cd0e315cb1b)) (.leaf 0x204e7b99d7e7058ca5)) (.fork (.leaf 0x272f486d1f1)
      (.leaf 0x58f15ba47c4e8704400b7028c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x47f51fb) (.leaf 0x9cf11fb47c108c299c9ad)) (.leaf 0x275b59ed62b)) (.fork (.fork
      (.leaf 0x13713744d31) (.leaf 0xb3a921c4320f63)) (.leaf 0x9794107))) (.fork (.fork (.fork
      (.leaf 0x1919268491f) (.leaf 0x2ce9ae359295efd6605951516538530248710093d30d3a2f48a5f26cc142))
      (.leaf 0xae1eb7d)) (.fork (.leaf 0x976d0c7) (.leaf
      (words [0xac29249a403040a3, 0xf4c3a18dbc3150b, 0x85120b47e909e423, 0x46a19a7c64357ac4,
      0x9fea7d28a09cea72, 0xa82a]))))) (.fork (.fork (.fork (.fork (.leaf 0x426411d)
      (.leaf 0x53fc14c)) (.leaf 0x2ce36a75a8b)) (.fork (.leaf 0x8064ef5)
      (.leaf 0x2cf79d6e7389c9162d4db93644d6ca7729748e0))) (.fork (.fork (.fork (.leaf 0xf5d3234ba7)
      (.leaf 0xa7d288c47d90c83d8cf563238bbb2308085)) (.leaf 0xb982cf8ae410df3820ca0)) (.fork
      (.leaf 0x1bcb4d75307) (.leaf 0x3d88a770264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3804dff) (.leaf 0x14e747f0ff92c349ad)) (.leaf 0x2e5154054f7)) (.fork (.fork
      (.leaf 0xae5cca7) (.leaf 0x9d6d08a3fc8e812924085)) (.leaf 0xbd5))) (.fork (.fork (.fork
      (.leaf 0x4bbc919) (.leaf 0x1374427cff329981430440084)) (.leaf 0x2b8ba8969f5)) (.fork
      (.leaf 0x5ecd021) (.leaf
      (words [0x4826b08c304bc125, 0x8f722e9cb202998a, 0xe2136c4d611f740a, 0x8596163c54494c24,
      0x7389cb994a63e967, 0xa8bea089d6e]))))) (.fork (.fork (.fork (.fork (.leaf 0xa846a0f)
      (.leaf 0x2a04a2727343d24b14)) (.leaf 0x2b8b6515915)) (.fork (.leaf 0x4ca4ef1)
      (.leaf 0x2cf79ca4c55))) (.fork (.fork (.fork (.leaf 0x6a5cb1f)
      (.leaf 0x275a43210a2427909540d10163a008e0)) (.leaf 0x3d48f483cf8e873438ba6)) (.fork
      (.leaf 0xb995227) (.leaf 0x5e411f324480a3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15de57715da57615d6) (.leaf 0x437ca48)) (.leaf 0x2e5159ad65f)) (.fork (.fork
      (.leaf 0x17a93744d4f) (.leaf 0x10924228084))
      (.leaf 0x2e60b95a74b9cee726489508f3240c8e26d09b2))) (.fork (.fork (.fork (.leaf 0xb92c9b9)
      (.leaf 0x2e50a7fcf5436f0d6e3510d3034b8d0f315cab829209a525408e0))
      (.leaf 0x59314e44df12143d1099f)) (.fork (.leaf 0xb97d0db) (.leaf
      (words [0xa72998a480444085, 0xf563d10f423a00b, 0x2810964081002400, 0xe58a14f047ed0a24,
      0x699964e591162]))))) (.fork (.fork (.fork (.fork (.leaf 0x192304ec0af)
      (.leaf 0xb3dace23fccf583d50e802c34143)) (.leaf 0x9ce672b)) (.fork (.leaf 0x2e4b3d8cf53)
      (.leaf 0x167053f5397489101729dc8e1))) (.fork (.fork (.fork (.leaf 0x14d53194bcf)
      (.leaf 0x12152464084)) (.leaf 0xa8968ba9d48f6c)) (.fork (.leaf 0x2b834e5d37d)
      (.leaf 0x10c92e9c1430264085))))))

/-- A part of `db7_16`. -/
def db7_16_114 : Bank ℕ :=
  .fork db7_16_112 db7_16_113

/-- A part of `db7_16`. -/
def db7_16_115 : Bank ℕ :=
  .fork db7_16_111 db7_16_114

/-- A part of `db7_16`. -/
def db7_16_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23988e0) (.leaf 0x6ac9ab03294bfb))
      (.leaf 0x56ed453)) (.fork (.fork (.leaf 0x594cbdb) (.leaf 0x1215)) (.leaf 0xa8b920b))) (.fork
      (.fork (.fork (.leaf 0x1d4304940cd) (.leaf
      (words [0x344040f62299c085, 0x10d243210c743110, 0xe7d3944d611f2437, 0xb545550253fd3ab4,
      0x275]))) (.leaf 0x2ceb9d2672f)) (.fork (.leaf 0x4324ff9) (.leaf 0x405cf5e34a0a77)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5e5d793) (.leaf 0x2f4c8c2)) (.leaf 0x6a657c9)) (.fork (.fork
      (.leaf 0x194b382cd57) (.leaf 0x10a24278e80))
      (.leaf 0x2e5da88a8a49cf14e448a5211432108f3fc8f563d30f4226a09a4))) (.fork (.fork (.fork
      (.leaf 0x383ca3b) (.leaf 0xa7fc084)) (.leaf 0x4c092f84bb8a5d)) (.fork (.leaf 0x58fd207)
      (.leaf 0x9c9d79a485101c3a18db82c30a4926e09a4050c11002dc0a3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d8cf61) (.leaf 0xb972e5aae2964f53850d13808c9a)) (.leaf 0x192f597d5c9))
      (.fork (.fork (.leaf 0xf6737fcd0f) (.leaf 0xa83aa0aa7ea8939ce17b04378ff23488d0f2c34a48))
      (.leaf 0x53694d853594d4))) (.fork (.fork (.fork (.leaf 0x539c9ab)
      (.leaf 0x1aa959c55d53d9cba7)) (.leaf 0x2cffa8b6a05)) (.fork (.leaf 0x1943434d029) (.leaf
      (words [0x2204bc11103d4099, 0xc542f28a4826e09, 0x8a11f63fc8f4431a, 0xe4dd936c4d612fe4,
      0x790596163c4e2137, 0xfa9f69ce1a745e91, 0x2a08a7]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xb3fecfd) (.leaf 0x57d4085)) (.leaf 0x275b6acda63)) (.fork (.leaf 0x5964f55)
      (.leaf 0xb3dd6294d9121147d90c540510124024fff2c28a7726e49a2))) (.fork (.fork (.fork
      (.leaf 0xa7fcb15) (.leaf 0x530935a47d8f630494084)) (.leaf 0x5f217be5ed10213540be8)) (.fork
      (.leaf 0x59c53a1) (.leaf
      (words [0x82f28a622974085, 0x90144000f713a04e, 0x28108e40d102a405, 0xf4d7520b43710ca4,
      0xa3157e759ed3a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3248c903238c8c)
      (.leaf 0x4c94087)) (.leaf 0x28b353fd4d1)) (.fork (.fork (.leaf 0x201d)
      (.leaf 0x2a0ea27a7409cb909f4224ff23d58e813748dcc36e0d2331a0085))
      (.leaf 0xb99ee5db946cff9cc8f562c549aa))) (.fork (.fork (.fork (.leaf 0x2f748c9)
      (.leaf 0x2e519d2273f)) (.leaf 0x2b95a316895)) (.fork (.leaf 0x575d013) (.leaf
      (words [0xf502dc0a30264085, 0xc14304bc12504440, 0xf28bc4293ca31234, 0x2482ce8134a4be52,
      0xab05e996784ea122, 0x9d61]))))) (.fork (.fork (.fork (.fork (.leaf 0x9ca6727)
      (.leaf 0x317cba6)) (.leaf 0x6a4592f)) (.fork (.leaf 0x2a1737dcdcf)
      (.leaf 0x2e5db3bab8637f8c96))) (.fork (.fork (.fork (.leaf 0x16512c44a71)
      (.leaf 0x14f048a101436f8bbb2384085)) (.leaf 0x590963858b8a76)) (.fork (.leaf 0x29f7483d205)
      (.leaf 0xa81a9fe9cba72448a121447dd0a03a04143))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4ded379) (.leaf 0xb99675447dcf5332849ad)) (.leaf 0x2a1959a5643)) (.fork (.fork
      (.leaf 0x5374d3b) (.leaf 0x43248cd)) (.leaf 0x10de43290a2423903440a90204059002))) (.fork
      (.fork (.fork (.leaf 0x20212684951) (.leaf 0x273848a4f633d489b5)) (.leaf 0xb3feced)) (.fork
      (.leaf 0xa285095) (.leaf 0x2a08a28273948509ac238412f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14b5041c091) (.leaf 0x16670530085)) (.leaf 0x2893809600f)) (.fork (.leaf 0xa2d4f67)
      (.leaf 0xb3dab8e3ddcf553a1c8e1))) (.fork (.fork (.fork (.leaf 0x4854bc1)
      (.leaf 0xa842a08a7f1a86489921c485121247d90a33d60f443748c662c80a4926e09a4))
      (.leaf 0xa3028b6a2b11fd)) (.fork (.leaf 0x27554e9535b)
      (.leaf 0x1a7663e97aa5e9d6674dbd35848150a23d88a71053412504440a5))))))

/-- A part of `db7_16`. -/
def db7_16_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c58b142c48b10) (.leaf 0x920247891c))
      (.leaf 0x1a83539546b)) (.fork (.fork (.leaf 0x6454bf1)
      (.leaf 0xa822a069ce272e48a11f73a0412f))
      (.leaf 0xb99ee5db946cfab3c2ce9ae568969d227389cd272e4894f603d30b11))) (.fork (.fork (.fork
      (.leaf 0x274f055c111) (.leaf 0x57340b7)) (.leaf 0xa7d688d)) (.fork (.leaf 0x1397432d003)
      (.leaf
      (words [0x92c188c3050c12f, 0x12144008ff33d10b, 0x9196444de1376487, 0xadf1678599164e5,
      0x2e4eb932b9]))))) (.fork (.fork (.fork (.fork (.leaf 0x194e653194a6521946)
      (.leaf 0x3564a34)) (.leaf 0x2a0d5f157a7)) (.fork (.leaf 0x9694dbd)
      (.leaf 0x423d0164040f773830dba3518c512f28bc4))) (.fork (.fork (.fork (.leaf 0x137f2c4ca63)
      (.leaf 0xa816a029d711f643650d23d2ce803438ba626a4111)) (.leaf 0x3bd0eea3b80ed63a18bad)) (.fork
      (.leaf 0x1d3947ed1ad) (.leaf 0xa8229f69c9179d485121247ed1f34058f572c50a76292412f028c099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x43790dc43690d8)
      (.leaf 0x2e4eb93274b9cf273a9ce14ff53e54c3)) (.leaf 0x2739596562b)) (.fork (.fork
      (.leaf 0x4cd4d33) (.leaf 0xb952cec6ac1a9c6a39a8659bd0d343290163fcca4802dc084))
      (.leaf 0x544c163))) (.fork (.fork (.fork (.leaf 0x17c926e4915)
      (.leaf 0x53011f029c81240444085)) (.leaf 0xb956b8d)) (.fork (.leaf 0x80ed0c7)
      (.leaf 0x5eb162b56e9020406900236f0d4434c0d152fa0bca239c8c9028c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3bac0d7) (.leaf 0xa294142)) (.leaf 0x2b856a9da85)) (.fork (.leaf 0x6f34ed7)
      (.leaf 0x4dd50022988085))) (.fork (.fork (.fork (.leaf 0x2f2cbad)
      (.leaf 0x2ceba80a72447ed1f63fc8f6336f8dbc34888c2)) (.leaf 0xb95aceeae190cf37f8c96)) (.fork
      (.leaf 0x1a774dbd301) (.leaf 0xa30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x371cdc5) (.leaf 0x69d9a6c698990e58fd5c056e9206)) (.leaf 0x53c54ef)) (.fork (.fork
      (.leaf 0x2a23326cc6b) (.leaf 0x5ec17ae3d10dbe268899e24648c204bc085)) (.leaf
      (words [0x4c3a04b1d26a0111, 0x8f773d58f543d48f, 0x899222434503440a, 0x1a8627316a9979a4,
      0xb976e5])))) (.fork (.fork (.fork (.leaf 0x26b48e7) (.leaf 0x2e60b95ae4c48a12262c689b2))
      (.leaf 0xa7fe9fb)) (.fork (.leaf 0x5e1501f) (.leaf
      (words [0xcd02dc0a30264085, 0xc12f049411103d40, 0xeb4a6629208c3050, 0xa59e13a8482cf772,
      0x27586ac18f]))))) (.fork (.fork (.fork (.fork (.leaf 0xa7f69fb) (.leaf 0x1a812694918))
      (.leaf 0x2a236515911)) (.fork (.leaf 0x10c73d8ce87) (.leaf 0xb3dcd0f26808e7))) (.fork (.fork
      (.fork (.leaf 0x1a5f) (.leaf 0x289ea234c57)) (.leaf 0xa8ba8c69d78f73)) (.fork
      (.leaf 0xb3f521d) (.leaf
      (words [0x4d0494111028c085, 0x8a72298c91923841, 0x27d08f4050d322f2, 0x856f54c247f91f74,
      0x2a1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x53e54f5) (.leaf 0xb38922647d908f))
      (.leaf 0x2cef59bd651)) (.fork (.fork (.leaf 0x3584d4d) (.leaf 0x47ccff304b8084))
      (.leaf 0x2e67b9768b69d0273d484909f423cf6336fcc963148b1026dc145))) (.fork (.fork (.fork
      (.leaf 0xae3c9a3) (.leaf 0xa8227389cb922848511f74230e813198c52230c12f))
      (.leaf 0x575146c4c1092d)) (.fork (.leaf 0xb3dd0db) (.leaf
      (words [0x43049c0f502dc099, 0x8b0c293c92224701, 0xa04c683150be82f2, 0xe4dd12fe48512053,
      0x90e5f09644530537, 0x273a9cba7246461]))))) (.fork (.fork (.fork (.fork (.leaf 0x17cd05340a3)
      (.leaf 0xa89967a59e163e58f0084)) (.leaf 0xa896755)) (.fork (.leaf 0x2ce33d74f4b)
      (.leaf 0xb97acfeae3ab886ac166f4e5d0dc405d0063d98f63350ca77239c161))) (.fork (.fork (.fork
      (.leaf 0x13af329cbc7) (.leaf 0x17b74854ff3)) (.leaf 0x12283d60b2026e0143)) (.fork
      (.leaf 0x4dfd379) (.leaf 0x599cd290264085))))))

/-- A part of `db7_16`. -/
def db7_16_118 : Bank ℕ :=
  .fork db7_16_116 db7_16_117

/-- A part of `db7_16`. -/
def db7_16_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d49b3) (.leaf 0x1923))
      (.leaf 0x17c753dd459)) (.fork (.fork (.leaf 0x17953154be9) (.leaf 0x3d10b0c269012f))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2e8bb486d1f7))) (.fork (.fork (.fork
      (.leaf 0x22cf04440f5) (.leaf 0xa2c9a9e6999a6459ed66458f562854493aa47dc14d02dc084))
      (.leaf 0x2e4b9d2e73b)) (.fork (.leaf 0x1363424cffd) (.leaf
      (words [0x4d050c12f028c099, 0xcb1d28ac9ac23241, 0xc4f563a04d152ee, 0xb9cb94c247c90a04,
      0x274]))))) (.fork (.fork (.fork (.fork (.leaf 0x18d663518d263418ce) (.leaf 0x481d1f6))
      (.leaf 0x288d5ebd79d)) (.fork (.fork (.leaf 0x1aa137e4d65) (.leaf 0x2a22a2dce02374cdc3))
      (.leaf 0xb97672d423cff93d50f49))) (.fork (.fork (.fork (.leaf 0x484cb0d)
      (.leaf 0x14c03d60f41315cb2029208e104bc124)) (.leaf 0x6a0991a5ec92123d08b09)) (.fork
      (.leaf 0x6455213) (.leaf 0xa7d179d59615bd48511fb42510213d58e81293c1430440099))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x40a5027)
      (.leaf 0x1a90538921b343cc542fa0bc92ee8ba6299c9ad)) (.leaf 0x1a9559855d5)) (.fork (.fork
      (.leaf 0x34f4d29) (.leaf 0xa7e1a9064a191e5ed17ac5e91791425901e3fc8f413488c662c78b08268491d))
      (.leaf 0x7001bfe6ff1bfa))) (.fork (.fork (.fork (.leaf 0x59649b3)
      (.leaf 0x596135a427d08f2c80a2b26dc084)) (.leaf 0xa8bea1b)) (.fork (.leaf 0x6a1d035) (.leaf
      (words [0xcd02dc0a30264085, 0x143049411103d40, 0x7dcf442e9cb0c292, 0x49c916444dd12144,
      0x29f]))))) (.fork (.fork (.fork (.fork (.leaf 0x2c34131) (.leaf 0x400c084))
      (.leaf 0x2a0b6a4da75)) (.fork (.leaf 0x6454f45) (.leaf 0x16524e0921a3d289a9))) (.fork (.fork
      (.fork (.leaf 0xb3dcb11) (.leaf 0xa8b2a174ea13974db0085)) (.leaf 0x9cfa7349ca908b36f0c54))
      (.fork (.leaf 0x17dd4e852f1) (.leaf 0x12ee40850032f2ca5d2924a2b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3514d41) (.leaf 0x64dc14f)) (.leaf 0x53bd4dd)) (.fork (.fork
      (.leaf 0x3194c5b) (.leaf 0xa27a89c9cf273a9ce272c47dd09c4248ff23a04db8348ca4826909a2))
      (.leaf 0x2e67b976e519d0273e9ce09b2))) (.fork (.fork (.fork (.leaf 0x36fc8d3)
      (.leaf 0x1224484cff326d88e1)) (.leaf 0x2e51a2c68a7)) (.fork (.leaf 0x5955015)
      (.leaf 0xa7f963c58a120b47f90314040ff92eecbad293ca3124888c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa24e88f) (.leaf 0x167b0580085)) (.leaf 0x28956465909)) (.fork (.leaf 0xb92cdfb)
      (.leaf 0x14ec53a14de4024d362f68bd82f38bba2e989a5))) (.fork (.fork (.fork (.leaf 0x5f04b1b)
      (.leaf 0x47d908e422cfff3fccf620444084)) (.leaf 0xa80a89a9cc8f492c489aa)) (.fork
      (.leaf 0xa8b520b) (.leaf 0x9ce1a9464b16584d612284850e812c80b0d293c12f04440b9028c099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1462518145e517145a) (.leaf 0x11f6423cdbb28eca31))
      (.leaf 0x2b8959c5649)) (.fork (.fork (.leaf 0x163d3734d41)
      (.leaf 0x10283d60f442c80b112c309b802dc0a2)) (.leaf 0xa2d4f63))) (.fork (.fork (.fork
      (.leaf 0x28af) (.leaf 0x48a4f623d10ba72c6cb1428d08e004bc084)) (.leaf 0x2f68bd02f188c3))
      (.fork (.leaf 0x2a2543450a3) (.leaf 0x135847ed0162f78a76234c099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x164904c409b) (.leaf 0x1a91050c0b6)) (.leaf 0xa28e73b)) (.fork
      (.leaf 0x2b7d3d74f3f) (.leaf 0x192f405cf5f2f6ca77))) (.fork (.fork (.fork
      (.leaf 0x136f319cbc7) (.leaf 0x47d8ff30444084)) (.leaf 0xb982e56b9312252c689b2)) (.fork
      (.leaf 0x29f74dd536f) (.leaf
      (words [0xac26909a20294099, 0xbdc29c4a4e26d89, 0x6f0c683150bfc2fe, 0x83ddcf6637e8dd03,
      0xc840c9030407cff, 0xad5c948711fa47dd, 0x5979658592964458, 0x8eadeaa196a9da6b, 0xb92ab])))))))

/-- A part of `db7_16`. -/
def db7_16_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa0be62f90be2)
      (.leaf 0x52414724020bd1)) (.leaf 0x273953d54c1)) (.fork (.fork (.leaf 0x6a4cbf7)
      (.leaf 0x273648a0ff23d8cf553d10e8026d49a3))
      (.leaf 0xb99ee51b3fe72e48512124348f713d8cf583d30b1026ac12f))) (.fork (.fork (.fork
      (.leaf 0x2b8f058c12f) (.leaf 0x13884dd1001)) (.leaf 0xa29e88d)) (.fork (.leaf 0x5375009)
      (.leaf
      (words [0x66050c12f028c085, 0xce873454bad2c80a, 0x6e94c24bf922847d, 0xc63e97cc5e416645,
      0x1a9]))))) (.fork (.fork (.fork (.fork (.leaf 0x1aac6aa9aa86a99aa4) (.leaf 0x289548551fa))
      (.leaf 0x5f257b7)) (.fork (.leaf 0x3734dc3) (.leaf 0x2e4ab38a72c432508f))) (.fork (.fork
      (.fork (.leaf 0x14e92c44a67) (.leaf 0x274147d90a14238ff234c8c572eecb102c24a48))
      (.leaf 0x974a46a8c0a19a)) (.fork (.leaf 0x273f489d1f7) (.leaf 0xfd))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x487521b) (.leaf 0x2cfba89963e58f09ad)) (.leaf 0x28b159a5637)) (.fork
      (.fork (.leaf 0x4e24d33) (.leaf 0xf73)) (.leaf 0x16385341368))) (.fork (.fork (.fork
      (.leaf 0x1a83268c92d) (.leaf 0xb93ecf75970a5e26e4084)) (.leaf 0xae46b87)) (.fork
      (.leaf 0x9cd508f) (.leaf 0x273936f0dba)))) (.fork (.fork (.fork (.fork (.leaf 0x13110334085)
      (.leaf 0x489cff2)) (.leaf 0x2cf76acda8f)) (.fork (.leaf 0x9cd4f4d)
      (.leaf 0x15d53588d443508d0f))) (.fork (.fork (.fork (.leaf 0x407cbe9) (.leaf 0x2cf447d8f63))
      (.leaf 0x43610ce4310ff329208e0)) (.fork (.leaf 0x4dcd35f)
      (.leaf 0x69d163c573136f4c0520b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b80ede3b70eda) (.leaf 0x9ccd4e747e89ad)) (.leaf 0x541d4fd)) (.fork (.fork
      (.leaf 0xb954c99) (.leaf 0x6a5d9276475456404d00a3510d3a2f70bd2299c9292474085))
      (.leaf 0xb99ee5d9d567529cbcf77))) (.fork (.fork (.fork (.leaf 0x4df49a3) (.leaf 0x47d88e1))
      (.leaf 0x2b97a8b69fb)) (.fork (.leaf 0x17d9434501d)
      (.leaf 0xae12b7a596138848a12264838f763a00ca62e9cb1029209ac2688161)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2b8cae2ab88ae1ab84) (.leaf 0x1bd547e91a3)) (.leaf 0x2e5b6515929)) (.fork
      (.leaf 0x4e84f69) (.leaf 0xb3dd38847c508f04b8111))) (.fork (.fork (.fork (.leaf 0x9c94b0d)
      (.leaf 0xae5ab8ea7f29f46a017e047d8f702c54b0926a00a3)) (.leaf 0x4e2137e4dd1001)) (.fork
      (.leaf 0x53d5389) (.leaf 0x1a6c64399045f497cc5e597925e4166456f53944d612f147dca722450912)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf 0x5724084))
      (.leaf 0x2e5f59e565d)) (.fork (.fork (.leaf 0x5f24d51) (.leaf 0xd47)) (.leaf 0x2e67b97508f)))
      (.fork (.fork (.fork (.leaf 0xbd929c4a2b)
      (.leaf 0x2e62a7fdd506fa13744cb4ffe3d8cf403488ca62f18bba28d08c204b8085))
      (.leaf 0x59714f44e312243d509b3)) (.fork (.leaf 0x4dd5215) (.leaf 0x48511f12eb4b0c04bc113))))
      (.fork (.fork (.fork (.fork (.leaf 0x1a63044c0b9) (.leaf 0xa81d1f74288125))
      (.leaf 0x2b819d2672d)) (.fork (.leaf 0x2e5d3da4f59)
      (.leaf 0x166f4378ff83d98f623834e0a3288bdc2f6814d))) (.fork (.fork (.fork
      (.leaf 0x15bd2f94bdb) (.leaf 0x121547e91f6)) (.leaf 0xa7fd21e487120b)) (.fork
      (.leaf 0x2ce74e6537f) (.leaf 0x64ed0cb40a891d))))))

/-- A part of `db7_16`. -/
def db7_16_121 : Bank ℕ :=
  .fork db7_16_119 db7_16_120

/-- A part of `db7_16`. -/
def db7_16_122 : Bank ℕ :=
  .fork db7_16_118 db7_16_121

/-- A part of `db7_16`. -/
def db7_16_123 : Bank ℕ :=
  .fork db7_16_115 db7_16_122

/-- A part of `db7_16`. -/
def db7_16_124 : Bank ℕ :=
  .fork db7_16_108 db7_16_123

/-- A part of `db7_16`. -/
def db7_16_125 : Bank ℕ :=
  .fork db7_16_93 db7_16_124

/-- A part of `db7_16`. -/
def db7_16_126 : Bank ℕ :=
  .fork db7_16_62 db7_16_125

/-- A part of `db7_16`. -/
def db7_16_127 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x194b432cf6224740a5))
      (.leaf 0x2ce34e55385)) (.fork (.fork (.leaf 0x15c92fc4bdf) (.leaf 0x48551f63fc8c51))
      (.leaf 0x2a22a2ea7523db0f6a))) (.fork (.fork (.fork (.leaf 0x1a77049c0b9)
      (.leaf 0x11f73288bba2e9812f)) (.leaf 0x2b879d3e727)) (.fork (.leaf 0x2e5f3dc4f55)
      (.leaf 0xb3facf659bd667597965859510da434cff33d98d443258099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x592d649) (.leaf 0x58e4084)) (.leaf 0x2e5f59ed661)) (.fork (.fork
      (.leaf 0x17d337ecd4d) (.leaf 0x13a9)) (.leaf 0x2e5d9c9d229436d08f))) (.fork (.fork (.fork
      (.leaf 0x2f9ca31) (.leaf 0xa7fdbe83d00ed235bcd2224cc8c2)) (.leaf 0x59694f24e292223d489b5))
      (.fork (.leaf 0x4e05219)
      (.leaf 0x643537e4dd136c4d612fe48511fa3a18a4f04400f503340b702bc099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3bd4ef1) (.leaf 0x14e7436c9ad)) (.leaf 0x57155bb)) (.fork (.fork
      (.leaf 0xb97cca3) (.leaf
      (words [0xa2299ca48050c085, 0xd0953fc8e813828c, 0x4d97da5f417aa47c, 0xeb3f2cfba2da72f6,
      0x2cf]))) (.leaf 0x27559d2cca2315cbbb))) (.fork (.fork (.fork (.leaf 0x4e149ad)
      (.leaf 0x47d8dd03730d3028d0085)) (.leaf 0xa8269ff)) (.fork (.leaf 0x40bd025) (.leaf
      (words [0xf63168a4826e09ac, 0x902a3fc8f403a00d, 0x8a121447e91f7423, 0x2a2c165853f53884,
      0xb94ae4ab39ace]))))) (.fork (.fork (.fork (.fork (.leaf 0xae26b87) (.leaf 0xef135b8d0e))
      (.leaf 0x2e5d6505931)) (.fork (.leaf 0x1455)
      (.leaf 0x2a0aa82273d597965a596163c58a1225482cdbf3508d40))) (.fork (.fork (.fork
      (.leaf 0x9cbcb15) (.leaf 0x530d1f64024a49)) (.leaf 0x4e313824de100334b8bc6)) (.fork
      (.leaf 0x54453a9) (.leaf 0xfff2f24085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fa4be3) (.leaf 0x15e44c511ac3b7093d)) (.leaf 0x273953e54c3)) (.fork (.fork
      (.leaf 0x1a9d3234bf7) (.leaf 0x3fc8f633d54f443a009a3))
      (.leaf 0xb99ee5db946cff3dc4f633d30b132c409ab))) (.fork (.fork (.fork (.leaf 0x2b93058c131)
      (.leaf 0x2a2c3834dd1)) (.leaf 0xa286893)) (.fork (.leaf 0x539d007)
      (.leaf 0x2a0aa7da73a9c99a865ed91f6428108e422cf4c2e9c9ac230c111)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6ab5aa9) (.leaf 0x48a4d22)) (.leaf 0x2ceb5f3d7b7)) (.fork (.leaf 0xa25cdc3)
      (.leaf 0xb97508f3fcc9a9))) (.fork (.fork (.fork (.leaf 0x14f12c74a67)
      (.leaf 0x11f64238d0e315cb1b)) (.leaf 0x25ee921a31e86d8e0d)) (.fork (.leaf 0x9d2d1f5)
      (.leaf 0xfe))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x489d223)
      (.leaf 0x9d6e74b6ad9a9e6999a64058414d04440b7)) (.leaf 0x28bb59d5637)) (.fork (.fork
      (.leaf 0x139737dcd2f) (.leaf 0x2e5eb95ab9648490c93d60ca22ee8b202c689b826d8143))
      (.leaf 0x16704e80f68))) (.fork (.fork (.fork (.leaf 0x1a8926a4927)
      (.leaf 0xb3dd66a597965c58a90113730c562f70a5f)) (.leaf 0xb92ece3)) (.fork (.leaf 0x9cfd08d)
      (.leaf 0x29ffa279226485121248151fd4254f442c3012f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1325037c087) (.leaf 0x2b893d98f41)) (.leaf 0x2e536a85a97)) (.fork (.leaf 0x9ce4f55)
      (.leaf
      (words [0xd02c70a7723808c2, 0x9210427d08940d4d, 0x4317b059294f951a, 0xb6a89a946a4990e6,
      0xcf7a8129faa23a72, 0x2])))) (.fork (.fork (.fork (.leaf 0x40ccbfb)
      (.leaf 0x58d11f63d8cdba3488085)) (.leaf 0x43790d44328ff329388e6)) (.fork
      (.leaf 0x272b4ded35d) (.leaf 0x274b4db135847c10c942890a042390880494111))))))

/-- A part of `db7_16`. -/
def db7_16_128 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b5) (.leaf 0xbf3))
      (.leaf 0x17e3545d459)) (.fork (.fork (.leaf 0x17a13174be9) (.leaf 0x3148ba6230812f)) (.leaf
      (words [0x54280dd23298c6a, 0x28bda25920f48292, 0xe0aa18a7f29faa7d, 0xdb946ce9ae56b8ba,
      0xb99ee5])))) (.fork (.fork (.fork (.leaf 0x230b05340f5) (.leaf 0x11f6423cf62))
      (.leaf 0x2e519d2673f)) (.fork (.leaf 0x13694255003) (.leaf 0x482cf583740d2928ec143)))) (.fork
      (.fork (.fork (.fork (.leaf 0x63ed8f9) (.leaf 0x590d1f6)) (.leaf 0x28915ec579d)) (.fork
      (.fork (.leaf 0x1ab13824d5f) (.leaf 0x2a084278142)) (.leaf 0xb3feceeb3b2a18a81520a))) (.fork
      (.fork (.fork (.leaf 0x489cb1f) (.leaf 0x3d04d0e315ca682920a34))
      (.leaf 0x69f99165eb920e3cf8b0d)) (.fork (.leaf 0x6475215) (.leaf
      (words [0x1003d40b7028c099, 0xa71293c8e0050c1, 0x221021404ce862f7, 0x54df937448511fb4,
      0xa775ead79d58fd4d, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40cd031)
      (.leaf 0x14523560d5134e8d33299ca6324b092a)) (.leaf 0x1a9959755d5)) (.fork (.fork
      (.leaf 0x356cd29) (.leaf 0x9cbd21b3fc8e812924085)) (.leaf 0x863218a8622186))) (.fork (.fork
      (.fork (.leaf 0x597c9b7) (.leaf 0x165653b9386)) (.leaf 0xb38eb81)) (.fork (.leaf 0x6a5d033)
      (.leaf
      (words [0xf43738b1a293c9b2, 0xcf583d58e8737e8d, 0x23908c40a8ff93d8, 0xaa82a73a47e91f74,
      0xb932e4]))))) (.fork (.fork (.fork (.fork (.leaf 0x2f2c087) (.leaf 0x16492c34084))
      (.leaf 0x2a0f6a5da79)) (.fork (.leaf 0x647cf49) (.leaf 0x59594ee4e189ab))) (.fork (.fork
      (.fork (.leaf 0xb3fcb17) (.leaf 0x274953093aa3d888cd)) (.leaf 0x9cea7309c9908f36e0c50))
      (.fork (.leaf 0x17e74ead2f1)
      (.leaf 0x5e6d1fa424900336f8d4e3510be62f2ca772974a4928ac91923240a3)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x351cd43) (.leaf 0x22fe8bf22f8)) (.leaf 0x539d4e3)) (.fork
      (.fork (.leaf 0xa25cc5b) (.leaf 0x28a09ce122848611f74230f563a0412f))
      (.leaf 0x2e67b976e51b3fe896a23272e9c9120b3d589aa))) (.fork (.fork (.fork (.leaf 0x26bc8d3)
      (.leaf 0x9d210c84318df636f0b0c2c20a35)) (.leaf 0x2e51a2c68a9)) (.fork (.leaf 0x5955017)
      (.leaf
      (words [0x4f24888c9050c12f, 0x8f4c3d08ca62e9ca, 0x750023fccf633d5, 0xe48190a042310884,
      0x7a45e414fe535937, 0xdace2a85e73a5f09, 0x2e5eb3]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa256893) (.leaf 0x40840a2)) (.leaf 0x28a764a5909)) (.fork (.leaf 0xb954dff)
      (.leaf 0xd623580d0f))) (.fork (.fork (.fork (.leaf 0x5f1cb1f) (.leaf 0x47d8ffd3a00c57))
      (.leaf 0xa8028989cc0f4b2c409a8)) (.fork (.leaf 0x48a5215)
      (.leaf 0x29f4a23273848a121847e90a24230f423a04b1b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x146c51a94685199464) (.leaf 0x163f47d908f28eca2a)) (.leaf 0x2b8d59c564d)) (.fork
      (.fork (.leaf 0x16413744d45) (.leaf 0x192e47cd02836ecd582fc0b112474084))
      (.leaf 0xb9355124e210db3dc8f632f6c9b723848c3))) (.fork (.fork (.fork (.leaf 0xa7d49a1)
      (.leaf 0x48a4f623d10b0c28d08e004bc084)) (.leaf 0x2f68bd02f188c9)) (.fork
      (.leaf 0x2a2f43750a1) (.leaf 0x272e4d8935848511f73a1cdd22eb4a4f26dc12f0264085)))) (.fork
      (.fork (.fork (.fork (.leaf 0x16590514099) (.leaf 0x1a6304400b6)) (.leaf 0xa2d6755)) (.fork
      (.leaf 0x2b7f3d7cf41) (.leaf 0x405cf5f2f6ca77))) (.fork (.fork (.fork (.leaf 0x136f31acbcb)
      (.leaf
      (words [0x67297c9b824608c2, 0x8d3a34c0b1e2c24a, 0x7d90d93fccf583d5, 0x44d8930448992154,
      0x65e57215c0530936, 0x19a8264797d85f39, 0x6a51a906a39a8c6a, 0x1f6ad9ab06a75a96,
      0x2e52b942e4eb3b2a, 0x2e66b97]))) (.leaf 0xb99ae5cb9492252c809b8)) (.fork
      (.leaf 0x29fb4df5371) (.leaf 0x16673d74c922f70ba7))))))

/-- A part of `db7_16`. -/
def db7_16_129 : Bank ℕ :=
  .fork db7_16_127 db7_16_128

/-- A part of `db7_16`. -/
def db7_16_130 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913)
      (.leaf 0x2e5ea88d6694dbd36c4d611f0428101440410003fccf773d10f3e0494111)) (.leaf 0x58cd4cb))
      (.fork (.fork (.leaf 0x595cbdf) (.leaf 0x59111f74054f623290085)) (.leaf
      (words [0x2a405900c3d8c14d, 0x90c8428108c40d10, 0x8151fd47dd0d4432, 0x4a24a88c9c912124,
      0x9faa7d28a0a25a89, 0x32b88ae1ab82a7f2, 0xae5ab95ae])))) (.fork (.fork (.fork
      (.leaf 0x1d5b04ec0cd) (.leaf 0x5f8167b56f53a84ba0f62)) (.leaf 0x2ce99d2e735)) (.fork
      (.leaf 0x401cffd) (.leaf 0x2e65b3feb85a2a28949cd120a42590953dccf4c3cfcdc63178b142c309ac))))
      (.fork (.fork (.fork (.fork (.leaf 0x5e7d79d) (.leaf 0x24fc8c2)) (.leaf 0x6add7e7)) (.fork
      (.fork (.leaf 0x691cd63) (.leaf 0x2b96ae0ab80adfab7a5f657cd5ec17ac4e853784848b0c)) (.leaf
      (words [0x3126d49ab268c131, 0x8d3234bcbca2c4ca, 0xd58f4e3d30d4434e, 0x4489921c47c108f3,
      0x4f853c14e64e2137, 0x9e729596164e5921, 0xa2])))) (.fork (.fork (.fork (.leaf 0x3d14b0b)
      (.leaf 0x29ff2690142)) (.leaf 0x4c112fa4bc0a5f)) (.fork (.leaf 0x5915215)
      (.leaf 0x69d18fa58f14c247d91f14238e87293c922))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dacf67) (.leaf 0x14db486c9b226b49a1)) (.leaf 0x1929596d5cb)) (.fork (.fork
      (.leaf 0xf77382cd15) (.leaf 0x2e65a8328939ce10de3fc8f413488b0d)) (.leaf 0x54595145449510)))
      (.fork (.fork (.fork (.leaf 0x53c49b3) (.leaf 0x191f643d1f63d60dfa37409a4))
      (.leaf 0x2cfda8b6a07)) (.fork (.leaf 0x194b436d027)
      (.leaf 0x1a7448511f63fccbe62eb4a4f248891c051412f04941110264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb946e4f) (.leaf 0x7abc124)) (.leaf 0x288f69fda6b)) (.fork (.leaf 0x596cf53)
      (.leaf 0x2cf79d4d6294d9121147d90c540510093ffca7726d89a2))) (.fork (.fork (.fork
      (.leaf 0xa824b1f) (.leaf 0x2e64b94ea0ea2d922848991f63d88f583d58b1e))
      (.leaf 0x64c192664710253568bf2)) (.fork (.leaf 0x17934d7d2f1) (.leaf
      (words [0x1d23240a30264085, 0x4f632f28bc629889, 0xdcd35d47ed0163dc, 0x559ed63f572d3af4,
      0x28c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc8d) (.leaf 0x8004111))
      (.leaf 0x28bb542d4d1)) (.fork (.fork (.leaf 0x25af317cc4d) (.leaf 0xa838ff23d8cf543a04143))
      (.leaf 0x10dc43688e1))) (.fork (.fork (.fork (.leaf 0xbe924548c9) (.leaf 0x2748324cc53))
      (.leaf 0xa29e897)) (.fork (.leaf 0x5825011)
      (.leaf 0xa85d90e5f497cc59a96644e693944db135a4d612fe47c101637e4bde29d8099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x9cae729) (.leaf 0xf62328cba6)) (.leaf 0x6a9d93f)) (.fork
      (.leaf 0x2a1f37fcdcd) (.leaf 0x2e5d423ce8726c812e))) (.fork (.fork (.fork
      (.leaf 0x16552c54a77) (.leaf 0xa24da71597d657533d30240c4d622fe8929))
      (.leaf 0x5ea97a05e58918)) (.fork (.leaf 0x29f5483d20b)
      (.leaf 0x14c148190a042290314018e813740dcc3568d4d3510d4231480b9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x13864e113824e0137e) (.leaf 0x9d511f732849ad)) (.leaf 0x2a2d59f5641))
      (.fork (.fork (.leaf 0x53c4d37) (.leaf 0x10c9)) (.leaf 0xf4e2c58139))) (.fork (.fork (.fork
      (.leaf 0x9c949a3) (.leaf
      (words [0xb626909a2050c085, 0xb1e2c74b0a28d09, 0xd10f423740d3234b, 0x243710c83d60f523,
      0xa7c5ee9388489921, 0xd288c9c91a826a01, 0x2e54b38aa08a7]))) (.leaf 0xb3decf5)) (.fork
      (.leaf 0x28ad4315093) (.leaf
      (words [0x19238014304bc0e9, 0x8c6a2eb4a4826b09, 0x7ed1f7427ce81374, 0xe59195bd4db92144,
      0xa82272]))))) (.fork (.fork (.fork (.fork (.leaf 0x14cd0474091)
      (.leaf 0xb99ee5d9d567529cbcf62)) (.leaf 0x29ff80a6019)) (.fork (.leaf 0xa2ecf6d)
      (.leaf 0x10172e9ca770444085))) (.fork (.fork (.fork (.leaf 0x3244bc1) (.leaf
      (words [0x4928d08cc23080b7, 0xdc23580d0e2c68a, 0x28cf673d58f4c3d1, 0x6487121448491f64,
      0xe54ae4ea1148a522, 0xb992]))) (.leaf 0xa2fa8b4a2a91ff)) (.fork (.leaf 0x275b4ead35b)
      (.leaf 0x58f162b4db135847c109e3fccf772f20a5c29248c30444099))))))

/-- A part of `db7_16`. -/
def db7_16_131 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c54b13) (.leaf 0x4090d542fb091c))
      (.leaf 0x1a9953c5467)) (.fork (.fork (.leaf 0x64a4bef) (.leaf 0x16452c30084))
      (.leaf 0x9d0cf77))) (.fork (.fork (.fork (.leaf 0x49411b) (.leaf 0x137f)) (.leaf 0xa7d6895))
      (.fork (.leaf 0x13a14344fff) (.leaf
      (words [0xac230c161050c12f, 0x8e80374cd0f29209, 0xea13944dd920a40a, 0x659e166459396464,
      0xb7ca82a9f69cea72, 0x2e4cb38a]))))) (.fork (.fork (.fork (.fork (.leaf 0x698da61)
      (.leaf 0x2c84a34)) (.leaf 0x2a115f1d7a9)) (.fork (.leaf 0x25bd)
      (.leaf 0xb976b969cb50db423cf623d10ca22c30b08))) (.fork (.fork (.fork (.leaf 0x13892c74a5d)
      (.leaf 0x43650d23a00d0e328cba6)) (.leaf 0x148c520947851b8bd3)) (.fork (.leaf 0x482d1f7)
      (.leaf 0x5f8936e3ddca6304400b7028c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x437d0d9) (.leaf
      (words [0x113dd8f4426b4111, 0x10c6423103440590, 0x89921247dd0d2432, 0xa9cca72653fd4c34,
      0xce6adf2a239cf273, 0xb97ae4cb3ba]))) (.leaf 0x273f597d62d)) (.fork (.fork (.leaf 0x4d4cd33)
      (.leaf 0x47dcd623580d222ff0bfa2e98918)) (.leaf 0x5e740a5))) (.fork (.fork (.fork
      (.leaf 0x17c526e4919) (.leaf 0x16584230ff23a00b0c29749b60490084)) (.leaf 0xb976b85)) (.fork
      (.leaf 0x85ed09f) (.leaf
      (words [0x1c050c11103d4099, 0x8ff22c30a4824889, 0xdd136c4d612fe47d, 0x45e41644535537e4,
      0xa0aa7fa9f49c917a, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x3d14131)
      (.leaf 0x2e630580142)) (.leaf 0x2b916ac5a7f)) (.fork (.leaf 0x1be93d04ed3)
      (.leaf 0xb3dd4fd298c9a3))) (.fork (.fork (.fork (.leaf 0x2fa4bad)
      (.leaf 0x11f647c0f6337e8df836ec8c3)) (.leaf 0xb95aceeae190d137f8c96)) (.fork
      (.leaf 0x1a8b4e0d301) (.leaf 0xa85da9e63e97924eb93aa4dcca6229780a5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3744dcd) (.leaf 0x1a7669b190e58a95bd47dca72))
      (.leaf 0x2ce954054ed)) (.fork (.fork (.leaf 0x2a2f3294c69) (.leaf 0x64a992064590283550bec))
      (.leaf 0xb99ee5db9467319cb91f73d88f563a04b1d))) (.fork (.fork (.fork (.leaf 0x43648e1)
      (.leaf 0x9cb5228489921447d90db4320f633d108e1)) (.leaf 0xa82e9f5)) (.fork
      (.leaf 0x1793422d01d)
      (.leaf 0x53591f63ddcdfa2f04bad29208c9058414304bc12504440cd02dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa80ea01) (.leaf 0x3dd0f723dc0f63)) (.leaf 0x2a2f652d913)) (.fork
      (.leaf 0x10d93dc4e81) (.leaf 0x2cf79ca50882f04ba7))) (.fork (.fork (.fork (.leaf 0x69f4b07)
      (.leaf 0x2a08425cf4c3d08c57)) (.leaf 0x14204e012e)) (.fork (.leaf 0xb92d225)
      (.leaf 0x274b5f497cc5e5979058ad5bd53f93584bc4f5e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53fd4fd) (.leaf 0xb972e5ab962e52b3dace243690c84318ff33dd8f423248c8c268c8e1))
      (.leaf 0x2cf559c5657)) (.fork (.fork (.leaf 0x5e04d4f) (.leaf 0x47cce8004b8084))
      (.leaf 0xb99ee5d9d52740423cf6336fcc5226dc145))) (.fork (.fork (.fork (.leaf 0xb38c9a9)
      (.leaf 0x138c4e093784000ffe34b8bc6)) (.leaf 0x57d148c4c90953)) (.fork (.leaf 0xb3f50df)
      (.leaf 0x135847ed1f74058dbb29d8099)))) (.fork (.fork (.fork (.fork (.leaf 0x17e105840a3)
      (.leaf 0xa29121447e91f64258dd23740dbc317c9a4)) (.leaf 0x9cce725)) (.fork
      (.leaf 0x2ceb3d8cf4b) (.leaf 0xf773a1cbad2c6c8e1))) (.fork (.fork (.fork
      (.leaf 0x13ab329cbcb) (.leaf 0x487521540d4918)) (.leaf 0x10de3dd8e0e3298161)) (.fork
      (.leaf 0x4e25375) (.leaf 0x16670264085))))))

/-- A part of `db7_16`. -/
def db7_16_132 : Bank ℕ :=
  .fork db7_16_130 db7_16_131

/-- A part of `db7_16`. -/
def db7_16_133 : Bank ℕ :=
  .fork db7_16_129 db7_16_132

/-- A part of `db7_16`. -/
def db7_16_134 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf
      (words [0xca29c4a6304940a5, 0x51f04320c8f31a0b, 0x3fd4f053993ab481, 0xa5ea97a758d15115,
      0xa23a86aa1869d98f, 0x2]))) (.leaf 0x2e574e85389)) (.fork (.fork (.leaf 0x16353174bdb)
      (.leaf 0x12153d8ca35)) (.leaf 0x2e5db946cffb3d6ce9ae56b8bae0ea2c9d7a75548712124828f74)))
      (.fork (.fork (.fork (.leaf 0x32c0c1) (.leaf 0x27389cb921447dd08e4220ff2))
      (.leaf 0x2b979d6e72d)) (.fork (.leaf 0x40d4ff9) (.leaf 0x166f405cf713da4f663454a77)))) (.fork
      (.fork (.fork (.fork (.leaf 0x59ad669) (.leaf 0x36fc110)) (.leaf 0x698d793)) (.fork (.fork
      (.leaf 0x1907371cd59) (.leaf 0xb3a6735)) (.leaf 0x2e5d48a508f36ecc5126a49a3))) (.fork (.fork
      (.fork (.leaf 0xd4329dca3b) (.leaf 0xa7fcd0f3174bc728d0a2a)) (.leaf 0x9282478914)) (.fork
      (.leaf 0x5395215) (.leaf 0x42890153fe41310440099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d34f4b) (.leaf 0x2b82adea724539537e3d509b326b49a1)) (.leaf 0x17e359ed5bd)) (.fork
      (.fork (.leaf 0xef13634d15) (.leaf 0x2a0b6a41a8747d89a8)) (.leaf 0x12fa4be12f4))) (.fork
      (.fork (.fork (.leaf 0x51dc935) (.leaf 0x47d91f243790a2422d0163fccf62))
      (.leaf 0x2cf5a88e9ff)) (.fork (.leaf 0x6475029) (.leaf 0x288c47d909e3a04ba7230c111)))) (.fork
      (.fork (.fork (.fork (.leaf 0xb3aece7) (.leaf 0x25af317cc2e)) (.leaf 0x27296a15a67)) (.fork
      (.leaf 0x544cf73) (.leaf 0xb3deb80adf89a5))) (.fork (.fork (.fork (.leaf 0xa26cb13)
      (.leaf 0xa842a0ca8090a33748c66)) (.leaf 0x598165659310133518bde)) (.fork (.leaf 0x593537d)
      (.leaf 0x2a259d3994064f990f63e98f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x315cc53) (.leaf 0x5824099)) (.leaf 0x53554cb)) (.fork (.fork (.leaf 0x74d4c57)
      (.leaf 0x28a09ce122848951f74258ff23d58e81)) (.leaf
      (words [0xce3264c6831989ae, 0xcf673d24e873748d, 0xd102a405900c3dd, 0x5a8190ca427908e4,
      0x2cffb3cea2])))) (.fork (.fork (.fork (.leaf 0x2e63058c145) (.leaf 0x2b8fa8b29fb))
      (.leaf 0x2b85a2f6893)) (.fork (.leaf 0x1517437d009) (.leaf
      (words [0xc4293ca31050c085, 0x8d3034a4d152f28b, 0xdb13584bf920b37e, 0x869dd3a84e213764,
      0x275]))))) (.fork (.fork (.fork (.fork (.leaf 0x2024808a020807a01c) (.leaf 0x3d0ce80))
      (.leaf 0x5f5d7cd)) (.fork (.leaf 0xa7d4dcf) (.leaf 0xc543148a2b))) (.fork (.fork (.fork
      (.leaf 0x58fca73) (.leaf 0x11f7425ce81343cc572c80a48)) (.leaf 0x42710924220e8729208e0))
      (.fork (.leaf 0x289748651ff) (.leaf 0x1d5b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4d7d35b) (.leaf 0xb9510ce4074f67343c9ad)) (.leaf 0x2a0d596563d)) (.fork (.fork
      (.leaf 0x14593544d39) (.leaf 0x59f9678599ce0e3820d443508c8f2f78bdc))
      (.leaf 0x53e14ee5391009))) (.fork (.fork (.fork (.leaf 0x6f54933) (.leaf 0xb3dd2253d649b8))
      (.leaf 0xb996cf7)) (.fork (.leaf 0x275d437d08d) (.leaf 0x699562e58a14d6481909f3ffca4f))))
      (.fork (.fork (.fork (.fork (.leaf 0x1389050c087) (.leaf 0x3bf4d0e)) (.leaf 0x6f7dbcb))
      (.fork (.leaf 0xa254f43) (.leaf 0x2cf74dd1211405cbad29889b726909a2))) (.fork (.fork (.fork
      (.leaf 0x437cca5) (.leaf 0x47d8ffd3fc8e8036f8c672eec084)) (.leaf 0x653994464e8922)) (.fork
      (.leaf 0x273d4e3535b) (.leaf 0xa86aa18599d5cc5359301482c14d02dc099))))))

/-- A part of `db7_16`. -/
def db7_16_135 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70)
      (.leaf 0x2ceeb3b28bba2da89d)) (.leaf 0x192953e5461)) (.fork (.fork (.leaf 0x17d13244be7)
      (.leaf 0xb3facfcb3eacf8)) (.leaf 0xa7fd22848992144849205))) (.fork (.fork (.fork
      (.leaf 0x272504c4111) (.leaf 0xa7fc9a8)) (.leaf 0x2e5f9d6e739)) (.fork (.leaf 0x4e15001)
      (.leaf 0xb3dace23fccf583d50e872c34143)))) (.fork (.fork (.fork (.fork (.leaf 0x649d921)
      (.leaf 0x29ff48711f6)) (.leaf 0x28b75f5d79b)) (.fork (.fork (.leaf 0x201b373cd8d)
      (.leaf 0xbdb)) (.leaf 0x2e5dae0ab7a9cb508f3da0f63))) (.fork (.fork (.fork (.leaf 0x4dcca63)
      (.leaf 0x11f63d60f54315cba7)) (.leaf 0x6a419285f00b1f)) (.fork (.leaf 0x6a15215)
      (.leaf 0x9cb9a8669f1904640979d48511fb3d58f423a04a49050c110))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x428509d) (.leaf 0xae56a2fa31673c9cc908c4228f443d08f4136e8c522c289a2))
      (.leaf 0x272d591562b)) (.fork (.fork (.leaf 0x3834d29) (.leaf 0x47d8f623d78e8036f8084))
      (.leaf 0x51f40cd))) (.fork (.fork (.fork (.leaf 0x17af267c913) (.leaf 0xa275a8d69b1a6a))
      (.leaf 0xb3f6b8f)) (.fork (.leaf 0x705d0db)
      (.leaf 0x2e5eb3dab7a43790144000ff33280bad26d89ac238412e0264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x351c09b) (.leaf 0x137904b8084)) (.leaf 0x6a55a81)) (.fork (.leaf 0x6a1cf4b)
      (.leaf 0x2cfab39a7369cd272e486cb11))) (.fork (.fork (.fork (.leaf 0x34b4bc5) (.leaf
      (words [0x2a26a01430440085, 0x4dfa37d0d222c50a, 0xd8cf563d10f423a0, 0x948a121848511fb3,
      0x4df13764dd135]))) (.leaf 0xa8229fea7d10a1)) (.fork (.leaf 0x19254e1d2f9)
      (.leaf 0x13714da4c663178bcb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd6b)
      (.leaf 0xa291214482d1fa4258dd23740dbc317c9a4)) (.leaf 0x2b8d54354e1)) (.fork (.fork
      (.leaf 0xa7fcc65) (.leaf 0x58b162a47dd0ca3fc8085)) (.leaf 0xb99ee5db94673747dcf77))) (.fork
      (.fork (.fork (.leaf 0x402c8e7) (.leaf 0xa85da9c69e9a7069b1a666989a60))
      (.leaf 0x2e65a31e8a7)) (.fork (.leaf 0x167b436d013) (.leaf
      (words [0xcd02dc0a30264085, 0x414304bc12504440, 0xd88e812998a4f232, 0xa59e151247dd0ca3,
      0x9d6e74b65298f]))))) (.fork (.fork (.fork (.fork (.leaf 0xa2ce8ad) (.leaf 0x51ac918))
      (.leaf 0x2a07647d911)) (.fork (.leaf 0x40ace87)
      (.leaf 0xb97672948510dd40d50163a1cb102c30a4f))) (.fork (.fork (.fork (.leaf 0x64a4b1b)
      (.leaf 0xf443a00c572f188e0)) (.leaf 0xa8628b09d20f5f)) (.fork (.leaf 0xae55215)
      (.leaf 0x135a47c908b404d00a4009000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x536d4d5)
      (.leaf 0x11f6423ca2a)) (.leaf 0x5965657)) (.fork (.fork (.leaf 0x5984d47)
      (.leaf 0x2e51b3aeb85a89275447d90963718c5e)) (.leaf 0xdbc36e8a35))) (.fork (.fork (.fork
      (.leaf 0x26e49a5) (.leaf 0x4890f4428d49a204bc084)) (.leaf 0x56e14504ba0917)) (.fork
      (.leaf 0xae550df) (.leaf
      (words [0xde2f18a6628ec099, 0xd4434c8c6a2fe4b, 0xe813748dd0354, 0x5423108a40c50134,
      0x90e59612fe485120, 0xa821]))))) (.fork (.fork (.fork (.fork (.leaf 0x177b03fc0a3)
      (.leaf 0x10173d78084)) (.leaf 0xa81672f)) (.fork (.leaf 0x2b8f3ddcf41)
      (.leaf 0x194a59994fd43150173d70df63508bd929dca69239c14d))) (.fork (.fork (.fork
      (.leaf 0x4e24bcb) (.leaf 0x48551f740d50122c74b12299c8c2)) (.leaf 0x100634d8bce2998091))
      (.fork (.leaf 0x2a174e5d36f) (.leaf 0x599cf773d98e0d3828d463500c9629d8099))))))

/-- A part of `db7_16`. -/
def db7_16_136 : Bank ℕ :=
  .fork db7_16_134 db7_16_135

/-- A part of `db7_16`. -/
def db7_16_137 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26909a2268099e)
      (.leaf 0x14ff3240c6b31a0a67)) (.leaf 0x17a7536d459)) (.fork (.fork (.leaf 0x167b329cbdf)
      (.leaf 0x2b80adf2b7a4860f633d08f403240c8c2e98b2026d08e1)) (.leaf 0x157))) (.fork (.fork
      (.fork (.leaf 0x2033050c0df) (.leaf 0x42890153fc812e0440084)) (.leaf 0x2cf79d6e731)) (.fork
      (.leaf 0x4c6cffd) (.leaf 0xa28288c48610a04230f563d08e81)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f1d7c5) (.leaf 0x2c34a2a)) (.leaf 0x273f5f1d795)) (.fork (.fork (.leaf 0x69f4d63)
      (.leaf 0xb93ae4aa29da905f357c45f011f63d14b1f)) (.leaf
      (words [0xde2f189b626848cd, 0xf4a3518d44350cb, 0xe0108f4059012400, 0xd598165e593164a4,
      0x2e5])))) (.fork (.fork (.fork (.leaf 0x407ca4f) (.leaf
      (words [0xe315cb2029208e0, 0x8f5e3d4cf4c3d04d, 0x8391f743210c6425, 0xaae0922848912144,
      0xb92ace]))) (.leaf 0x69898fa5e491f2)) (.fork (.leaf 0x5ebd20f) (.leaf
      (words [0x4302dc0a30264085, 0x8bc82c50a5d293c1, 0xa1cdbe3538d30315, 0x4482d1fc425508e3,
      0x90258f14e6535921, 0x99ffe6f19a7469a9, 0xb3da59e912a2e285])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x402d009) (.leaf 0x59a9668593cc923240b2029c4a4f)) (.leaf 0x1a7d59255d5))
      (.fork (.fork (.leaf 0x423cdbd) (.leaf 0x48611f63d58b0d2330085)) (.leaf 0x63f98fc63e98f8)))
      (.fork (.fork (.fork (.leaf 0x1627) (.leaf 0x13ab42390093ffcff32978084))
      (.leaf 0x2e59a896a11)) (.fork (.leaf 0x1a6d4255031) (.leaf
      (words [0x2502dc0a30264085, 0xa3526b09a2050c1, 0x280ff23a00ba7292, 0xa596135a4d611f04,
      0x9d2d66]))))) (.fork (.fork (.fork (.fork (.leaf 0xb99ee63) (.leaf 0x269412e))
      (.leaf 0x29f769fda75)) (.fork (.leaf 0x5f04f57) (.leaf 0x6a2c0b9))) (.fork (.fork (.fork
      (.leaf 0xae14b0d) (.leaf 0xb3ce8bba262896)) (.leaf 0x6fe9bf06f98d68)) (.fork
      (.leaf 0x17bf4e0d2f1) (.leaf 0x28ad48711fa4234f633a18df83510c8d2f04a772324113)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3454d0f) (.leaf 0x4c1c087))
      (.leaf 0x2a0f53e54d9)) (.fork (.fork (.leaf 0x9ce4c53) (.leaf 0x2a0e3fc8f633d10143))
      (.leaf 0xb99ee5db946cffae219405f60f673d10e013590d622fe8bf82c309aa2690138))) (.fork (.fork
      (.fork (.leaf 0x34ec8d3) (.leaf 0x274859a562d)) (.leaf 0x2cf3a2ee89d)) (.fork
      (.leaf 0x1641428d015) (.leaf
      (words [0xa4247012f04940af, 0xc922e9ca4826b09, 0x4d57ae47dcf633a0, 0x7a82a73a9c99a7e6,
      0x2e4cadf2a1]))))) (.fork (.fork (.fork (.fork (.leaf 0x9d0673d) (.leaf 0x3294bba))
      (.leaf 0x273d64a58f9)) (.fork (.leaf 0xb38cdf5) (.leaf 0x2e5d9ca52143fe4b10293c9b7))) (.fork
      (.fork (.fork (.leaf 0x178f) (.leaf 0x3710d0f315c085)) (.leaf 0x912a44090d8f11)) (.fork
      (.leaf 0x2a0d4895207) (.leaf 0x4dd52142c30085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13a44e893a04e7939c) (.leaf 0x58fd4d647d908f36e8bd128eca2a)) (.leaf 0x596564d))
      (.fork (.fork (.leaf 0x15fd3634d43) (.leaf 0x9a5)) (.leaf 0xa8228a0488d1f73d60f54))) (.fork
      (.fork (.fork (.leaf 0xa23499f) (.leaf 0x3fc8a482380084)) (.leaf 0xb97ee53)) (.fork
      (.leaf 0xa7fd0a3) (.leaf 0xe8604bc11103a40c102dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15f5037c09b) (.leaf 0xa8b4f62)) (.leaf 0xa23e727)) (.fork (.leaf 0xa83cf57)
      (.leaf 0xb3d2ceba87e8b16ad91fb43650a2405cf5f2f6ca77))) (.fork (.fork (.fork (.leaf 0x4c5cbc9)
      (.leaf 0xa80d7b648551f63fc8f56)) (.leaf 0xb3e2ceeb3912192c409a8)) (.fork
      (.leaf 0x28a94e25365) (.leaf
      (words [0xa33d98a63053c085, 0x54db4dbd1fa47dd0, 0x4b96675905639544, 0x19d6e4368b39e967,
      0x2a23a3068b])))))))

/-- A part of `db7_16`. -/
def db7_16_138 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f24bc7) (.leaf 0x6fec143))
      (.leaf 0x272953854c3)) (.fork (.fork (.leaf 0x1a713174bfd)
      (.leaf 0x122848652123d60f4428d49a2)) (.leaf 0xb99ee5db946cfcb3cace9ae5275a9d2cf733d8cf4c)))
      (.fork (.fork (.fork (.leaf 0x2a0d0514127) (.leaf 0x2ce79d2272f)) (.leaf 0xa8268a9)) (.fork
      (.leaf 0x520d007) (.leaf
      (words [0x8f2e9cb102924a2b, 0xf633a04e0834b0c, 0xea13944e293764db, 0xa8bea1759e16644,
      0xb982b9]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a15a81) (.leaf 0x544c160))
      (.leaf 0x5edd7b3)) (.fork (.leaf 0x9cf4dbb) (.leaf
      (words [0x4b3d08c5626b09a2, 0x90c8431908f3dc4f, 0xd7121b483d20a47f, 0x8a2da896a24288c9,
      0xcf8b3dab95a8b2a1, 0xb3ea])))) (.fork (.fork (.fork (.leaf 0x4ebca63)
      (.leaf 0x4348ff33d8cf483438ca32c6c8c3)) (.leaf 0xf1a3c40f063bf0d0f)) (.fork
      (.leaf 0x2733486d1f3) (.leaf 0xeb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x48292084819204) (.leaf 0x273c9cea7329c9963f58d162d530d1f747c108c26d09ad))
      (.leaf 0x2893592d639)) (.fork (.fork (.leaf 0x1373373cd33) (.leaf 0x4320f632e98084))
      (.leaf 0xa26c13b))) (.fork (.fork (.fork (.leaf 0x192b26cc91d) (.leaf
      (words [0x5f26cc8e02308142, 0xf403510d3a2c44a, 0x84101d40590093d3, 0x554593784c0921c4,
      0xb8d6a3992959795c, 0xb3a6]))) (.leaf 0xae16b83)) (.fork (.leaf 0x427d08b) (.leaf
      (words [0xa4050c11103040a3, 0x8ff93a18dbc29249, 0x4357ac48511fa47d, 0xea7d27246a19a7c6,
      0xa82a9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x4354159)
      (.leaf 0x10ca432109e40d10163d8ce80)) (.leaf 0x2ceb6a85a8d)) (.fork (.leaf 0x3c74eff)
      (.leaf 0x2cf753f536f29dc8e0))) (.fork (.fork (.fork (.leaf 0xf67325cba7)
      (.leaf 0xb3d11f63d8cd22)) (.leaf 0x3280c963230bbb28a88c2)) (.fork (.leaf 0x1bf34e05307)
      (.leaf 0x16674058e8129dc8e7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3838e0c3828e08) (.leaf 0x14e747dcff928ac9ad)) (.leaf 0x2e4b53fd4f9)) (.fork (.fork
      (.leaf 0xb38cc93) (.leaf
      (words [0xe2f90a4828d40a3, 0xe0f3550d4c3488d, 0x1592ee40d1020407, 0x25ea179e5e515be5,
      0x7da5f417c65ef17b, 0x192e64a99246481]))) (.leaf 0x14cd))) (.fork (.fork (.fork
      (.leaf 0x4c4493d) (.leaf 0x48511f6436d0c83d8c8e1)) (.leaf 0x2b85a87e9fb)) (.fork
      (.leaf 0x5efd01f) (.leaf
      (words [0x2f04940cd02dc0af, 0xcb202998a4826b01, 0x8a11f73ddcf582e9, 0x24e2137e4db13584,
      0x678596163c54494c, 0xb9a6065257a45e41, 0xb97aa089d6e7389c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa88ea1f) (.leaf 0x138d0508084)) (.leaf 0x2b936525915)) (.fork (.leaf 0x4dd4f45)
      (.leaf 0xb3de729))) (.fork (.fork (.fork (.leaf 0x1a9b)
      (.leaf 0x6a419285f017b64860f4c3cfcb1c29249a8)) (.leaf 0x48892184838ff33488bba)) (.fork
      (.leaf 0xb995229) (.leaf 0x9d55506530d20b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x58ad629) (.leaf 0x40048e0)) (.leaf 0x2e5559bd659)) (.fork (.fork
      (.leaf 0x17a93744d51) (.leaf 0x84)) (.leaf 0x9cde72d4871214427cff9))) (.fork (.fork (.fork
      (.leaf 0xb9649b5) (.leaf 0x13244c6931035bcd2d2f28bc6)) (.leaf 0x59294e24de92123d089a1))
      (.fork (.leaf 0xb9950df) (.leaf
      (words [0x4304440f50264085, 0xe873748b0c293c1, 0x7dd0a240a90163d1, 0x591137448511fb4,
      0x2a086a49a6]))))) (.fork (.fork (.fork (.fork (.leaf 0x1937053c0af) (.leaf 0x2cf72998085))
      (.leaf 0x2b7d9d2e725)) (.fork (.leaf 0x2e4b3d8cf55)
      (.leaf 0xb3dacec596164e53993884898ff33d10b1329748e1))) (.fork (.fork (.fork (.leaf 0x5374bcf)
      (.leaf 0x54092153144a6726dc085)) (.leaf 0x2e51b3a6b8ba896a19a832a02a7ea9f4a2412144848ff9))
      (.fork (.leaf 0x2b8b4e9537b) (.leaf 0x4e5d0c83ffca63))))))

/-- A part of `db7_16`. -/
def db7_16_139 : Bank ℕ :=
  .fork db7_16_137 db7_16_138

/-- A part of `db7_16`. -/
def db7_16_140 : Bank ℕ :=
  .fork db7_16_136 db7_16_139

/-- A part of `db7_16`. -/
def db7_16_141 : Bank ℕ :=
  .fork db7_16_133 db7_16_140

/-- A part of `db7_16`. -/
def db7_16_142 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de)
      (.leaf 0x13ab4e54c923238bca2f20bc129c4a63)) (.leaf 0x2ced4e7d383)) (.fork (.fork
      (.leaf 0x57ecbdd) (.leaf 0x121547d8ff3)) (.leaf
      (words [0x12482920047f8f74, 0x27329caa72448712, 0xe0ea2c9d7a7429cf, 0x1b3fece9ae56b8ba,
      0x2e5])))) (.fork (.fork (.fork (.leaf 0x1a93050c0b7) (.leaf 0x275b6ac9ab063ecf723dc0918))
      (.leaf 0x2b919d76725)) (.fork (.leaf 0x3dccf5f) (.leaf 0x405cf5e3d74a77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x597565b) (.leaf 0x16344d911fb)) (.leaf 0x645d7af)) (.fork (.fork
      (.leaf 0x17e7382cd51) (.leaf 0xb992b94a8211f64274e803744a34))
      (.leaf 0x2e5db3e2a26a2d28969d6e7529cc9229434508f3d9cf4c3808dfe32589a9))) (.fork (.fork (.fork
      (.leaf 0x2c6ca2b) (.leaf 0x29ff47e88cc)) (.leaf 0x59b95064e78f66)) (.fork (.leaf 0x530d1f3)
      (.leaf 0x1a92538138a48a11f13d30e813748d442f70b1429d8a492690143044c099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d0cf3f) (.leaf 0x137e482c9ad)) (.leaf 0x17b159255bd)) (.fork
      (.fork (.leaf 0x348cd0f) (.leaf 0x11fa3fc8084)) (.leaf 0xe023800dfe))) (.fork (.fork (.fork
      (.leaf 0x1393) (.leaf 0x10dd3d88e80343ca35)) (.leaf 0x2ce3a85ea01)) (.fork
      (.leaf 0x18ff4235029) (.leaf 0x5f01214408101a2fe4b0c239c8c904bc0a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0xae5eb91) (.leaf 0x15fd35b8d43)) (.leaf 0x25c36a0da5b)) (.fork
      (.leaf 0x5384f41) (.leaf 0x2cf7ae351fd47d8111))) (.fork (.fork (.fork (.leaf 0x274d)
      (.leaf 0x13a84db135b437d096423108840090003d88085)) (.leaf 0x53e14ee539100934f0bd4)) (.fork
      (.leaf 0x58d5365) (.leaf 0x17ce56f55124ea8f723d78914)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ff4bf7) (.leaf 0x584c099)) (.leaf 0x273f53dd4c7)) (.fork (.fork
      (.leaf 0x1ab3328cbf9) (.leaf 0x2a0848a11f742250313fc8f56348c9a2))
      (.leaf 0xae5ab8ca85e8949cb12153d8cf4231488c9))) (.fork (.fork (.fork (.leaf 0x2e4d0534143)
      (.leaf 0x9d7a7549d251f6)) (.leaf 0x2b81a2ce893)) (.fork (.leaf 0x14fd4315007) (.leaf
      (words [0x2503340b7028c099, 0x161053414304bc1, 0xd612fe47dcba7292, 0x84ea13944df936c4,
      0x72e9c99a605e4162, 0x275b9cea]))))) (.fork (.fork (.fork (.fork (.leaf 0x6fcdbf1)
      (.leaf 0xa8b2a22a8611f7)) (.leaf 0x2e4d5f357c3)) (.fork (.leaf 0x28b137ecdc7)
      (.leaf 0xb976cf2423cff3))) (.fork (.fork (.fork (.leaf 0x56fca77)
      (.leaf 0x2a08a2812284230f563a049a3)) (.leaf 0x3730dc236e0d0f28d08cc)) (.fork
      (.leaf 0x288d48451fb) (.leaf 0x1bd1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4be52f5)
      (.leaf 0x163f58a91f7049c084)) (.leaf 0x29fb592d641)) (.fork (.fork (.leaf 0x13ab382cd2f)
      (.leaf 0x10c93830d0e323cba629a0a352330084)) (.leaf 0xc6a3158bad28c08c8))) (.fork (.fork
      (.fork (.leaf 0x6a7c929) (.leaf 0xb3dc9b7)) (.leaf 0xb956cf5)) (.fork (.leaf 0x2743431d08f)
      (.leaf 0xb0c268c12f)))) (.fork (.fork (.fork (.fork (.leaf 0x137504c4085)
      (.leaf 0x2e633d88f59)) (.leaf 0x2e676adda95)) (.fork (.leaf 0x9d24f63)
      (.leaf 0x69917a648191f7049c0b7))) (.fork (.fork (.fork (.leaf 0x4284c6b)
      (.leaf 0x11f63d8c085)) (.leaf 0x59e166e5990a70)) (.fork (.leaf 0x27334dfd359)
      (.leaf 0x28c5437908f3d8cdf83740c9031a0161))))))

/-- A part of `db7_16`. -/
def db7_16_143 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49)
      (.leaf 0x10de43290a242390344058e87)) (.leaf 0x191d538d461)) (.fork (.fork (.leaf 0x5ed4be9)
      (.leaf 0xc543148c50)) (.leaf 0xb99ee5db946cffb3d6ce9ae56b8b))) (.fork (.fork (.fork
      (.leaf 0x259f044c107) (.leaf 0x59514ec4e1121c3d309a8)) (.leaf 0x2e559d3e73d)) (.fork
      (.leaf 0x4dd4ffd) (.leaf 0x482cff23a00a48)))) (.fork (.fork (.fork (.fork (.leaf 0x644590f)
      (.leaf 0xa82522848991f6)) (.leaf 0x28a55f1579d)) (.fork (.fork (.leaf 0x1bd93714d6f)
      (.leaf 0x1645)) (.leaf 0xb976cf79cb508f))) (.fork (.fork (.fork (.leaf 0x4bbca63)
      (.leaf 0x43290c43d8ce803438ba6)) (.leaf 0x6a4992a5f092223d48b1b)) (.fork (.leaf 0x698d1f3)
      (.leaf 0x29f4596136548511fb42790944248f433a04bc8293c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x423d08b) (.leaf 0x2b80a8b2a18a2da89348512124828f732c289a2))
      (.leaf 0x1ab759ed5d5)) (.fork (.fork (.leaf 0x12053734d23) (.leaf
      (words [0xa22f28bc82c78085, 0x8d3034b8d223290c, 0xea13904e2938837e, 0xd9d2673e9ce13ae4,
      0xe52b92aa2ca85ea0, 0xb98ae60b97a]))) (.leaf 0xa2f28baa2da8b4))) (.fork (.fork (.fork
      (.leaf 0x175d254c919) (.leaf 0x165453b13844870f4c)) (.leaf 0xb3beb87)) (.fork
      (.leaf 0x1aa7433d02f) (.leaf 0x122847e91f740a8ff231a0c5e3150bca292012e04941110264085))))
      (.fork (.fork (.fork (.fork (.leaf 0x315c113) (.leaf 0xae2412e)) (.leaf 0x2a2d6ad5a79))
      (.fork (.leaf 0x64dcf5f) (.leaf 0xf583d10e873450bac))) (.fork (.fork (.fork (.leaf 0xb954b21)
      (.leaf 0xb96acf2ae290d23808c9a)) (.leaf 0xa82aa00a7d909d3730c64)) (.fork
      (.leaf 0x190f4dcd2fb) (.leaf 0x15c056f945c4be12f429c491f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3564d57) (.leaf 0x3630d6e)) (.leaf 0x53e54e5)) (.fork (.fork
      (.leaf 0x28b7325cc5b) (.leaf 0x48a51f73fc8143)) (.leaf 0x2e67b976e51b3fcf5726b89aa))) (.fork
      (.fork (.fork (.leaf 0x3d149a3) (.leaf 0x275b59e163c58ac084)) (.leaf 0x2e5ba2f68a7)) (.fork
      (.leaf 0x1667431d013) (.leaf 0x14d050c12f049411103d40c102dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa29e8a1) (.leaf 0x10de3d8ce0e3298161)) (.leaf 0x29f7645590f)) (.fork
      (.leaf 0x37fcdf5) (.leaf
      (words [0x7026d89a50534099, 0x8bce2c78b082c1ca, 0x508d323238bfc2f6, 0x33d60e873740dbc3,
      0xc542250354044f6, 0xf94d6519d3a04db9, 0x5f6164857495c856, 0x369cd27296a61a89,
      0x2e64b976cf7ae4a7])))) (.fork (.fork (.fork (.leaf 0x190b) (.leaf 0x4054e80315c8e1))
      (.leaf 0xa8428a89d00f532c809b8)) (.fork (.leaf 0xae15211)
      (.leaf 0x27394d611fa43290c44239088404cff931509b60444099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x531d4c1) (.leaf 0xa85e74b58d108f3d78f5c29dca3526dc143))
      (.leaf 0x2b9759ed64d)) (.fork (.fork (.leaf 0x594cd43)
      (.leaf 0x193147cd03040a101e36e0b142c40084)) (.leaf 0xb99ee5d488d09f3d8cc5328ec9b72384145)))
      (.fork (.fork (.fork (.leaf 0xa8249b7) (.leaf 0x164d48a12244844f442ee8a3526948c304bc084))
      (.leaf 0x405100a40008e1)) (.fork (.leaf 0xae150d1) (.leaf 0x4d913624d60c542f1ca63)))) (.fork
      (.fork (.fork (.fork (.leaf 0x167b058c09b) (.leaf 0x80d20206fccd88)) (.leaf 0xa7e6729))
      (.fork (.leaf 0x2b853d9cf41) (.leaf 0xb3d96795979658595165059390dd3fe0d472f70bda))) (.fork
      (.fork (.fork (.leaf 0x4dfcbc5) (.leaf
      (words [0xa824608e0230814c, 0xcf583d58b1426e09, 0x3710ce40d4ff33d9, 0xfa85da9d6a512154,
      0xb962e4eae22a1]))) (.leaf
      (words [0xa859014d84dc0125, 0x1d486f81a7864417, 0x1422e886020187ac, 0x8a83aa04a7ea5b89,
      0x2a2ca88aa1]))) (.fork (.leaf 0x2a094e3d36d) (.leaf 0x1aa8599ce093454a2b0264085))))))

/-- A part of `db7_16`. -/
def db7_16_144 : Bank ℕ :=
  .fork db7_16_142 db7_16_143

/-- A part of `db7_16`. -/
def db7_16_145 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24ac929)
      (.leaf 0x166947dcff93ddca670494085)) (.leaf 0x59854f1)) (.fork (.fork (.leaf 0x1667324cbdf)
      (.leaf 0x2cfab3a2a0ea7ea89fa24a890a23120f427cffd3fc8f633a00ba72384085))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8ba2ee88c47f11f7))) (.fork (.fork (.fork
      (.leaf 0x1ec304ec0d7) (.leaf 0x1a7463e963c53091f647c508e3a00a48)) (.leaf 0x2cf59d56733))
      (.fork (.leaf 0x130140c4fff) (.leaf 0x2a0ca7fa73c9cb8f553d34b0a29249b4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x163d0494084)) (.leaf 0x272f5ef5791))
      (.fork (.fork (.leaf 0x1a713714d65) (.leaf 0x28a547ecf59))
      (.leaf 0x29fea7d272d48a122648450a24270ff9))) (.fork (.fork (.fork (.leaf 0xfff298ca4f)
      (.leaf 0x29ff36f4d0f)) (.leaf 0x57495c856f8a71)) (.fork (.leaf 0x5975225) (.leaf
      (words [0xc297414304bc0a3, 0x50124008ff33d58b, 0x7f1095423908c407, 0x64df93744bf92144,
      0x64e590963c53994d, 0x69e9a745969])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40090003ff8ffc) (.leaf 0x288f4d6120f47c0ffd3168a5c)) (.leaf 0x1a6558b55d5)) (.fork
      (.fork (.leaf 0x407cd51) (.leaf 0xa24cff23488b0d)) (.leaf 0x59d167259c166e))) (.fork (.fork
      (.fork (.leaf 0x150f) (.leaf 0x36f8bbb2308085)) (.leaf 0x2e5da88ea09)) (.fork
      (.leaf 0x6955031) (.leaf 0x6411902425d029)))) (.fork (.fork (.fork (.fork (.leaf 0xb96ee59)
      (.leaf 0x40b90244068ff23a00a48)) (.leaf 0x28a76a5da71)) (.fork (.leaf 0x5eb4f43)
      (.leaf 0xb3d2cf2b3bacec))) (.fork (.fork (.fork (.leaf 0x2c84b0d)
      (.leaf 0xb98e74948a4f620440084)) (.leaf 0x6a59a8c6a0902f3588bfa)) (.fork
      (.leaf 0x17ad4de52f1) (.leaf 0x28c547ece812f28a6224a40a30264085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3298ca43288ca0) (.leaf 0x5784099)) (.leaf 0x2a03539d4d5))
      (.fork (.fork (.leaf 0x9c94c57) (.leaf
      (words [0xc62920a342384085, 0x8c5d2ff0bf02f98b, 0xd10db8343cca631a, 0xe3fc8f633d58f4c3,
      0x39042590204008ff, 0xb193059e963e5375, 0x9ce27369c]))) (.leaf 0x2e67b976e51b3fe7329cb8b10)))
      (.fork (.fork (.fork (.leaf 0x315c8c9) (.leaf 0x2748540d4c3)) (.leaf 0x2ce9a2c689d)) (.fork
      (.leaf 0x162f422d017) (.leaf
      (words [0x2f04940f502dc099, 0xbe62c30a4f234c1, 0x19cbfa2fc8bf02fa, 0x73d8cf443a04c6a3,
      0x3944db13584bf91f, 0x5e8a05f316645309, 0xa8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x9cd6733) (.leaf 0x2e553d98f53)) (.leaf 0x2461649d8e3)) (.fork (.leaf 0xadecdfb)
      (.leaf 0x2e5d423ce87))) (.fork (.fork (.fork (.leaf 0x165d2c84a77)
      (.leaf 0x11f7343cc570508085)) (.leaf 0x6f69bd06f18ed5)) (.fork (.leaf 0x29ff486520b)
      (.leaf 0xa82272e59395bd48a121448151fd4054e812c2814302e40af))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4e3d38b) (.leaf 0xa2815d54e8122848991f6423cf4c2c409b6)) (.leaf 0x593d64d))
      (.fork (.fork (.leaf 0x1517383cd39) (.leaf 0x11f3230c085)) (.leaf 0x28baa2da7529d38f6a)))
      (.fork (.fork (.fork (.leaf 0x9ce49b3) (.leaf
      (words [0xff3d58bc82c7499f, 0x97c45f092f948a4f, 0x4619145f617ce5f1, 0x76a59920647991a6,
      0x2e6]))) (.leaf 0xb956e53)) (.fork (.leaf 0xa7ed0a1)
      (.leaf 0xa7f29f4a23190447f10313d58e8136e8c5d2fa0be22c84127)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15090564091) (.leaf 0x10dc4228ff23d88e80)) (.leaf 0x8c0e2f9)) (.fork
      (.leaf 0xa7fcf49) (.leaf 0x4e5d0172e9ca77))) (.fork (.fork (.fork (.leaf 0x12f92fc4bcb)
      (.leaf 0xa842a0aa822a02a7e122847d8ff23738c683198c642c80b1e)) (.leaf 0xae52b8aae0120f2c289a2))
      (.fork (.leaf 0x28954df5365) (.leaf 0xa3051fa43790d84248f773a1ce0931a0c54))))))

/-- A part of `db7_16`. -/
def db7_16_146 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb0ba6) (.leaf 0x866c143))
      (.leaf 0x1aad542d46b)) (.fork (.fork (.leaf 0x68a4bfd)
      (.leaf 0x273f9ce27329cba72847dcff236e8c52)) (.leaf 0x9cfa73c9ce2725))) (.fork (.fork (.fork
      (.leaf 0x29f704bc125) (.leaf 0x1209)) (.leaf 0xa7fe89f)) (.fork (.leaf 0x13ab437d003)
      (.leaf 0x28a0a2311f73d08e81374cbbb)))) (.fork (.fork (.fork (.fork (.leaf 0x69bda6d)
      (.leaf 0x11f7422cff2)) (.leaf 0x2a235f6d7a9)) (.fork (.leaf 0x9c94dbd)
      (.leaf 0x2e5d9d7272d485108f3a049a2))) (.fork (.fork (.fork (.leaf 0x13892c74a63)
      (.leaf 0x1a8648650d94238ff23d60e80315cb1b)) (.leaf 0x20127aa9d426f68c69)) (.fork
      (.leaf 0x272548451f7) (.leaf 0x1a6d5f014ca36f8d643510d302c7ca77050c0af))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47d51f1) (.leaf 0x27549cf273a9ce14c348491f73fccdd229a09ad))
      (.leaf 0x274b59a562d)) (.fork (.fork (.leaf 0x1367371cd33) (.leaf 0x10dd3d8c9b70580084))
      (.leaf 0x80240df))) (.fork (.fork (.fork (.leaf 0x63ec91f) (.leaf
      (words [0x512c748e0050c084, 0x8f623a00ca231a0c, 0x3710da422d034405, 0x24ea93a94e591f64,
      0xa85d4fe535d4c]))) (.leaf 0xb99eb97)) (.fork (.leaf 0x9105093)
      (.leaf 0x5e9979647d909f423d02f40a00af)))) (.fork (.fork (.fork (.fork (.leaf 0x405c09b)
      (.leaf 0x36fc8cc)) (.leaf 0x6a5da87)) (.fork (.leaf 0x1d633d4cedb)
      (.leaf 0x2cf79ce167159ad65a591962d4d6cb2029dca5d26d08e7))) (.fork (.fork (.fork
      (.leaf 0x317cbad) (.leaf 0x163447d8f6337e8dbc36e8d222ee8085))
      (.leaf 0xb99acfeae590d93838ca6)) (.fork (.leaf 0x4c5d307)
      (.leaf 0x9d6da62698162854493013d88a770294099)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf5) (.leaf 0x643d0a024748e1)) (.leaf 0x2e4d53fd4f1)) (.fork (.fork
      (.leaf 0xae24c99) (.leaf 0xa2da75b9cbd1fb47cd0953fc8e8129249b80440085))
      (.leaf 0xb99ee5ab3f2cf2a8be8bb9ca90d13d04d292f04b1e2c509a4268812f))) (.fork (.fork (.fork
      (.leaf 0x48749ad) (.leaf 0x29f54850125)) (.leaf 0x2b83a85e9f5)) (.fork (.leaf 0x17a94285021)
      (.leaf
      (words [0x61050c12f04440b7, 0x4bad292492223241, 0xe9179047d8e812f0, 0xea7d9a745f097ae5,
      0x29f]))))) (.fork (.fork (.fork (.fork (.leaf 0xa836a0b) (.leaf 0x40d4ff2))
      (.leaf 0x64a591b)) (.fork (.leaf 0x12f7) (.leaf 0x9d72755482920747ecf733d8cc97324cc5e)))
      (.fork (.fork (.fork (.leaf 0x6a34b15) (.leaf 0x289c9ce8c57))
      (.leaf 0x2c68b102c18a4f28d0a2a)) (.fork (.leaf 0xb975227) (.leaf 0x4070e8029208e0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x15ca57215c657115c2) (.leaf 0x40cca48))
      (.leaf 0x2e4d599565b)) (.fork (.fork (.leaf 0x179d3714d4d)
      (.leaf 0x163f58cd1fa47dd0a24248db931a0125)) (.leaf 0xb99ee5db942754423cf63))) (.fork (.fork
      (.fork (.leaf 0xb3dc9ab) (.leaf 0x29ff8060ef136f0d6e343cc5425488c3))
      (.leaf 0x58f94d64db9206)) (.fork (.leaf 0xb9550cf) (.leaf
      (words [0x4f268c8e10444085, 0x909f40490022998a, 0x3594c24dd120647c, 0x591162e58a15ba5,
      0x6999a605e9179]))))) (.fork (.fork (.fork (.fork (.leaf 0x190504740af)
      (.leaf 0x47d8ff23a00a48)) (.leaf 0x9cee725)) (.fork (.leaf 0x2cf93dc4f49)
      (.leaf 0x537521c3fccb1129a4a4f))) (.fork (.fork (.fork (.leaf 0x14c13144bcf)
      (.leaf 0x4854a4926d8919)) (.leaf 0xa2d0f6b)) (.fork (.leaf 0x4e4537d)
      (.leaf 0x10c93d9c1430264085))))))

/-- A part of `db7_16`. -/
def db7_16_147 : Bank ℕ :=
  .fork db7_16_145 db7_16_146

/-- A part of `db7_16`. -/
def db7_16_148 : Bank ℕ :=
  .fork db7_16_144 db7_16_147

/-- A part of `db7_16`. -/
def db7_16_149 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x588160) (.leaf 0x3ddcba70264085))
      (.leaf 0x2e5f4ea5391)) (.fork (.fork (.leaf 0x5924bdb)
      (.leaf 0x9d6dab058a92154080f723dc0d623508124)) (.leaf 0xae56b8bae0e8b5a24288c))) (.fork
      (.fork (.fork (.leaf 0x1bfb050c0c1) (.leaf 0xa89a75b59e163c58ac084)) (.leaf 0x9ce6737))
      (.fork (.leaf 0x1207428cff9) (.leaf
      (words [0x542c50b0826b09a0, 0x8dbc325cc933178c, 0xda8f4c3d10f42371, 0xe425908e4230f733,
      0x73e9cd121148291f, 0x2e55b3fe9f8a272]))))) (.fork (.fork (.fork (.fork (.leaf 0x59fd679)
      (.leaf 0x3d8c14c)) (.leaf 0x6a157b5)) (.fork (.fork (.leaf 0x647cd59)
      (.leaf 0x2cfca29a89ca252892a24288c9d4e73e9ca91f63d9ce80343c9a8))
      (.leaf 0x2cfab3e2cf6a8b6a05))) (.fork (.fork (.fork (.leaf 0x374ca3b)
      (.leaf 0xa7fced736e4c5526848cd)) (.leaf 0x3588d583538a35)) (.fork (.leaf 0x15c7)
      (.leaf 0x272e4de937448511fb3a04d4434c0bdc2f20a77292411002dc0a30264085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d64f57) (.leaf 0xa29e89fa262896a2550db4348f633830e023290c9a))
      (.leaf 0x1925595d5c9)) (.fork (.fork (.leaf 0x3cfcd0f) (.leaf 0xb112c34a49))
      (.leaf 0x14585159452))) (.fork (.fork (.fork (.leaf 0x53749a5) (.leaf 0x2470915))
      (.leaf 0x2cffa8b69ff)) (.fork (.leaf 0x64c5029) (.leaf 0x1eaa750909f42310883178ba7)))) (.fork
      (.fork (.fork (.fork (.leaf 0xb3eecf9) (.leaf 0x57fc085)) (.leaf 0x274b6a8da63)) (.fork
      (.leaf 0x5914f45) (.leaf 0xb3deb88a2ee893))) (.fork (.fork (.fork (.leaf 0xa7d4b07)
      (.leaf 0x11f7428cff33d88a49)) (.leaf 0x5f097b85eb901d3528be2)) (.fork (.leaf 0x597538d)
      (.leaf
      (words [0x82f28a622974085, 0x901640090003dc4e, 0x28109e423903440a, 0x55f9d3af4d750ca4,
      0x28c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a4c65) (.leaf 0x5d9c0a5))
      (.leaf 0x289d53bd4cf)) (.fork (.fork (.leaf 0x7ffcc57) (.leaf 0x28a89ce4f56))
      (.leaf 0xb99ee5db946cff9d2cb132c409ab))) (.fork (.fork (.fork (.leaf 0x2c449a9)
      (.leaf 0x2e61a8b2a09)) (.leaf 0x2b97a30688d)) (.fork (.leaf 0x15cb409d017) (.leaf
      (words [0x61050c12f04440b7, 0x4bad292492223241, 0xe411f63a04c902f0, 0x669d17c25eb97a45,
      0xa7fa9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x972e5c9) (.leaf 0x3b54ba6))
      (.leaf 0x6a0d915)) (.fork (.leaf 0xa824dcd) (.leaf 0x2e5db3cab8a3808c9a))) (.fork (.fork
      (.fork (.leaf 0x16452c24a77) (.leaf 0x120647dd09f3fccd0f315c8e0)) (.leaf 0x53514ca5300a66))
      (.fork (.leaf 0xa2d51fb) (.leaf 0xd83))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4dcd36d) (.leaf 0x11f742249ad)) (.leaf 0x2a115965641)) (.fork (.fork
      (.leaf 0x14d1371cd3b) (.leaf 0x10c9323c8cc)) (.leaf 0x10de4328ff329388e6))) (.fork (.fork
      (.fork (.leaf 0x253c945) (.leaf 0x9ce121447dcff224608e0)) (.leaf 0xb3fece3)) (.fork
      (.leaf 0xa25d093) (.leaf
      (words [0xac238414304bc099, 0x8dd231a8bac293c9, 0x81d1fe47dd0a23a1, 0x49cb94c14e292144,
      0xa8229f]))))) (.fork (.fork (.fork (.fork (.leaf 0x146f0304091)
      (.leaf 0x2a04a2727343d30b14)) (.leaf 0x6fedbf1)) (.fork (.leaf 0xa284f59)
      (.leaf 0x1a66699135b4c109180444085))) (.fork (.fork (.fork (.leaf 0x11f7314cbc1)
      (.leaf 0xa8355c547d8ffd3fc8e803588bbb2c24a350440084)) (.leaf 0x9d5a74c9d091f5)) (.fork
      (.leaf 0x27414e3535f) (.leaf 0x69d990f5ea9205292091d04940a5))))))

/-- A part of `db7_16`. -/
def db7_16_150 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c2cb07) (.leaf 0x10284099024))
      (.leaf 0x194d5455463)) (.fork (.fork (.leaf 0x18ff315cbef)
      (.leaf 0x162d5754dba3588d42343cc52)) (.leaf 0x2e67b3fcf773d60f563d38f4c))) (.fork (.fork
      (.fork (.leaf 0x273b050c111) (.leaf 0x191f26a091d)) (.leaf 0x2e679d6e741)) (.fork
      (.leaf 0x4e25003) (.leaf
      (words [0x2504440cd028c085, 0x8c9058414304bc1, 0xa00d0f2920a3b26b, 0xe59e163c58a11f73,
      0xb7c6ac1a9c6a49a7, 0xb38a]))))) (.fork (.fork (.fork (.fork (.leaf 0x64dd935)
      (.leaf 0x165b050c084)) (.leaf 0x29ff5eed7a5)) (.fork (.leaf 0x8ba4dd1)
      (.leaf 0xa7d1228489921c482d0a24270ff9))) (.fork (.fork (.fork (.leaf 0x137d2c24a63) (.leaf
      (words [0xa2315cb1d2c189a0, 0xf443d08e0a36e0c, 0x8610d94238f4b3d2, 0x9d6e73a9cca7264,
      0x2a02a7e289]))) (.leaf 0x6ad994e5f98f76)) (.fork (.leaf 0x6a65229) (.leaf
      (words [0x14298ca49050c110, 0xf563a04d4434c0b, 0xe2936548511fb428, 0x25e7565a596138e4,
      0x72e6a19a7c641190, 0x2])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x432d0c9)
      (.leaf 0x486c9ad)) (.leaf 0x2733594d62b)) (.fork (.fork (.leaf 0x13013584d2f)
      (.leaf 0x6ac8f720580084)) (.leaf 0x5384131))) (.fork (.fork (.fork (.leaf 0x17b726ac919)
      (.leaf 0x16583d4c9b7)) (.leaf 0xb94eb7b)) (.fork (.leaf 0x7aad0a1)
      (.leaf 0xa89aa1a9d7a75c58ad0ca4310e873740dbc2f20bad230c1250444099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x374c127) (.leaf 0x297c085)) (.leaf 0x2b8b6aa5a7d)) (.fork (.leaf 0x6a9cf67)
      (.leaf 0x16584e093744058f4d2c40a4f26a09a3))) (.fork (.fork (.fork (.leaf 0x3734c65)
      (.leaf 0x47d8f6337e8df83248c66230c085)) (.leaf 0xb93ace6adf90c737d8c8e)) (.fork
      (.leaf 0x193f4e7d2f5) (.leaf 0x137342880a30264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x36fcdbb) (.leaf 0x424cc5f)) (.leaf 0x53d54e7)) (.fork (.fork
      (.leaf 0xa824c6b) (.leaf 0x11f73fc89a3)) (.leaf
      (words [0xd22c789b624b0111, 0x8f623d58f543808d, 0x28903140a9028407, 0xe482920747ed0d14,
      0xa18a31a8979d2273, 0x2e5dae2a])))) (.fork (.fork (.fork (.leaf 0x103124b48e7)
      (.leaf 0xb952b899cb521447d90db4320f44238414d)) (.leaf 0xa80e9f5)) (.fork (.leaf 0x5d7501d)
      (.leaf
      (words [0x813158c542f1c9b6, 0x90884050f723dc0e, 0x3051f743290c4423, 0xe59e163c54494fe5,
      0xe4aa89a75b9d2e72, 0xb982]))))) (.fork (.fork (.fork (.fork (.leaf 0xa31e8c1)
      (.leaf 0x1a83268c918)) (.leaf 0x2a0f64bd911)) (.fork (.leaf 0x4284e87)
      (.leaf 0xb932cf7adf273a9cda72c9caa72647dd0c54224df436f0d233268c5428d08cc))) (.fork (.fork
      (.fork (.leaf 0x1947) (.leaf 0x13753d08f40)) (.leaf 0xa8928bc9d50f69)) (.fork
      (.leaf 0xb3b521b) (.leaf 0x1a7747dcc683150bfc2fe8ba7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53bd4e9) (.leaf 0x2ce2a82122647d90dc423cf40)) (.leaf 0x2ce7599d653)) (.fork (.fork
      (.leaf 0x16793824d41) (.leaf 0x2e5469e51f336ec084))
      (.leaf 0x2e67b976a06a2c2892a24273d483d1f0427d08f3a1cdbf3148ba726b012f))) (.fork (.fork (.fork
      (.leaf 0xae149a3) (.leaf
      (words [0x9e23808c304bc085, 0x8bc62c189b826d89, 0xd10e8136f8d3031a, 0x8489121847d8ff23,
      0x928592937a4dd122, 0x29f4a25272c6a41]))) (.leaf 0x574946a4c08927)) (.fork (.leaf 0xb3b50cf)
      (.leaf
      (words [0xac248891c050c099, 0x8bca2f18a7626d89, 0x6e8d443454c6a2fe, 0x1404d0003a04dd23,
      0x21448151fd422903, 0x3964453053744bf9, 0x2a089cba72464]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17af04bc0a3) (.leaf 0x599cd44343c084)) (.leaf 0xa83673d)) (.fork
      (.leaf 0x2b973dccf45) (.leaf 0x6a79a9c64c14f348910c940c9017350cbd92c6ca7729749b524b40af)))
      (.fork (.fork (.fork (.leaf 0x13a13264bc7) (.leaf 0x121547dd0352c74b082998918))
      (.leaf 0x11fa4248dc2316811d)) (.fork (.leaf 0x2a2f4eb5371)
      (.leaf 0x599cd4634d8bf62f10a310264085))))))

/-- A part of `db7_16`. -/
def db7_16_151 : Bank ℕ :=
  .fork db7_16_149 db7_16_150

/-- A part of `db7_16`. -/
def db7_16_152 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26ac9a9)
      (.leaf 0x272e48511fb3a04b0c26b09a0238412f)) (.leaf 0x17bd53bd457)) (.fork (.fork
      (.leaf 0x5d8cbe9) (.leaf 0x5910ff226dc143)) (.leaf 0xb99ee56b9468a1))) (.fork (.fork (.fork
      (.leaf 0x218704bc0e9)
      (.leaf 0x69d9a6c64397be5ef17b658d14e947dcc673150be52ee8a73299c919230c085))
      (.leaf 0x2cfd9d76737)) (.fork (.leaf 0x135d4235001)
      (.leaf 0x91ca30a47dd0ca431108e4220ff93d8ca35)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f757d7) (.leaf 0x272504bc110)) (.leaf 0x27535f75795)) (.fork (.fork
      (.leaf 0x1a9d37d4d5f) (.leaf 0x2a084279096)) (.leaf 0x14eb))) (.fork (.fork (.fork
      (.leaf 0x2c54a4f) (.leaf 0xb3b50d2)) (.leaf 0x6a019185ec12103d00b07)) (.fork
      (.leaf 0x63ed1f3) (.leaf 0xa7f94e653550a2427901440008e1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x407d01b) (.leaf 0x47dcc68314cbc6)) (.leaf 0x1a8d593d5d5)) (.fork (.fork
      (.leaf 0x434ce03) (.leaf 0x29fba23d22848491f63fc8f563d04b0d2678085))
      (.leaf 0x69e9a7869d9a74))) (.fork (.fork (.fork (.leaf 0x59349a3)
      (.leaf 0x163e4d6d0164050ff23d8c8e104b8084)) (.leaf 0x2e67a89ea0f)) (.fork (.leaf 0x6a0d033)
      (.leaf
      (words [0xa729c89b626b0919, 0x90133d30e81348cb, 0x6f521c47dd0a0422, 0x25ed979b5e416345,
      0x7389cba7247aa9d4, 0x22a06a7d28a09cf2, 0xa8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x26bc13b) (.leaf 0x47d90893fcc111)) (.leaf 0x2a036a1da75)) (.fork (.leaf 0x5f9cf77)
      (.leaf 0xa80c127))) (.fork (.fork (.fork (.leaf 0xb394b11) (.leaf 0x9d252293d888cc))
      (.leaf 0x9cf27329ca108936e8c52)) (.fork (.leaf 0x17d14e652ef)
      (.leaf 0x9d75a714ebd3974d6d016400cf713d8cbca29880a30264085)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x34f0d3a34e0d36) (.leaf 0x64a4143)) (.leaf 0x2a2f54554d9)) (.fork
      (.fork (.leaf 0x27553264c57) (.leaf 0x3fc8f633d10142)) (.leaf 0x12143148bad232412f))) (.fork
      (.fork (.fork (.leaf 0xd6f24cc8d3) (.leaf 0x2a2c6ad5a79)) (.leaf 0x2cfda31689d)) (.fork
      (.leaf 0x5935015) (.leaf
      (words [0xc3050c11103d40b7, 0x8a66293c92224708, 0x370f763dd0e81383, 0xe4dd936c47d90de4,
      0x65a59394fe4e2937, 0x2a17a231a7e6439]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x275e9d7275a9d62756) (.leaf 0x590963858b8085)) (.leaf 0x6435903)) (.fork
      (.leaf 0xb3dce0f) (.leaf 0x2e5db3e9a8f5f6121443750d140d50022c309ad2680163))) (.fork (.fork
      (.fork (.leaf 0x5ed4b0b) (.leaf 0xd0f315c085)) (.leaf 0xa7e28909ca0f412c209a0)) (.fork
      (.leaf 0xa88d20b) (.leaf 0x4850e81293c14304440a30264085))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x4ebd3ab) (.leaf 0x163f48551f6423cbd029a4a3b28a89b7)) (.leaf 0x2b8559bd645))
      (.fork (.fork (.leaf 0x162d36fcd45) (.leaf 0x192553a1461))
      (.leaf 0x2e67b976e5048a10c43d8cf533d048e1))) (.fork (.fork (.fork (.leaf 0xa2849b3) (.leaf
      (words [0xa297c9b62688084, 0xd30348cb1e2c74b, 0xd88f563d4cf4c3a0, 0x7425908c40d10163,
      0x226487121147d90c, 0xf94c24df135a4c09, 0x5f197b75e4965453, 0x2a64a191d63e97ce,
      0x1a6664d993064b99, 0x952e50b3bacec6ab, 0x2e5ab]))) (.leaf 0x980238084)) (.fork
      (.leaf 0x2a15431509d) (.leaf 0x2726530535847ed02a3a1cba7293c9b704bc1270264085)))) (.fork
      (.fork (.fork (.fork (.leaf 0x163d0494099) (.leaf 0x69b40b6)) (.leaf 0xa26e72f)) (.fork
      (.leaf 0xa8bcf75) (.leaf 0x53d938e489901726e09b6))) (.fork (.fork (.fork
      (.leaf 0x135d3154bcb) (.leaf 0x2a0869b566653f93a94db522648491f643710c7428109e0534084))
      (.leaf 0xb3dacecb38921d)) (.fork (.leaf 0x28c54ebd367) (.leaf 0xb954c96))))))

/-- A part of `db7_16`. -/
def db7_16_153 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f74bd9) (.leaf 0x1a365d98ac5))
      (.leaf 0x273753bd4c3)) (.fork (.fork (.leaf 0x69f4bfd) (.leaf 0x5960ff226dc9a2))
      (.leaf 0x2cff3ddcb1526ac13b))) (.fork (.fork (.fork (.leaf 0x2b7d053412f)
      (.leaf 0xae0ab7a9d22725)) (.leaf 0xa26688f)) (.fork (.leaf 0x14d1425d00b) (.leaf
      (words [0x2f04440b7028c099, 0x491c230c14d050c1, 0x150bc42eb4a4928c, 0x137e0d4434a4c903,
      0x3764db122547d8e8, 0x916784ea13944e29, 0xa85e9f690da2ce5e, 0xb982b90]))))) (.fork (.fork
      (.fork (.fork (.leaf 0x6a5da95) (.leaf 0x4e94085)) (.leaf 0x2b915f857af)) (.fork
      (.leaf 0x2753380cdbf) (.leaf 0xb97675c9cb508f))) (.fork (.fork (.fork (.leaf 0x14dd2c1ca69)
      (.leaf 0x164c5929646489922248512124838d3228d08c3)) (.leaf 0x259e90da2ce8598dbd)) (.fork
      (.leaf 0x273d48951f3) (.leaf 0xf09))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x484d211)
      (.leaf 0x1633424cdd036f0c6831509ad)) (.leaf 0x28a95965635)) (.fork (.fork (.leaf 0x4dfcd33)
      (.leaf 0x275d)) (.leaf 0x260084))) (.fork (.fork (.fork (.leaf 0x69d4927) (.leaf
      (words [0x1b297c9a124608e0, 0x521240d4f3f3a00b, 0xec17a659294f9489, 0xe6a71a92643990c5,
      0xe59b946cf7a83e88, 0x2]))) (.leaf 0xae3eb83)) (.fork (.leaf 0x9cbd089)
      (.leaf 0x58f14d54dbd35a48511fa47d90a0425901236f0d302e9ca4904440c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26c087) (.leaf 0x13872c4c085)) (.leaf 0x2cff6acda87)) (.fork
      (.leaf 0x9cacf45) (.leaf 0xa83d92f643990c))) (.fork (.fork (.fork (.leaf 0x402cbd3)
      (.leaf 0x47d8ff236fc084)) (.leaf 0x3838e0437e8d2328e88d2)) (.fork (.leaf 0x20214df532d)
      (.leaf 0x139729dc1110264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a1ce81)
      (.leaf 0x539d1fa47d89ad)) (.leaf 0x2e67544d4f1)) (.fork (.fork (.leaf 0xb3fcca7) (.leaf
      (words [0x4828d497a2570143, 0x4d4c3488c5f2f90a, 0xfc8f453a04e0f356, 0x25ea179e5e512ee3,
      0x7da5f417c65ef17b, 0xc592e64a99246481, 0x9cbe5b8860194b64, 0xb3eeb95]))) (.leaf
      (words [0x142c48b0626e08c9, 0x4dbb314cbbb2c68b, 0x590103ddcf563d0, 0x427909540d102e4,
      0x4c2484920b47f90a, 0x27289c9da865939, 0xa28289ea27288e9d, 0x2e67a29a8a2])))) (.fork (.fork
      (.fork (.leaf 0x4dd499f) (.leaf 0x2cf64368f63268c8e1)) (.leaf 0x2b8fa8be9f9)) (.fork
      (.leaf 0x5f1d021) (.leaf 0x47dcf77292014504bc12504440cd02dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0xae06b7d) (.leaf 0x29ff8055bf2)) (.leaf 0x64a5927)) (.fork
      (.leaf 0x4e24f59) (.leaf 0xb3dd35b4220a63))) (.fork (.fork (.fork (.leaf 0x24652c54ad9)
      (.leaf 0x47d8f583740d3234c0a34050c085)) (.leaf 0x4e393844de8ffd34c0bc8)) (.fork
      (.leaf 0x537d377) (.leaf 0x58a935e47d91f22eec8c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x58e5635) (.leaf 0x101d24648e0)) (.leaf 0x2e5d59c5661)) (.fork (.fork
      (.leaf 0x5efcd51) (.leaf 0x1017)) (.leaf 0xb99ee5d9cb6726485108f))) (.fork (.fork (.fork
      (.leaf 0x28d4a2b) (.leaf 0x29ff6fa5bd66f30f413b48d6f)) (.leaf 0x59494ea4e0921a3d289ab))
      (.fork (.leaf 0x4d651f1) (.leaf 0x2a06a7f1a986a49a9069e9a74590963c4274d65351cb2129c4919))))
      (.fork (.fork (.fork (.fork (.leaf 0x1a3703a40b9) (.leaf 0x59ecf62382cd44))
      (.leaf 0x2b819d2e72b)) (.fork (.leaf 0x2e553da4f53) (.leaf 0x4e5d0173d78a77))) (.fork (.fork
      (.fork (.leaf 0x14ff323cbd1) (.leaf 0x47dcbbb28ac085)) (.leaf 0x2cf8b3bace4a25c11d)) (.fork
      (.leaf 0x4e4537f) (.leaf 0xf663d701430264085))))))

/-- A part of `db7_16`. -/
def db7_16_154 : Bank ℕ :=
  .fork db7_16_152 db7_16_153

/-- A part of `db7_16`. -/
def db7_16_155 : Bank ℕ :=
  .fork db7_16_151 db7_16_154

/-- A part of `db7_16`. -/
def db7_16_156 : Bank ℕ :=
  .fork db7_16_148 db7_16_155

/-- A part of `db7_16`. -/
def db7_16_157 : Bank ℕ :=
  .fork db7_16_141 db7_16_156

/-- A part of `db7_16`. -/
def db7_16_158 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x1a9f3d88dfb244c0a5))
      (.leaf 0x2cf34e8537f)) (.fork (.fork (.leaf 0x15d52fe4bdf) (.leaf 0x121547d8c51))
      (.leaf 0x2a24a2f27543db0f6a))) (.fork (.fork (.fork (.leaf 0x1a8104c40b9)
      (.leaf 0x29fea7d17a447d90a13fc8d623560d4e2c800b6)) (.leaf 0x2b8b9d5672b)) (.fork
      (.leaf 0x2e653ddcf57) (.leaf 0x167d59bd6673ddce0e3820dff3510a77)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5955653) (.leaf 0x16572c4c084)) (.leaf 0x59e566f)) (.fork (.fork
      (.leaf 0x17d93804d4d) (.leaf 0x47d8ff3)) (.leaf 0xb975229437508f))) (.fork (.fork (.fork
      (.leaf 0x2aeca31) (.leaf 0x29ff69b4bba)) (.leaf 0x59614f04e209b7)) (.fork (.leaf 0x4e2d223)
      (.leaf 0x191f24700af))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c48f103c38f0c)
      (.leaf 0x10003ff8ff3)) (.leaf 0x179758b55bf)) (.fork (.fork (.leaf 0x325cc8d)
      (.leaf 0xae068933fc8f5f)) (.leaf 0xc5e3170c5a))) (.fork (.fork (.fork (.leaf 0x4e249b9)
      (.leaf 0x47e91f643750a33fccf62)) (.leaf 0xa82ea01)) (.fork (.leaf 0x638d025) (.leaf
      (words [0xb626b012f04940af, 0xbe82c80a4826e09, 0xd10e80343cc8e315, 0x8488921447dcf483,
      0x8fa5eb97525d2122, 0x8a7389cba72669f9, 0x2e4ab3]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xae36b8b) (.leaf 0x3624d6e)) (.leaf 0x2e67652d931)) (.fork (.leaf 0x5244ef1)
      (.leaf 0x2e52b3deb8a489120b47e90c54248e023730dba3248bdc2688111))) (.fork (.fork (.fork
      (.leaf 0x9ce4b1f) (.leaf 0x11f6422cff229a0a490444085)) (.leaf 0x53e14ee539100734f0bd4))
      (.fork (.leaf 0x5765307) (.leaf 0x163f47dd0a042310164050e81)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2fc4bed) (.leaf 0x69540b9)) (.leaf 0x274153e54c3)) (.fork (.fork
      (.leaf 0x1a9f324cbfd) (.leaf
      (words [0x4826d09a42688919, 0xf4334b0d0e2c30a, 0x8451f03fc8f523d3, 0x29c9138c4d612194,
      0xb992e6]))) (.leaf 0x2e67b976e5126d09b2))) (.fork (.fork (.fork (.leaf 0x2cf1056413b)
      (.leaf 0xf623d78f5c)) (.leaf 0x2b81a2ce88d)) (.fork (.leaf 0x53c5007) (.leaf
      (words [0x3526b08c305340a3, 0xcdbc350cc572eb4a, 0x22d01440290003a1, 0xc47d90ca431108e4,
      0x63c58a131a4c4121, 0x42b7c9cea7266a19, 0xb982e4cae]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bd86f59bd46f49bd0) (.leaf 0x11f736ecd22)) (.leaf 0x2cf55f657bf)) (.fork
      (.leaf 0xa284dc7) (.leaf 0x2e5db3d5aa864710d140a90284074f683568bf2))) (.fork (.fork (.fork
      (.leaf 0x14f12c74a6b) (.leaf 0x11f7428908e3fcce80315cba72c288e00494084))
      (.leaf 0x31a0c5e3150ba7)) (.fork (.leaf 0x9d4d1f7) (.leaf 0xc3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x48a5227) (.leaf 0x2a18a2da755481d1f7)) (.leaf 0x28c759f5637)) (.fork
      (.fork (.leaf 0x139f37fcd2d) (.leaf 0x2e56b38eb7d48992124324dfe37dcd233438ca22c68a3423808cc))
      (.leaf 0x1a8e64997be3d38b13))) (.fork (.fork (.fork (.leaf 0x1a9126d492d)
      (.leaf 0xb93ecf748949b7)) (.leaf 0xb946ce3)) (.fork (.leaf 0x274b432d08b)
      (.leaf 0x9c997ae481902a3fc8f403a1cbc129209b626b012f049c0b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x135b044c087) (.leaf 0x1a8f26ac918)) (.leaf 0x2e556a9da99)) (.fork (.leaf 0x9d04f57)
      (.leaf 0x2cf7a8b1207427d01734a4a7724b48e0))) (.fork (.fork (.fork (.leaf 0x4234c57) (.leaf
      (words [0x662ee88cc2308085, 0x8dbc3588d2e343cc, 0x838e0c37e8df8373, 0x4404d00a3d8ce813,
      0x93658a936c48a103, 0x9cba7246a79]))) (.leaf 0x4eb93a44e68a62)) (.fork (.leaf 0x272d4de535f)
      (.leaf 0x166458ad4fd53050c940510123d8cc8f3150bdc))))))

/-- A part of `db7_16`. -/
def db7_16_159 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c4a2b) (.leaf 0x47f11fa))
      (.leaf 0x190d535545d)) (.fork (.fork (.leaf 0x17ab31a4be7) (.leaf 0x164c539137c3d1099f))
      (.leaf 0xa2d520b))) (.fork (.fork (.fork (.leaf 0x244b04940ff) (.leaf 0x26d09a926808e1))
      (.leaf 0x2e519d0e741)) (.fork (.leaf 0x13714285001) (.leaf
      (words [0x61050c12f04440b7, 0x8b202c7492223241, 0x588d4d348cc8f2fe, 0x13748dd03718dbc3,
      0x1f640c4f583d10e8, 0x397c25eb97a45e41, 0xa7fa9f664]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x190864199046409900) (.leaf 0xa88d1f6)) (.leaf 0x28995ee579b)) (.fork (.fork
      (.leaf 0x1ab53834d65) (.leaf 0xff2)) (.leaf 0xb97a72d423cf773d24e87))) (.fork (.fork (.fork
      (.leaf 0x29dca63) (.leaf 0xf573d04d0e315ca49)) (.leaf 0x6a299225ee921a3d28b13)) (.fork
      (.leaf 0x64a5227) (.leaf
      (words [0x1003d40b7028c099, 0xe862fe8bdc293c1, 0xd65214404d002400, 0xb5e7563f535537e4,
      0x69dd7a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x422d089)
      (.leaf 0x6a1591a59294e24bc52123d08b0c2c289a22680929)) (.leaf 0x1aab59cd5d5)) (.fork (.fork
      (.leaf 0x11f136e4d23) (.leaf 0xa8468a9a2754c247ed0c73fc8f493734d22343ca49))
      (.leaf 0x274a9d22742))) (.fork (.fork (.fork (.leaf 0x166d) (.leaf
      (words [0x5e2fe8b1026a09a2, 0x8e023718d623238c, 0xd0f4c3d20f443d0, 0x743490c8425908f4,
      0x5d553b1384487120, 0x59a8e6a21a666981, 0xa86275b9d3e72d6a, 0x96ae52b8dae2aa2d,
      0x2cf6b3aab]))) (.leaf 0xb3a6b7b)) (.fork (.leaf 0x1a9d431502f) (.leaf 0x273948a0143))))
      (.fork (.fork (.fork (.fork (.leaf 0x2fcc0af) (.leaf 0x164d2c24084)) (.leaf 0x2a196a85a79))
      (.fork (.leaf 0x64a4f57) (.leaf 0xa81a89e9cd8f49))) (.fork (.fork (.fork (.leaf 0xb92cb21)
      (.leaf 0xa85e8b359e964229c8085)) (.leaf 0xa29289aa2410953710c5c)) (.fork
      (.leaf 0x18ff4d6d2fb) (.leaf 0x2a2c63fd7a65e912ee437d08d40790033dc4ca72f2ca5d2924a2b))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0xf063c10f02))
      (.leaf 0x53e54dd)) (.fork (.fork (.leaf 0xa284c5f) (.leaf 0x3fc8f63))
      (.leaf 0x2e67b976e51b3fe72e3d58b10))) (.fork (.fork (.fork (.leaf 0x3b5c935)
      (.leaf 0x167a59e163e58f0084)) (.leaf 0x2e5da2ee8a1)) (.fork (.leaf 0x5985015)
      (.leaf 0x2a2fa85d4fe535936c48190de43710ca43110144000f633a04d3234b0a3b)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa276899) (.leaf 0x17e305800a2)) (.leaf 0x29f5646590d)) (.fork
      (.leaf 0xb97ce0d) (.leaf 0x2e5db38a75b9ca5a8b69e9a70437508940d4b1e26d8160))) (.fork (.fork
      (.fork (.leaf 0x17d5) (.leaf 0x10023ff8ffc2f18bc4)) (.leaf 0xa7fa8969cb8f4d)) (.fork
      (.leaf 0xae0d213) (.leaf 0xa7d52142c3012f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x147651d147251c146e) (.leaf 0x47d908f28eca2a)) (.leaf 0x2b8f59f5649)) (.fork (.fork
      (.leaf 0x5914d43) (.leaf 0x64bd91d5edd65659514ec51a921c4028f4c34e8a67))
      (.leaf 0x27309c9908f315c9b4))) (.fork (.fork (.fork (.leaf 0xa7fc9ab)
      (.leaf 0x29f8a7d921148190923d10f3f3174b082c189a5)) (.leaf 0x3500d3634b0d2234388d3)) (.fork
      (.leaf 0xaded0cb) (.leaf 0xa7e28909ca272653e14f653d14e453714c1423108a3d10f4229a49a5))))
      (.fork (.fork (.fork (.fork (.leaf 0x16650534099) (.leaf 0x63ec110)) (.leaf 0xa7d6727))
      (.fork (.leaf 0x2b7b3d7cf45) (.leaf 0x59e0f703d8ca77))) (.fork (.fork (.fork
      (.leaf 0x4de4bc7) (.leaf 0x1a966a51a906a39a8c48551f63fcc918230c084)) (.leaf
      (words [0xdc57495c856f8099, 0x960457e95f057995, 0x8d962c5889618583, 0x8597965459296405,
      0x167c59c966]))) (.fork (.leaf 0x29ff4e1536d) (.leaf 0x3ddcf5d3824d233248a63))))))

/-- A part of `db7_16`. -/
def db7_16_160 : Bank ℕ :=
  .fork db7_16_158 db7_16_159

/-- A part of `db7_16`. -/
def db7_16_161 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d)
      (.leaf 0x274f53fd4d14e6d1f743110a040510003ff8ff93d98e8136e8161)) (.leaf 0x59454e9)) (.fork
      (.fork (.leaf 0x5964bdf) (.leaf 0x1644432cff23d889b7))
      (.leaf 0xb3fecf5b3a6a06a812a02a7fa74b9cd921c3d38f4a))) (.fork (.fork (.fork
      (.leaf 0x1e9704440d7) (.leaf
      (words [0x3034b0d22050c110, 0x11fb3a04d443500d, 0xe3938a4e21365485, 0x4a2a28a69cba7244,
      0x29f]))) (.leaf 0x2cf39d5672f)) (.fork (.leaf 0x12f1407d001)
      (.leaf 0x6a51a865ef17b6487101d3fccf543538be62c80b1a2c34a49)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ead7a7) (.leaf 0x26948c2)) (.leaf 0x272d5ed5793)) (.fork (.fork
      (.leaf 0x1a6136e4d5f) (.leaf
      (words [0xd03488d0f2c78a49, 0x8f543d30f443d04d, 0x7ed1f6431d01c3d5, 0xe56f94c24e4138a4,
      0x7386a017d95f357b, 0xea8b0a29a8a09cfa, 0xa83aa0aa822a04a7, 0x2e62b982e52])))
      (.leaf 0xa8b2a22a86120a))) (.fork (.fork (.fork (.leaf 0x3d5cb1f) (.leaf 0xa7fc9a4))
      (.leaf 0x51b14625160a67)) (.fork (.leaf 0x594d21b)
      (.leaf 0x2b8459692143fccf5629dc9ac26949a22384143))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ddcf71) (.leaf 0x14db486cbad26b49a1)) (.leaf 0x194359cd5c9)) (.fork (.fork
      (.leaf 0x4054d45) (.leaf 0x9ce4b0d)) (.leaf 0x58b962c58a9628))) (.fork (.fork (.fork
      (.leaf 0x53dc9b9) (.leaf 0x2a0f597165a5961641)) (.leaf 0x2e51a866a0f)) (.fork
      (.leaf 0x68b5031) (.leaf 0xa81a9fea7da72e48a1214484120b4280e81315c12f)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb966e55) (.leaf 0x4c1c084)) (.leaf 0x28976a25a71)) (.fork
      (.leaf 0x5d74ef5) (.leaf 0xb142c48b10))) (.fork (.fork (.fork (.leaf 0x2a21)
      (.leaf 0x9d24f6234bcd230440085)) (.leaf 0x64c192664710273568bf2)) (.fork
      (.leaf 0x17a94dc52f1) (.leaf 0x135a24a40a30264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3270c9a3260c96) (.leaf 0x7abc127)) (.leaf 0x29f5537d4d7)) (.fork (.fork
      (.leaf 0x31acc57) (.leaf 0xb95273a48a50123fc8f633d10e80))
      (.leaf 0xb99ee5db944f633d58f4c26b09aa))) (.fork (.fork (.fork (.leaf 0x24d48c9)
      (.leaf 0x2a2c436d0a3)) (.leaf 0xa28689f)) (.fork (.leaf 0x162b422d013) (.leaf
      (words [0x4826b09a2050c099, 0xff23a00df92f78a, 0xdb135a4d612fe47c, 0xa59916584e693944,
      0xa1764397d25f3166, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x9cd672f)
      (.leaf 0x9d74f62)) (.leaf 0x63bd8d9)) (.fork (.leaf 0x2a2f3834dd1)
      (.leaf 0x2e5dae2d4f6423ce8726d89b2))) (.fork (.fork (.fork (.leaf 0x165b2c6ca71)
      (.leaf 0x2a0647dcd0f315c143)) (.leaf 0x69d9a6c6988928)) (.fork (.leaf 0x29fd484520b)
      (.leaf 0x121448292053a04a4f050c12504440a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e1d383) (.leaf 0x2e5ba2da8a7)) (.leaf 0x594d645)) (.fork (.fork
      (.leaf 0x14ff37dcd39) (.leaf 0x3488c8e230c084))
      (.leaf 0x43790ca42890a04279096423103440a9016))) (.fork (.fork (.fork (.leaf 0x9cbc9a9)
      (.leaf 0x17c45ed165a4e352f148a501e2fa09a42688919)) (.leaf 0xb976e4b)) (.fork
      (.leaf 0x28c7437d095) (.leaf 0xa82565848a11fc3a04bad04bc127)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14eb04ec091) (.leaf 0x17c105080a3)) (.leaf 0x97de1bf)) (.fork (.leaf 0xa7d4f41)
      (.leaf 0x58a94c24db935a4810fff3fcca5e))) (.fork (.fork (.fork (.leaf 0x2f6cbc7)
      (.leaf 0x5e7179251a930247d8f6736f8d603528bf72f1cbbb28d491d2454084)) (.leaf 0xa8baa24a869207))
      (.fork (.leaf 0x288d4de5363) (.leaf 0xa86966705341100264085))))))

/-- A part of `db7_16`. -/
def db7_16_162 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1b) (.leaf 0x1a6c5e711fc))
      (.leaf 0x1a9953dd46b)) (.fork (.fork (.leaf 0x19413264bef)
      (.leaf 0xa81a72e9c9122847dd0a03a04143)) (.leaf 0xb99ee5db946cffb3d6ce99cb8f4d))) (.fork
      (.fork (.fork (.leaf 0x289b04ec11d) (.leaf 0xf61)) (.leaf 0xa7f688d)) (.fork
      (.leaf 0x13a94364ffd) (.leaf 0x6a31a7759396445731228482d0314040ff93588bfa29dca4f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x699da63) (.leaf 0x37ec14c)) (.leaf 0x2a155f357a5)) (.fork
      (.leaf 0x373cdbb) (.leaf 0xb9768979d7272d423c9a2))) (.fork (.fork (.fork
      (.leaf 0x13892c84a5f) (.leaf 0x48610d93d2cf443438c572c6cb06)) (.leaf 0x1a2c6889a186838bfb))
      (.fork (.leaf 0x272548551f3)
      (.leaf 0x272464354c248551fa47d908e3a04c562c5012502dc0af0264085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x46991a446891a0) (.leaf 0x273c481d1f04230ff9299c9ad))
      (.leaf 0x273d598562f)) (.fork (.fork (.leaf 0x135d36fcd31) (.leaf 0x4e24085))
      (.leaf 0x69b40b9))) (.fork (.fork (.fork (.leaf 0x5f64915)
      (.leaf 0xa85e75c53f94d753093aa4e5935a47d8f723dc0dd23730db80584084)) (.leaf 0xb986b8f)) (.fork
      (.leaf 0x8b3d089) (.leaf 0x4080d503538be82f988d323240a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3db4159) (.leaf 0x34c48cc)) (.leaf 0x2b956ad5a85)) (.fork (.leaf 0x3b94edb)
      (.leaf 0x2cf79c90f7126808e7))) (.fork (.fork (.fork (.leaf 0x3b7cbad)
      (.leaf 0x2a089c9137147e91f64278f633a04dfa36f8dbc36e0d2e34888c2)) (.leaf 0xb952cecae110d3))
      (.fork (.leaf 0x1a9d4e552ff) (.leaf 0x27426a85a65)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x374cdd1) (.leaf 0x18fa2ff0bbb24648c3)) (.leaf 0x2cf7545d4e9)) (.fork (.fork
      (.leaf 0xadecc93) (.leaf 0xa29672f29249b8)) (.leaf 0x10dc4228ff23ddce80))) (.fork (.fork
      (.fork (.leaf 0x4714953) (.leaf 0xb3da72d489d214436d0c83d8c8e1)) (.leaf 0xa8369f9)) (.fork
      (.leaf 0x179b424d01b) (.leaf
      (words [0x61050c12f04440b7, 0x4b1a292492223241, 0x23cc54314cc502f0, 0x63d60e8136f0d233,
      0x7c25eb97a45e411f, 0x29fea7da9f469d1]))))) (.fork (.fork (.fork (.fork (.leaf 0xa81ea03)
      (.leaf 0x2cfcb3cace8486cb14)) (.leaf 0x647d91d)) (.fork (.leaf 0x483cf3f)
      (.leaf 0xb946cf79ca565c2eec8e7))) (.fork (.fork (.fork (.leaf 0x6a0cb0d) (.leaf 0x425cc57))
      (.leaf 0x26c89a826788e723308c2)) (.fork (.leaf 0xb945229)
      (.leaf 0x1214423c8e104440a30264085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x544d511)
      (.leaf 0x29dc085)) (.leaf 0x2cfb59ed653)) (.fork (.fork (.leaf 0x179736fcd4d)
      (.leaf 0x11f34368084)) (.leaf 0x2e67b976e509d5108f3d8c145))) (.fork (.fork (.fork
      (.leaf 0xb3c49ab) (.leaf
      (words [0x522f64bc9299c085, 0xf5c3240c8e3150c, 0xd2133e4cd12ee47c, 0xa4dc13664d613524,
      0x39a4e5138e4e1137, 0x167a5449]))) (.leaf 0x58c94ca4d891fa)) (.fork (.leaf 0xb92d0cb)
      (.leaf 0x59113743d58f443d08dba2e9c9ac2384143)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18c5037c0af) (.leaf 0x101d3ff0e802e9ca4823808c2)) (.leaf 0x9cbe729)) (.fork
      (.leaf 0x2ced3d9cf4b) (.leaf 0x165659394dc4df922448710173d60b1026d89a02384087))) (.fork
      (.fork (.fork (.leaf 0x14592fa4bd1) (.leaf 0x48992153fcc919)) (.leaf 0x4ba0a61)) (.fork
      (.leaf 0x4e25377) (.leaf 0x4324f633454bad))))))

/-- A part of `db7_16`. -/
def db7_16_163 : Bank ℕ :=
  .fork db7_16_161 db7_16_162

/-- A part of `db7_16`. -/
def db7_16_164 : Bank ℕ :=
  .fork db7_16_160 db7_16_163

/-- A part of `db7_16`. -/
def db7_16_165 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x120a4284125))
      (.leaf 0x2e654ead389)) (.fork (.fork (.leaf 0x164131a4bdd) (.leaf 0x12153fc8f42))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8bae0ea2fa2d272a))) (.fork (.fork (.fork
      (.leaf 0x1bc904440c1) (.leaf 0x6ac8f7205800a2)) (.leaf 0x9d0672f)) (.fork
      (.leaf 0x11f7422cff9) (.leaf 0x9d2d0c84318df636f0b0c2c20a35)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59d5671) (.leaf 0x9ccc110)) (.leaf 0x69fd7ad)) (.fork (.fork (.leaf 0x645cd55)
      (.leaf 0x2cfcae028b1a2628929cfa72a47d8e803718dbc2e9cb14))
      (.leaf 0xb976a1aa8628bb9d3938f4db920a423cf6a3d4c9b6))) (.fork (.fork (.fork (.leaf 0x358ca3b)
      (.leaf 0xa7fcc5426908cd)) (.leaf 0x2fe8bf02f98a2b)) (.fork (.leaf 0x53c5227)
      (.leaf 0x9cb921447ece812c50b0c292414304bc110))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d5cf53) (.leaf 0x593d5be514cd503538d37)) (.leaf 0x191559355c9)) (.fork (.fork
      (.leaf 0x3c6cd15) (.leaf 0x2e64a8391f63fc8f563830dd03290c682c34a48))
      (.leaf 0x4dc93704db936c))) (.fork (.fork (.fork (.leaf 0x14c9) (.leaf 0x14c347d909d422ca49))
      (.leaf 0x2cf5a88ea05)) (.fork (.leaf 0x649d029)
      (.leaf 0x7aa9d4258f136c4d6120b3fccba7293c8c30494111)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb3d6cef) (.leaf 0x69540b6)) (.leaf 0x273f6a5da65)) (.fork (.leaf 0x15cf)
      (.leaf 0x2cf7a2ee88ea23272c9caa7242c289b62688113))) (.fork (.fork (.fork (.leaf 0xa294b1d)
      (.leaf 0x2e62b3eab9543710da3828ca2)) (.leaf 0x5f097b85eb901b3528be2)) (.fork
      (.leaf 0x595d387) (.leaf
      (words [0xf43dc8f623d78a72, 0x936c4d892e847d91, 0x44950653093a84e6, 0x8599966458a95bd5,
      0x274e5f8167]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x317cc5b)
      (.leaf 0x8c7c161)) (.leaf 0x289353754d1)) (.fork (.fork (.leaf 0x7a74c57)
      (.leaf 0x47dcdbb3510d3a34bc085)) (.leaf 0x2e67b976e51b3fea189d2cb132c409ab))) (.fork (.fork
      (.fork (.leaf 0x28ac8c3) (.leaf 0x2b95a8b29fb)) (.leaf 0x2b85a2ee895)) (.fork
      (.leaf 0x15bd4075013) (.leaf
      (words [0x4304bc1110334099, 0x4bac292492205341, 0xdd936c4d611f63a0, 0x858f13a84e5138a4,
      0x4728c297a45e4167, 0x82b90a85e9fea7da, 0xb9]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x21be86f21ba86e21b6) (.leaf 0x16612c74084)) (.leaf 0x69458e3)) (.fork
      (.leaf 0xa80cdcf) (.leaf 0x2cfdb3baceca2ea752423cf633d309ac))) (.fork (.fork (.fork
      (.leaf 0x16472c1ca71) (.leaf 0x11f74280e81343cc57)) (.leaf 0x120a48011f6)) (.fork
      (.leaf 0x28a148a51fd) (.leaf 0x2009))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4da5365)
      (.leaf 0xb942ceea88aa18a2da89248951f74254f7337189ad)) (.leaf 0x2a0d597563f)) (.fork (.fork
      (.leaf 0x14c136e4d37) (.leaf 0xb38d0c93438c8f2f648cc)) (.leaf 0xb972cf4ae310d1))) (.fork
      (.fork (.fork (.leaf 0x1bf126a4931) (.leaf 0xb3dc085)) (.leaf 0xb3b6ce7)) (.fork
      (.leaf 0x4275093) (.leaf 0x29f49cb920547dd08d36e8c6a315012f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13a10564087) (.leaf 0x36f4d0e)) (.leaf 0x29ff6fcdbdd)) (.fork (.leaf 0xa274f4d)
      (.leaf 0x2cf7405ca77))) (.fork (.fork (.fork (.leaf 0x2fccbc1)
      (.leaf 0x8619a8368f4b092b10ac0)) (.leaf 0x9d727529d211f1)) (.fork (.leaf 0x273f4e4535d)
      (.leaf 0x1a6448191f7049c0a5))))))

/-- A part of `db7_16`. -/
def db7_16_166 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b18ac42b08ac0) (.leaf 0x24b0918))
      (.leaf 0x192953dd463)) (.fork (.fork (.leaf 0x2fdcbed) (.leaf 0xa81aa04a80aa00))
      (.leaf 0x2a04a2727343d38f4c2c509ac))) (.fork (.fork (.fork (.leaf 0x272f04ec111)
      (.leaf 0x17b726a0919)) (.leaf 0x2e619d6673b)) (.fork (.leaf 0x4e24ffd) (.leaf
      (words [0x1103d40cd028c085, 0x8c9053414304bc1, 0xdb12fe47d8e80292, 0xe58f162856e93a84,
      0x7e05e91678599164, 0xc1a9c69f9a746981, 0x2cf6a852a0a6a]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x64bd92b) (.leaf 0x29f504b8125)) (.leaf 0x29fd5eb57a5)) (.fork (.leaf 0x2185)
      (.leaf 0x28c4a2e8f63))) (.fork (.fork (.fork (.leaf 0x13752c1ca63)
      (.leaf 0x48a121948512123d60f4428d49a2)) (.leaf 0x6aa19405f60f68)) (.fork (.leaf 0x6a45223)
      (.leaf 0x2c50b122c34a49))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4)
      (.leaf 0x486cf442eb49ad)) (.leaf 0x2729593562f)) (.fork (.fork (.leaf 0x12f1353cd31)
      (.leaf 0x2e5eb92ab84adf966f487120e43190164050ff337d8d422e9c9a2230c084)) (.leaf 0x52d4107)))
      (.fork (.fork (.fork (.leaf 0x17b52684919) (.leaf 0x121c4008ff331449b72308142))
      (.leaf 0xb92eb83)) (.fork (.leaf 0x75d50cf)
      (.leaf 0x11f7292012e049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x35e40cd) (.leaf 0x428c124)) (.leaf 0x2b7f6a7da81)) (.fork (.leaf 0x6a44f57)
      (.leaf 0xa81a89e9cd8f4c))) (.fork (.fork (.fork (.leaf 0x3554bed) (.leaf 0x9cbd22947d8f63))
      (.leaf 0xb93ace6adf90c537d8c8e)) (.fork (.leaf 0x192f4e452f9)
      (.leaf 0x4dcd20b427d08e40d102a40588e7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36ecdb9) (.leaf 0xd612fa0be228d48c9)) (.leaf 0x2b93544d4e1)) (.fork (.fork
      (.leaf 0xa81cc6b) (.leaf 0x47dcff2050c085))
      (.leaf 0x28a85961228484921047f11f742550103fe4c653168bad232412f))) (.fork (.fork (.fork
      (.leaf 0x102124548e7) (.leaf
      (words [0x973248b06267812f, 0x10c63d8cf443d08c, 0xe1ab7eade9214432, 0xeb3aace6b392b89a,
      0xb94ae4]))) (.leaf 0xa2d68b1)) (.fork (.leaf 0x409501b)
      (.leaf 0xb92ab7a9d6dab06a1992863e97e047c90ca3dc8f703248ba729248c304bc0a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa2f68b7) (.leaf 0x6a8c918)) (.leaf 0x2a0d64a590d)) (.fork
      (.leaf 0x3be4e81) (.leaf 0x14f753bd4e5515d01d3538be6))) (.fork (.fork (.fork
      (.leaf 0x64bcb21) (.leaf 0x3d10e80315cbdd2f1c8e0)) (.leaf 0xa88a8ba9d48f67)) (.fork
      (.leaf 0xb3a521d) (.leaf 0x10a042788e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x538d4df) (.leaf 0x47d908f3d049b7)) (.leaf 0x2ce359ad651)) (.fork (.fork
      (.leaf 0x166b37dcd47) (.leaf 0x2a025f857c048a11f340c10283d58db82c40b0a28d4084))
      (.leaf 0x2a06a27a7363d3013b))) (.fork (.fork (.fork (.leaf 0xadec9a5)
      (.leaf 0xb952e4ab3e922648912144370ff33d10b0c04bc085)) (.leaf 0x571145c4bd091f)) (.fork
      (.leaf 0xb38d0cb) (.leaf
      (words [0xac299814303d4099, 0x11f73a18dd231a8b, 0xdf93744d612fe485, 0x8643964457a95e04,
      0xd2e6a19a7c6889a1, 0x2a089cba7247a59]))))) (.fork (.fork (.fork (.fork (.leaf 0x179d04740a5)
      (.leaf 0x2cfcb3cace84870b14)) (.leaf 0xa82673b)) (.fork (.leaf 0x2b8f3dc4f45) (.leaf
      (words [0x8e2f70bda02bc0a5, 0x8f6637e0d443508c, 0x3390063fe0f763dc, 0xb59bd5d553f50de4,
      0x6a9daa26a7167])))) (.fork (.fork (.fork (.leaf 0x13993244bc9)
      (.leaf 0x40d4fff36e8bbb29789182330084)) (.leaf 0x10343590bfc24b00b7)) (.fork
      (.leaf 0x2a234e95371) (.leaf 0xf66380cc96))))))

/-- A part of `db7_16`. -/
def db7_16_167 : Bank ℕ :=
  .fork db7_16_165 db7_16_166

/-- A part of `db7_16`. -/
def db7_16_168 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c9a1)
      (.leaf 0x9d2d7ce5e489190534111)) (.leaf 0x17b35375459)) (.fork (.fork (.leaf 0x2ff4be9)
      (.leaf 0x10cb4008ff226dc9a2))
      (.leaf 0xb976e51b3a6b82a8bea25a2ea896a23275447d90de43710d4428109e))) (.fork (.fork (.fork
      (.leaf 0x3fc0eb) (.leaf 0x2b80a8b2a18a7ed21448491f72c289a2)) (.leaf 0x2cff9d7e733)) (.fork
      (.leaf 0x4d34fff) (.leaf 0x40c4f623584d573248922239c14d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f457cd) (.leaf 0x2c68b102c18a4828d0a2a)) (.leaf 0x274b5f45795)) (.fork (.fork
      (.leaf 0x6a54d61) (.leaf 0x289148611f63d58b06)) (.leaf 0xb17))) (.fork (.fork (.fork
      (.leaf 0x2b7ca49) (.leaf 0x6a11a7e69f166059595d5432908e40510123a00d462f78bda2f60a48))
      (.leaf 0x69d190c5e91204)) (.fork (.leaf 0x5f05225) (.leaf
      (words [0xfc3fcca5d239c0a3, 0x908c40810023ffcf, 0xbf920447ed096423, 0xa56f54d6530935a4,
      0xa745e9164258f162, 0x69e9])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x405d013)
      (.leaf 0x9ce938a4df8f44299c9ad2684131)) (.leaf 0x1a8d595d5d3)) (.fork (.fork
      (.leaf 0x428cdd1) (.leaf 0x5f016485919228484903240a0ff23d20f412c789a82380084))
      (.leaf 0x6511942650193e))) (.fork (.fork (.fork (.leaf 0x59149a1)
      (.leaf 0x1a76643962a57015be481901129c88e1)) (.leaf 0x2e5fa8bea0d)) (.fork
      (.leaf 0x1a77427d031) (.leaf 0xa81d20a4288125)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24b40b9) (.leaf 0x69b51fa)) (.leaf 0x29fb6a0da79)) (.fork (.leaf 0x5f3cf5f)
      (.leaf 0x918c0ff))) (.fork (.fork (.fork (.leaf 0xae3cb0b) (.leaf
      (words [0xc297ca4926a0084, 0xd302fe0bc82c74b, 0xc0f563d20f41358, 0xc48490a042790324,
      0x37a4db530248a521, 0x4e7499c99a8e69f1, 0xa7da8a6a29289ca2, 0x2cf3])))
      (.leaf 0x80d202a8080d88)) (.fork (.leaf 0x17c14e3d2f1) (.leaf 0x58fd1f14284dcc3510113))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x34c4d2d) (.leaf 0x58d11fc2f1cbbb))
      (.leaf 0x2a1753fd4d7)) (.fork (.fork (.leaf 0x274b3244c55)
      (.leaf 0xa2851f74040ff23d10a48268c12f)) (.leaf 0xb99ee5db9467409cfa73848949b2))) (.fork
      (.fork (.fork (.leaf 0xd5524748cd) (.leaf 0x2a2c329cc67)) (.leaf 0x2cffa306897)) (.fork
      (.leaf 0x1643427d017) (.leaf
      (words [0x2504440cd028c085, 0x8c9053414304bc1, 0xa00e0e29209ac247, 0x64bf91f74378f633,
      0x66458f162856e94d, 0x39a9c6a49a7e63e9, 0x2e5eae]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x27549d4a7509d3a74c)
      (.leaf 0x2cf759795c056f94ef539546a4c10d583538bf02f98a67297ca4826d4915))
      (.leaf 0x2753650d8fd)) (.fork (.leaf 0xb3acdfb)
      (.leaf 0x108e40d101d4058f623d80e873238bf92e9ca4f))) (.fork (.fork (.fork (.leaf 0x5eb4b09)
      (.leaf 0x28a03d2cd0f315c085)) (.leaf 0xa7e28909ca0f3f2c209a0)) (.fork (.leaf 0x2a09489d20b)
      (.leaf 0x593964456f52144054f4c3a04b0c2c28a7702e40af))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e953a1) (.leaf 0x58fd4d647d908f36e8a3b28a89b6)) (.leaf 0x2b8359ad649)) (.fork
      (.fork (.leaf 0x588cd47) (.leaf
      (words [0xc2c1891d2330084, 0x8ca22fc0be62c50b, 0xfccf443a00d58353, 0xc431103440a10203,
      0x92c48a122647cd0d, 0x52cfeb3b2a066a39, 0xb9]))) (.leaf 0x120b43710a0423108a3fc8f77))) (.fork
      (.fork (.fork (.leaf 0xa2549a5) (.leaf 0xae0672b)) (.leaf 0xb986e57)) (.fork
      (.leaf 0xa83d0a1) (.leaf 0x48512103d10f423d0012f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x161d041c09b) (.leaf 0x2b933d88f45)) (.leaf 0xa25e733)) (.fork (.leaf 0xa894f6b)
      (.leaf
      (words [0x5426d89ac26909a2, 0xcf443828dbc3288c, 0x3650954238ff33d9, 0xc48511f647d10dc4,
      0x652593963558a521, 0x12a1fa2ee7495951, 0xb3facf4b3b2b8eae])))) (.fork (.fork (.fork
      (.leaf 0x13593144bc5) (.leaf 0x2a02a7d121547d8ff23d58c662c7c084))
      (.leaf 0xb3e2ceeb39121b2c409a8)) (.fork (.leaf 0x28b34e5d369)
      (.leaf 0xade9aa76a7da8648710333fccbf8))))))

/-- A part of `db7_16`. -/
def db7_16_169 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f4cbcf) (.leaf 0x63d18f263c18ee))
      (.leaf 0x272b538d4c7)) (.fork (.fork (.leaf 0x1a7931acbfb) (.leaf
      (words [0xc636f0b2026909a1, 0x8f4c3a04dd23740d, 0x23108a40590023fc, 0xc48911fa47d90de4,
      0xa029cda7245ee97a, 0x2]))) (.leaf 0x2e67b946ce6ae510df3830ca6323812f))) (.fork (.fork (.fork
      (.leaf 0x2a27058c125) (.leaf 0x2b819d2272b)) (.leaf 0xa8968b5)) (.fork (.leaf 0x14c14225007)
      (.leaf 0x108c3a04dd336f0d0f)))) (.fork (.fork (.fork (.fork (.leaf 0x6a35a8b)
      (.leaf 0x13890508085)) (.leaf 0x5f257b5)) (.fork (.leaf 0x274b37ecdbb)
      (.leaf 0x2e5dae5a75c9cb508f26a49a2))) (.fork (.fork (.fork (.leaf 0x5304a67)
      (.leaf 0x4870ff33d8ce803438c572c6c8e1)) (.leaf 0x17845de97705d98d4f)) (.fork
      (.leaf 0x2737486d1f7) (.leaf 0x2171))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4851212484120e) (.leaf 0x1a6269817a65e4162e58a962857554c64ba11f6))
      (.leaf 0x289d593d639)) (.fork (.fork (.leaf 0x4dd4d33) (.leaf 0x3d8cdf7)) (.leaf 0xae24131)))
      (.fork (.fork (.fork (.leaf 0x652491d)
      (.leaf 0x1a906a39a8664797c059295bd487103040590143d30d442f70b1f2924084)) (.leaf 0xae5eb7b))
      (.fork (.leaf 0x9cad08d) (.leaf
      (words [0x22247014304440c1, 0x8dbc31a0c542e9c9, 0x7d90964238f773d5, 0x64ea136c4bf91fa4,
      0xab0643967856e94d, 0xa83aa0aa241]))))) (.fork (.fork (.fork (.fork (.leaf 0x482c127)
      (.leaf 0x4c0c085)) (.leaf 0x2cf56aa5a8f)) (.fork (.leaf 0x9c94f3f)
      (.leaf 0x2cf79d5562a29dca67))) (.fork (.fork (.fork (.leaf 0xf77328cbad)
      (.leaf 0xb3d11f63d8cdfb)) (.leaf 0x3288c983238bc1)) (.fork (.leaf 0x4c95321)
      (.leaf 0x2a2f64397a659f566758f54fd4ead20a4288f713d8ca7726b01110294085)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3834e0b) (.leaf 0x9ccd08f2c44a4f))
      (.leaf 0x2e5b54354f7)) (.fork (.fork (.leaf 0xb3dcca1) (.leaf 0x64b992464690283560bf0))
      (.leaf 0x29f8a2427286a1991c64517ac428109e40d102e3d04b1d2c50b0a2c1812f))) (.fork (.fork (.fork
      (.leaf 0x4cac955) (.leaf 0x13904e3938c4e212143fccbc82f18b132c30a48)) (.leaf 0x2b85a88e9fd))
      (.fork (.leaf 0x5f0501d) (.leaf 0x2a08a81a73848a121447dcf4c3a0412f)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa8bea2d) (.leaf 0x9726192)) (.leaf 0x64a591f)) (.fork (.leaf 0x4dfcf4d)
      (.leaf 0xb3dea174dbd35847c50954220a63))) (.fork (.fork (.fork (.leaf 0x1bf32c4ca9b)
      (.leaf 0x47d8e802920085)) (.leaf 0x489121a4840ff9)) (.fork (.leaf 0x532d363)
      (.leaf 0x643cbfc2fc8bbb28c4919))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x163858d963458c9630) (.leaf 0x268c8e0)) (.leaf 0x2e5559bd65d)) (.fork (.fork
      (.leaf 0x5edcd4b) (.leaf 0x1369)) (.leaf
      (words [0x5a26a09a4268899e, 0x908f3d88f543a04c, 0xcc672648a5214424, 0xaa7da75e9d5273d9,
      0x2b96ae329f])))) (.fork (.fork (.fork (.leaf 0xb9849b3) (.leaf 0x1d512c309a4267893d))
      (.leaf 0x59414e84e012183d209a9)) (.fork (.leaf 0x437d0cb)
      (.leaf 0x69dd63f58a0e81374cbdc29d8a4f24b0922230811002dc099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a0f03040b9) (.leaf 0x10172e9c084)) (.leaf 0x2b7b9d2e729)) (.fork
      (.leaf 0x2e513d8cf57) (.leaf 0x16653d78099))) (.fork (.fork (.fork (.leaf 0x53ccbcf)
      (.leaf 0x58ad1f73140ba629c4085)) (.leaf 0x10de43510ca42890a04279098425908c40d102a405900c))
      (.fork (.leaf 0x2b954eb537d) (.leaf 0x6acce08343ca3b))))))

/-- A part of `db7_16`. -/
def db7_16_170 : Bank ℕ :=
  .fork db7_16_168 db7_16_169

/-- A part of `db7_16`. -/
def db7_16_171 : Bank ℕ :=
  .fork db7_16_167 db7_16_170

/-- A part of `db7_16`. -/
def db7_16_172 : Bank ℕ :=
  .fork db7_16_164 db7_16_171

/-- A part of `db7_16`. -/
def db7_16_173 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106)
      (.leaf 0x19045e7136e4d653014810a5e)) (.leaf 0x2e4d4e5538b)) (.fork (.fork
      (.leaf 0x162d315cbdd) (.leaf 0x2e5269b5658485508f3fc8f3f3a008c2)) (.leaf 0xc61))) (.fork
      (.fork (.fork (.leaf 0x1a9f053c0b9) (.leaf 0xdd23730dbe36e0d0e)) (.leaf 0x2b8f9d7e729))
      (.fork (.leaf 0x4034ff9) (.leaf 0xb956cec59bd65459296443fccbdc2f68099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x166a59a16665991662) (.leaf 0x26e4142)) (.leaf 0x64957b7)) (.fork
      (.fork (.leaf 0x63ccd59) (.leaf 0x6a4122848712183d60f563d30f4229249b826a012e))
      (.leaf 0x37e8dce348c8cd))) (.fork (.fork (.fork (.leaf 0xd2f298ca3b)
      (.leaf 0xa7fcd0e31509a4233412f)) (.leaf 0x59e95124ea8f72)) (.fork (.leaf 0x537520f)
      (.leaf 0xa7f91fd3a04b142c34a49))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d14f43)
      (.leaf 0x137e42849ad)) (.leaf 0x17c559755bd)) (.fork (.fork (.leaf 0x356cd15)
      (.leaf 0xa30689147ed1f63d88ba7)) (.leaf 0x10d243410ce))) (.fork (.fork (.fork
      (.leaf 0x516c91d) (.leaf 0x2a10a8210a33748dd031a8c66)) (.leaf 0x2ceba866a05)) (.fork
      (.leaf 0x190f427d027) (.leaf 0x2a269d7a75c58f162b3ddcbc82eb48c30444099)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb39ece5) (.leaf 0x200536f4d6e)) (.leaf 0x272769fda61)) (.fork
      (.leaf 0x53d4f55) (.leaf 0x2cf747d8111))) (.fork (.fork (.fork (.leaf 0xa244b09)
      (.leaf 0x69f17b75eb1226489121448490303d10b082c18a4926a09a2)) (.leaf 0x597965459290113510bdc))
      (.fork (.leaf 0x591d375) (.leaf 0x69b1a6264118fa56f54c248111fe2ff0bf22eec919)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x314cc51) (.leaf 0x921c161))
      (.leaf 0x275554354c3)) (.fork (.fork (.leaf 0x6f34c57)
      (.leaf 0x2a08a2827384e312283fc8f633d60f5634389a2))
      (.leaf 0xb99ee5db946cffa2c68979d2cb132c409ab))) (.fork (.fork (.fork (.leaf 0x2e590564145)
      (.leaf 0xa8b2a1b)) (.leaf 0x2b8ba2de88d)) (.fork (.leaf 0x150b434d00b)
      (.leaf 0x47dca48058414d050c12f049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d5e7571d5a7561d56) (.leaf 0x4084e80)) (.leaf 0x2e5b5f657c1)) (.fork
      (.leaf 0x28c7383cdc5) (.leaf 0x2e5d431908f3fccf49))) (.fork (.fork (.fork (.leaf 0x5734a77)
      (.leaf 0x11f73a04d0f315cb1b)) (.leaf 0x3738dc436e8d15)) (.fork (.leaf 0x2897486d1fb)
      (.leaf 0xd79))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x130e4c3130a4c21306)
      (.leaf 0x2cfab3daa2da815ab26a25a79)) (.leaf 0x2a01593d643)) (.fork (.fork
      (.leaf 0x13ad3834d33) (.leaf 0x10c93830d0e323cba62330084)) (.leaf 0x14da53414c6))) (.fork
      (.fork (.fork (.leaf 0x6ac4927) (.leaf 0x9b426a49a3)) (.leaf 0xb97ecf7)) (.fork
      (.leaf 0x274f433d089)
      (.leaf 0xa2927389cba726648965848a11fa47dce8636e8bfa2eb0b20293c9ac04bc099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x137f04ec085) (.leaf 0x15cd02dc085)) (.leaf 0x7565bf1)) (.fork
      (.leaf 0xa234f41) (.leaf 0xbdc2f68ba7))) (.fork (.fork (.fork (.leaf 0x432cc91)
      (.leaf 0x139747d8e800440084)) (.leaf 0x5f897d85f38914)) (.fork (.leaf 0x27354dfd35b) (.leaf
      (words [0xac058412504440a5, 0x91fd3d98f6329d89, 0x3f536c4d6121c482, 0xd5ea966758f963c5,
      0x8c5a2d9a765f757c, 0x2])))))))

/-- A part of `db7_16`. -/
def db7_16_174 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x298ca5f) (.leaf 0x2cf3a2da89d))
      (.leaf 0x192553bd461)) (.fork (.fork (.leaf 0x5f04be5) (.leaf 0x275a9d511f7))
      (.leaf 0xb99ee5db9468ba48150de3a1c8e6))) (.fork (.fork (.fork (.leaf 0x25e50564107)
      (.leaf 0x4dfc9a8)) (.leaf 0x2e5b9d5673f)) (.fork (.leaf 0x4dd5003)
      (.leaf 0xb3dace259e166459493a84e5121d)))) (.fork (.fork (.fork (.fork (.leaf 0x646d919)
      (.leaf 0x29fb484d1f6)) (.leaf 0x28a75f1d79f)) (.fork (.fork (.leaf 0x1fff36e4d8d)
      (.leaf 0x12e)) (.leaf 0x2e5d9cb521c4851212423c9a8))) (.fork (.fork (.fork (.leaf 0x4d64a5d)
      (.leaf 0x11f73d04e803438c57)) (.leaf 0x6a4992a5f092223d48b1d)) (.fork (.leaf 0x69ed20b)
      (.leaf 0x9ce6724596135948511f33a04c562f20a63293c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x425d093) (.leaf 0x2ceea8ba9f8a29a8a0a24d37d4d71223486cf413808b0829c09ad))
      (.leaf 0x58fd62b)) (.fork (.fork (.leaf 0x487cd29) (.leaf
      (words [0x1c2c68b1429cc085, 0xd4434c0d222f90b, 0xd30f493d14e80353, 0xe4070ff23d9cf553,
      0x228489921047d901, 0x6990858f55be4e39, 0x9ce9aad649192164, 0xb0a2928a0a25675b,
      0x2a1fa7e28c1a2ee8, 0xb962e54a8b]))) (.leaf 0x2a2ea8b2a26))) (.fork (.fork (.fork
      (.leaf 0x5e5c919) (.leaf 0x273d59651f7314c142)) (.leaf 0xb3deb95)) (.fork
      (.leaf 0x1ab54375035) (.leaf 0x11f73fc8bad292012e049411102dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3274159) (.leaf 0x2b7f053012e)) (.leaf 0x6a25a7f)) (.fork
      (.leaf 0x653cf77) (.leaf 0x2cfab3992192c489aa))) (.fork (.fork (.fork (.leaf 0xb97cb21)
      (.leaf 0x28a958d122937e8dce)) (.leaf 0xa82aa00a7d909f3730c64)) (.fork (.leaf 0x191d4ded2f9)
      (.leaf 0x2a2fa861ab069dd301298c92804940b9028c085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3594d5f) (.leaf 0x9482518944)) (.leaf 0x2b7b540d4e1)) (.fork (.fork
      (.leaf 0xa7d4c65) (.leaf 0x58b52283fc8e8136e8a48050c084))
      (.leaf 0xb3cece99d2e7329cc272e47d8f77))) (.fork (.fork (.fork (.leaf 0x3d5c9b7)
      (.leaf 0xa8b275b4ea136c4d6c085)) (.leaf 0x2e5ba2ee8a9)) (.fork (.leaf 0x166f433d011) (.leaf
      (words [0x4304bc12502bc099, 0x8a6629209ac230c1, 0xd611f74328f77324, 0xa5f8177a5dc136c4,
      0x73a9cb9ab06a498f, 0x2e4a9d6e]))))) (.fork (.fork (.fork (.fork (.leaf 0xa29e8a5)
      (.leaf 0x249c918)) (.leaf 0x2a03647d90d)) (.fork (.leaf 0x3fcce81) (.leaf 0x2e5e4374ca1)))
      (.fork (.fork (.fork (.leaf 0x646cb0d) (.leaf 0x3d88f3f3a00c572f188e0))
      (.leaf 0xa8428a89d00f552c809b8)) (.fork (.leaf 0xae3d211)
      (.leaf 0x9ce27369c9121447d8f4c3a049b6230c111))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53354cb) (.leaf 0x11f6423cf6328a8142)) (.leaf 0x598564f)) (.fork (.fork
      (.leaf 0x5964d41) (.leaf 0x11f340a0dbb3560bf02474084))
      (.leaf 0xb976b96ae2272d4338f633d10c962c3012f))) (.fork (.fork (.fork (.leaf 0x2a1d)
      (.leaf 0xb94ae50b93ab8c59254f44e312243dc0f443d08b202c78a3526d412f)) (.leaf 0x56f94564bb8913))
      (.fork (.leaf 0xae3d0d9) (.leaf
      (words [0x2f03340a30264085, 0x8c6a2eb4a4824701, 0x7ed1f74288e87374, 0xe69818f958a13584,
      0x272e90da2c]))))) (.fork (.fork (.fork (.fork (.leaf 0x1753035c0a3)
      (.leaf 0xb3dd4fd2380084)) (.leaf 0xa7fe735)) (.fork (.leaf 0x2b8f3dccf3f)
      (.leaf 0xae210d33d9cf583d58f443d08e01))) (.fork (.fork (.fork (.leaf 0x4e1cbcb)
      (.leaf 0x5ed921547d90353d58b122c24918)) (.leaf 0x3fc8e8029208e0)) (.fork
      (.leaf 0x2a114e4536f) (.leaf 0xf773d74ca33248c90))))))

/-- A part of `db7_16`. -/
def db7_16_175 : Bank ℕ :=
  .fork db7_16_173 db7_16_174

/-- A part of `db7_16`. -/
def db7_16_176 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc935)
      (.leaf 0x166748290cb3240a71049409b)) (.leaf 0x17915305453)) (.fork (.fork
      (.leaf 0x16713264bdb) (.leaf 0xa818ff23d8cf443d08b0c26dc085)) (.leaf 0x2a02a7fa72f))) (.fork
      (.fork (.fork (.leaf 0x200104440df)
      (.leaf 0xa23a88c9d027275e692144070f563a04db82c30b0629249b8269011002dc0a3))
      (.leaf 0x2cf39d4e737)) (.fork (.leaf 0x4c1d001) (.leaf
      (words [0x49232412f03340a3, 0x8be82f88b202c68a, 0xfccf443cf8d61353, 0x26ac1a9c6a197c23,
      0xb3dace]))))) (.fork (.fork (.fork (.fork (.leaf 0x5efd7bd) (.leaf 0x2feca2a))
      (.leaf 0x27355efd795)) (.fork (.fork (.leaf 0x1a77374cd65)
      (.leaf 0x2a08a2a28a6a28d1f6428ce80)) (.leaf
      (words [0x2e34b09b32684085, 0x8f563d48f3e34c8d, 0x28909c40250003ff, 0x4e1938048a12264,
      0x660597964a53b939, 0x29fe9cb5])))) (.fork (.fork (.fork (.leaf 0x100b29aca4f)
      (.leaf 0x29ff35bcd0f)) (.leaf 0x57315c256e0a75)) (.fork (.leaf 0x5e95205) (.leaf
      (words [0x542f20a6202dc085, 0xdbc3538d443158c, 0xc90304055002374, 0xe59116294d6d0894,
      0xa7469a9904640964, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4004fff)
      (.leaf 0x11f73748dbb34b8d15)) (.leaf 0x1a77590d5d5)) (.fork (.fork (.leaf 0x40ccd65)
      (.leaf 0x48a0f703d58f493510b0d26e014c0440084)) (.leaf 0x5ea97a85e997a4))) (.fork (.fork
      (.fork (.leaf 0x574c92d) (.leaf 0x350cd302974084)) (.leaf 0x2e5ba88ea0f)) (.fork
      (.leaf 0x1a654235033)
      (.leaf 0x28a458f14d54d6921447e91f64281096422d01236f0d302e9ca4904440c1)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb98ee61) (.leaf 0x2e653d88f57)) (.leaf 0x28bb6aada71)) (.fork
      (.leaf 0x5edcf49) (.leaf 0x594c09b))) (.fork (.fork (.fork (.leaf 0xadecb0d)
      (.leaf 0xa83e8a89d00f582c809b8)) (.leaf 0x6a61a8e6a110313590bfc)) (.fork
      (.leaf 0x17bd4e1d2ef)
      (.leaf 0x643d3974d6d20b423903440a902040590023d8cc903198bca2988a5d2474085)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3294ca3) (.leaf 0x74bc111)) (.leaf 0x2a0553b54db))
      (.fork (.fork (.leaf 0x9cbcc55) (.leaf 0xb38a73648a12183d8cf583d58f543d30b20268c143))
      (.leaf 0x17d8434503140a90284078f68))) (.fork (.fork (.fork (.leaf 0x26cc8c3)
      (.leaf 0x2a2c383cdcf)) (.leaf 0x2ce9a2c689f)) (.fork (.leaf 0x163d4275011)
      (.leaf 0x3584be82f88a3524888c9)))) (.fork (.fork (.fork (.fork (.leaf 0x9d06739)
      (.leaf 0x2ff4bba)) (.leaf 0x2725646d8f9)) (.fork (.leaf 0xae3ce0b)
      (.leaf 0x2e5d485108f2c409b6))) (.fork (.fork (.fork (.leaf 0x59c4a73) (.leaf 0x11f7343cc57))
      (.leaf 0x804a0087ff8ef3)) (.fork (.leaf 0x2a094895205)
      (.leaf 0x29fe48510a13d30e812c84125))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x139a4e613964e51392) (.leaf 0x53c120b423cbd22f38b0c2998a3b26dc099))
      (.leaf 0x5985645)) (.fork (.fork (.leaf 0x15cb355cd47) (.leaf 0x8c3))
      (.leaf 0x272d485120e427cff9))) (.fork (.fork (.fork (.leaf 0x9d049b9) (.leaf 0x4ba4084))
      (.leaf 0xb99ee4b)) (.fork (.leaf 0xa7fd09d) (.leaf 0x9c952143d1012f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15cd02dc09b) (.leaf 0x17ad04b80a3)) (.leaf 0x2b9597de5c3)) (.fork
      (.leaf 0xa81cf4d) (.leaf 0x2b94ae2ab8048512122c289a2))) (.fork (.fork (.fork
      (.leaf 0x13032fecbcb) (.leaf 0x2a025ed921547d8ff22c78084)) (.leaf 0xae52b8aae012112c289a2))
      (.fork (.leaf 0x289f4e1d365) (.leaf 0xa3051fa4374f773a1ce093740dbc31a0c54))))))

/-- A part of `db7_16`. -/
def db7_16_177 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4)
      (.leaf 0x804200e803200a)) (.leaf 0x532d4c1)) (.fork (.fork (.leaf 0x1a653154bfb)
      (.leaf 0x4368f63268c8e1)) (.leaf 0x10ca432109e40d102a405900c3d8ce87))) (.fork (.fork (.fork
      (.leaf 0x2a0304ec127) (.leaf 0x9d7e748)) (.leaf 0xa81e897)) (.fork (.leaf 0x14594085009)
      (.leaf 0x2e60b932e4a9d6e72e59e166658f14c147dd0dc43690d2423501331449b6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x69eda77) (.leaf 0x329c160)) (.leaf 0x2a2f5f8d7ab)) (.fork
      (.leaf 0x9cbcdbd) (.leaf 0x2e5dae5ab949d7275b9cb5212423c9a2))) (.fork (.fork (.fork
      (.leaf 0x4e54a5d) (.leaf 0x10de43710ca4238ff23d88e80315cbba)) (.leaf 0x20447b71d747030c9b))
      (.fork (.leaf 0x272d48451f7) (.leaf
      (words [0xcd02dc0a30264085, 0x8bbb2c50a4f26880, 0x8391f64238e80315, 0xc53093764dd136c4,
      0x64c591964458f14d, 0xd190263e977a5dc1, 0x8b8a1667ff9bc669, 0x967a44a])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x48011fe47f11fa)
      (.leaf 0x2b7c9d2e72a9c9a72458ad4ff530d21426d09ad)) (.leaf 0x275559c562f)) (.fork (.fork
      (.leaf 0x1373374cd2f) (.leaf 0xb92acf248710dd4314f630580084)) (.leaf 0x96a4107))) (.fork
      (.fork (.fork (.leaf 0x1915267c91f) (.leaf 0x2e4aae2ab80adfab7a48950c93830e0837e0b0c2c28142))
      (.leaf 0xae36b7b)) (.fork (.leaf 0x96cd0a3)
      (.leaf 0xa82a9f4a28273a9c91a8669f190d5eb10a0427908c3d30e863150bac29240a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x423c113)
      (.leaf 0x28a85961228484921047ed1f742550103fc8c653168ba6230812f)) (.leaf 0x2ce56a75a89))
      (.fork (.leaf 0x803cef5) (.leaf 0x2cf79d6a72448449a2))) (.fork (.fork (.fork
      (.leaf 0x3d4cba7) (.leaf 0x2cf447d8f6337e8d22)) (.leaf 0xb97acf6ae390dd)) (.fork
      (.leaf 0x4c9530d) (.leaf 0x9d6da6369818fa58a15d5541946a4d613013d88a77249891502dc099))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3810e023800dfe)
      (.leaf 0x539d21c47f11f728ac9ad)) (.leaf 0x2e4b53f54f7)) (.fork (.fork (.leaf 0xae4cca3)
      (.leaf 0x9cb91f3425508d3fc8e812924085)) (.leaf 0xa6d))) (.fork (.fork (.fork
      (.leaf 0x4ba4919) (.leaf 0x2e54489921447d90db4320f6326d88e1)) (.leaf 0x2b83a85e9fd)) (.fork
      (.leaf 0x5eb5021) (.leaf 0xa28288c47f50a04230f563d08e81)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa846a0d) (.leaf 0x575146c4c10918)) (.leaf 0x2b8b64fd915)) (.fork (.leaf 0x4c94ef5)
      (.leaf 0x2cf73148a2b))) (.fork (.fork (.fork (.leaf 0x6a44b21) (.leaf 0xc502e988c3))
      (.leaf 0x3d58f4c3d08e81)) (.fork (.leaf 0xb97d225) (.leaf 0x9d6daa86a79a63))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x57555d3) (.leaf 0x2c7ca48)) (.leaf 0x2e5159a565f)) (.fork
      (.fork (.leaf 0x17ab374cd4d) (.leaf 0x424908a2380084)) (.leaf 0x2e67b976754423cf63))) (.fork
      (.fork (.fork (.leaf 0xb92c9b7) (.leaf 0x272c9c9a72480960075ed57965e41765))
      (.leaf 0x59294e24de92123d0899f)) (.fork (.leaf 0xb97d0d9) (.leaf
      (words [0xb7050c1110264085, 0xe873748b0c2c289, 0x28902a40790163d1, 0x448511fb47dd0de4,
      0xa821a92698137]))))) (.fork (.fork (.fork (.fork (.leaf 0x191904c40af)
      (.leaf 0xd612fa0be228d48c2)) (.leaf 0x9cf6729)) (.fork (.leaf 0x2e4b3d7cf53)
      (.leaf 0x2cf653f5228489100b3fccbad2c44b0c29a48e1))) (.fork (.fork (.fork
      (.leaf 0x14d1317cbd3) (.leaf 0x121524648c3)) (.leaf 0xa899209)) (.fork (.leaf 0x2b814e6537d)
      (.leaf 0x4324f663238ba7))))))

/-- A part of `db7_16`. -/
def db7_16_178 : Bank ℕ :=
  .fork db7_16_176 db7_16_177

/-- A part of `db7_16`. -/
def db7_16_179 : Bank ℕ :=
  .fork db7_16_175 db7_16_178

/-- A part of `db7_16`. -/
def db7_16_180 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x234c8cd) (.leaf 0xa86566958f963c))
      (.leaf 0x4ea539f)) (.fork (.fork (.leaf 0x593cbd9) (.leaf 0x48548e0))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2eb83))) (.fork (.fork (.fork (.leaf 0x1d2f04440cd)
      (.leaf 0x4d6cc502eec8c2)) (.leaf 0x2ce99d2e72f)) (.fork (.leaf 0x489cff9)
      (.leaf 0x165659394dc4df922448710173d60b202c309b62384087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e55791) (.leaf 0x2f248c2)) (.leaf 0x6a457c3)) (.fork (.fork (.leaf 0x19413804d57)
      (.leaf 0xa83a8b0a29a89ca252892a24288c9d0273e9ca91f64288e803740d0f)) (.leaf
      (words [0x4b37d8c5e26b09a8, 0xd0c8425908f3d30f, 0x2d289848a521947d, 0xdb3aab94ae228bba,
      0x2e5])))) (.fork (.fork (.fork (.leaf 0x37d4a35) (.leaf 0x29ff4e24142))
      (.leaf 0x40b90244068ff23a00a4f)) (.fork (.leaf 0x58d51fd) (.leaf 0xdbe36e0d4429dc8cd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d8cf5f) (.leaf 0xae2daa86a99a83))
      (.leaf 0x192959855c5)) (.fork (.fork (.leaf 0xf6337dcd15)
      (.leaf 0xa83a8939ce12284378ff23d60f542c349a8)) (.leaf 0x14d053394ca))) (.fork (.fork (.fork
      (.leaf 0x539c9a9) (.leaf 0xa85da7464d97ce58f15d553f930147d8f5e)) (.leaf 0x2cfda8bea05))
      (.fork (.leaf 0x19414345027)
      (.leaf 0x596164653914dc4e2137648390003ff8d463510bdf2f28bc4298c9b826888c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb3fecfb) (.leaf 0x4c94084)) (.leaf 0x27596ac5a61)) (.fork
      (.leaf 0x5944f49) (.leaf 0xa85d5125308a68))) (.fork (.fork (.fork (.leaf 0xa7fcb11)
      (.leaf 0x2a106ac17b75e71225484d0dc40c0f6229241250440084)) (.leaf 0x5f117ba5ec10213530be4))
      (.fork (.leaf 0x59ad39b) (.leaf 0x2a2fa3153734d74e083740dce3730d2c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31acc69) (.leaf 0x4c9c085)) (.leaf 0x28b154054d1)) (.fork
      (.fork (.leaf 0x8064c6b) (.leaf 0x9d0272447dd0a04224f563a04a35050c085))
      (.leaf 0x2e67b976e513d8cf562c549aa))) (.fork (.fork (.fork (.leaf 0x2f4c8c9)
      (.leaf 0x2e4f9d22741)) (.leaf 0x2b95a31e893)) (.fork (.leaf 0x15d540c5017) (.leaf
      (words [0xf503340b7028c099, 0xc161050c12f04440, 0xd611f62e9ca48230, 0x45e9163c4df936c4,
      0x9f67aa9d426a71a7, 0x2a17a7fa]))))) (.fork (.fork (.fork (.fork (.leaf 0x9cb6725)
      (.leaf 0x3154ba6)) (.leaf 0x6a4592d)) (.fork (.leaf 0xa844dd3)
      (.leaf 0x2cf3b3b27369cd272e487120a3d9cf633d30f493268c903238c572c509ac))) (.fork (.fork (.fork
      (.leaf 0x164f2c4ca71) (.leaf 0x11f73fccd0f315c143)) (.leaf 0x58f963458a8a72)) (.fork
      (.leaf 0x29f54855205)
      (.leaf 0x2a069ce979b485120547dd03440a8f4c3a04a4f26b0919050c12f0494085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4df5377) (.leaf 0xb92ace24324c8e)) (.leaf 0x2a1759ad643))
      (.fork (.fork (.leaf 0x5374d39) (.leaf 0x4324c8f)) (.leaf 0x2cfeb3d2cea486cb16))) (.fork
      (.fork (.fork (.leaf 0x8034951) (.leaf 0x48a4f633d108e0230c12f)) (.leaf 0xb3feceb)) (.fork
      (.leaf 0xa285093) (.leaf 0x2a08a2827389cb9214481d1fe47dd09f3a04dd231a89ac238412f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x149703a4091) (.leaf 0x16790584084)) (.leaf 0x2893808e00f))
      (.fork (.leaf 0xa2c4f63) (.leaf 0x1506434d00b))) (.fork (.fork (.fork (.leaf 0x120b319cbc1)
      (.leaf
      (words [0x2029249b82690125, 0xcf583d10dd23198b, 0x89921c4851212428, 0xa7f1a8664792284,
      0x2a1]))) (.leaf 0xa31a8bca2c91fb)) (.fork (.leaf 0x274b4e5d35f)
      (.leaf 0x1a765ea92054280a48239c0a5))))))

/-- A part of `db7_16`. -/
def db7_16_181 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c34b0b) (.leaf 0x194a64d891e))
      (.leaf 0x1a855375467)) (.fork (.fork (.leaf 0x6464bef) (.leaf 0x272e47e8f4d))
      (.leaf 0x2e67b976e51b3fecf5b3a6b959d2e72e488cf4c))) (.fork (.fork (.fork
      (.leaf 0x27430534113) (.leaf 0xb97ee4e)) (.leaf 0x9d6674f)) (.fork (.leaf 0x1399432d001)
      (.leaf 0xa82a9f69cea72647dce8036f0ba72920a2b26b0125)))) (.fork (.fork (.fork (.fork
      (.leaf 0x650593f) (.leaf 0x353ca34)) (.leaf 0x2a0b5f0d7a5)) (.fork (.leaf 0x245f)
      (.leaf 0xb97672d485108f3ddce86))) (.fork (.fork (.fork (.leaf 0x13832c4ca5f)
      (.leaf 0x2cfca80a75c3d88f4b26a4111)) (.leaf 0x3bd0eea3b80ed63a18ba7)) (.fork
      (.leaf 0x1be948451a3) (.leaf 0x29f69ce6724485121247ed1f32c2c12f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x434d0d1) (.leaf 0xff93d149ad)) (.leaf 0x27415965629)) (.fork (.fork
      (.leaf 0x13253634d2d) (.leaf 0xb954f633298ca2)) (.leaf 0x53fc14f))) (.fork (.fork (.fork
      (.leaf 0x17c526d4915) (.leaf 0xa81d6584870e803144b2026dc8c2)) (.leaf 0xb956b8b)) (.fork
      (.leaf 0x804d09f) (.leaf 0x4dc920a428d0112998a49)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b840cd) (.leaf 0x3d64142)) (.leaf 0x2b8b6ab5a83)) (.fork (.leaf 0x6f1ced7)
      (.leaf 0x2cf747ed1f629dc9a2))) (.fork (.fork (.fork (.leaf 0x2eecba7)
      (.leaf 0x2ceb9c911fb47d8ff23d8cdbc3488bba050c110)) (.leaf 0xb94aceaae090cb37e8c92)) (.fork
      (.leaf 0x1a754db52ff) (.leaf
      (words [0x272380125044c099, 0xcc903198a6226b09, 0xdc936c4bc501c3d8, 0x664799045ed95bd4,
      0x1a9e69b193]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x371cdc3)
      (.leaf 0x1a7463e963c53091f647c508e3a1ca4f)) (.leaf 0x53c54ed)) (.fork (.fork
      (.leaf 0x2a1f325cc65) (.leaf 0xa3053954dc53593d9cdd134b8d2228d08cc))
      (.leaf 0x2e5db946a186aa1aa65f6579a48992223ddcf563d48b1d050c111))) (.fork (.fork (.fork
      (.leaf 0x268c8e7) (.leaf 0xb952ce29cb522648491f643710d3432109f3d60f563d109a2))
      (.leaf 0xa7fe9f9)) (.fork (.leaf 0x5e1501d) (.leaf
      (words [0xf503340b7028c099, 0x161050c12f04440, 0xddcc922e9ca4826b, 0xe4db135847d90ca3,
      0x9f664397a458f137, 0x2e4aadeaa0aa7fa]))))) (.fork (.fork (.fork (.fork (.leaf 0xa7ee9f9)
      (.leaf 0x1a9926d4918)) (.leaf 0x2a23650d911)) (.fork (.leaf 0x10c53d74e81)
      (.leaf 0x2cf79ca51f74220d152f04bad))) (.fork (.fork (.fork (.leaf 0x696cae5)
      (.leaf 0x3d14c57)) (.leaf 0xa8b28c49d70f73)) (.fork (.leaf 0xb3dd21b)
      (.leaf 0x2a179d2d7cc5e717925e40919))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x53dd4f5)
      (.leaf 0x2ce248991f6423cff3)) (.leaf 0x2cf359d564f)) (.fork (.fork (.leaf 0x167d3834d47)
      (.leaf 0x11f336ec084)) (.leaf 0x2e67b9768b69d0273d4851212427d08f3d8cdbf3148b1026dc145)))
      (.fork (.fork (.fork (.leaf 0xae3c9a1) (.leaf 0x2cfaa7e121b47d909d3738c662c54b08))
      (.leaf 0x57314644bf092b)) (.fork (.leaf 0xb3dd0d9)
      (.leaf 0x272e9c91a8669f18f95eb108a3150a4926b09a4050c0a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17c1050c0a5) (.leaf 0xb3dab8e3d88f553a008e1)) (.leaf 0xa86e74b)) (.fork
      (.leaf 0x2ce53d74f49) (.leaf 0xb3fab88ade966f5949397489521243710173d98f6329dc9b8239c085)))
      (.fork (.fork (.fork (.leaf 0x13ab328cbc7) (.leaf 0x48550c926908cd))
      (.leaf 0x12183d20b1026a013b)) (.fork (.leaf 0x4e05377) (.leaf 0x166737dcd290264085))))))

/-- A part of `db7_16`. -/
def db7_16_182 : Bank ℕ :=
  .fork db7_16_180 db7_16_181

/-- A part of `db7_16`. -/
def db7_16_183 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2) (.leaf 0x1905))
      (.leaf 0x17c953c5457)) (.fork (.fork (.leaf 0x17953154be7) (.leaf 0x48a12264865212))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2ea25a7fa7529d2e736))) (.fork (.fork (.fork
      (.leaf 0x4240f5) (.leaf 0x14523560d5134e8d33299c92a2464085)) (.leaf 0x2e519d2e739)) (.fork
      (.leaf 0x135d4235003) (.leaf
      (words [0x4f28ac8c904bc111, 0xe813500c542f28a, 0x8f162848a11f63d1, 0x6a28165a59396465,
      0x2a0aa7fa9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x5f8d7e1) (.leaf 0x48151f6))
      (.leaf 0x5e9579b)) (.fork (.fork (.leaf 0x1a9f37ecd65)
      (.leaf 0xa30689ca26688d9cdda8047d8b1026a00a3)) (.leaf 0x9cee736423cc56))) (.fork (.fork
      (.fork (.leaf 0x484cb0b) (.leaf 0x3d04d0e315ca4828d08e0)) (.leaf 0x6a019185ec12103d00b09))
      (.fork (.leaf 0x645520f) (.leaf 0x9cb979d48511fb3d58f423a04d4e050c110))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x40a5025) (.leaf 0x5158d4e3530d392f8cbcf))
      (.leaf 0x1a9159755d5)) (.fork (.fork (.leaf 0x34b4d23)
      (.leaf 0x29f86a41a7c69d50284078ff23488c662c78b0a2c20a49)) (.leaf 0x6fd9bf46fc9bf0))) (.fork
      (.fork (.fork (.leaf 0x595c9ad) (.leaf 0x591562b423c12f)) (.leaf 0xa87ea15)) (.fork
      (.leaf 0x6a1d031) (.leaf 0x4074ffc3a1cba7293c8e723240af)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29dc09b) (.leaf 0x3d1412e)) (.leaf 0x2a096a55a75)) (.fork (.leaf 0x6454f43)
      (.leaf 0xb3ec163))) (.fork (.fork (.fork (.leaf 0xb3b4b15) (.leaf 0x9d24f622334084))
      (.leaf 0x9cf27329ca108b36e8c52)) (.fork (.leaf 0x17d34e5d2f1)
      (.leaf 0x12ee40cd0032f98bcb2974a2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3518d443508d40) (.leaf 0x64c19266471027)) (.leaf 0x53b54dd)) (.fork (.fork
      (.leaf 0x275d3294c57) (.leaf 0x48a0ff23d8cf44)) (.leaf 0xa2349a0))) (.fork (.fork (.fork
      (.leaf 0x25ec8d3) (.leaf 0x9d20df636f0d4334c8084)) (.leaf 0x2cfda31689f)) (.fork
      (.leaf 0x593d013) (.leaf 0xf443238bc1232412f)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa24688f) (.leaf 0x5998a720580085)) (.leaf 0x2893646d909)) (.fork (.leaf 0xb92cdf9)
      (.leaf 0x59f167259a165e595164a590163658b15fa57c15e657715d257215be351c099))) (.fork (.fork
      (.fork (.leaf 0x5efcb15) (.leaf 0x47d8fff3fc8e80315c084)) (.leaf 0xa8028989cc0f492c409a8))
      (.fork (.leaf 0xa89d20b) (.leaf
      (words [0x76293ca2b04bc099, 0xce812ff0bf22c74a, 0x6f522848511fa47d, 0x89cb9a9464b16585,
      0x273])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5165457)
      (.leaf 0x47d908f3738a3b28c49b7)) (.leaf 0x2b8559bd649)) (.fork (.fork (.leaf 0x16393714d47)
      (.leaf 0x192e64a11f340a0dbb3560bf02c84b112474084)) (.leaf 0xb99ee5da2c28a7))) (.fork (.fork
      (.fork (.leaf 0xa2a49b9) (.leaf 0x10132f74084)) (.leaf 0x2f60bce2f10bba2e988c3)) (.fork
      (.leaf 0x2a23434d0a3) (.leaf 0x11fb40a8e872e9c12f049c1110264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x164504bc09b) (.leaf 0x1a8104b80b6)) (.leaf 0xa286741)) (.fork
      (.leaf 0x2b7b3d8cf3f) (.leaf 0x2e54405cf672f6ca77))) (.fork (.fork (.fork
      (.leaf 0x136d3194bc5) (.leaf 0x11f64288ff32eec085)) (.leaf 0xb99ae5cb9492232c809b8)) (.fork
      (.leaf 0x29f94dd536d) (.leaf 0x15d557253012ff4be62f70bc829c4a63))))))

/-- A part of `db7_16`. -/
def db7_16_184 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdd) (.leaf 0x148251e0bd3))
      (.leaf 0x273553b54c7)) (.fork (.fork (.leaf 0x6a3cbfd)
      (.leaf 0x2e529ce27369cb16454de922848911f743790ca4288ff23d10f423a009b5))
      (.leaf 0x12143d0c12f))) (.fork (.fork (.fork (.leaf 0x2b890564131) (.leaf 0x16585911015))
      (.leaf 0xa28e88d)) (.fork (.leaf 0x5375007)
      (.leaf 0x2a0aa7d965a591920547dd0a3405cff834c0d283150bc82eb4a71298c12f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6a8da9d) (.leaf 0x26a89a8)) (.leaf 0x5f1d7b7)) (.fork
      (.leaf 0x275b383cdbf) (.leaf 0x2e5d9cb508f))) (.fork (.fork (.fork (.leaf 0x14e72c4ca67)
      (.leaf 0x108e3d2cd0e315cb1b)) (.leaf 0x972a4628bea192)) (.fork (.leaf 0x273d48a51f7)
      (.leaf 0x14b5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x486d219)
      (.leaf 0x108f2c489ad)) (.leaf 0x28b359ad635)) (.fork (.fork (.leaf 0x4e24d31) (.leaf 0x17e7))
      (.leaf 0x16344d911fc))) (.fork (.fork (.fork (.leaf 0x1a81269492d)
      (.leaf 0x2e4fb3dd3882c70a5e26dc9b4)) (.leaf 0xae5eb85)) (.fork (.leaf 0x9cbd08f)
      (.leaf 0x49411103a40c102dc0a30264085)))) (.fork (.fork (.fork (.fork (.leaf 0x13070304087)
      (.leaf 0x34ccd0e)) (.leaf 0x2cf76ac5a8f)) (.fork (.leaf 0x9cbcf4f)
      (.leaf 0x2e59b3de75b64b991c6468d5a2fc8922))) (.fork (.fork (.fork (.leaf 0x407cbe7)
      (.leaf 0x9cd93714d8d21c48511f6424908c4220f4c3a04b2029209b40444085)) (.leaf 0xf763db0f62))
      (.fork (.leaf 0x4dbd35b) (.leaf 0xa86aa18599d5cc5359301053411002dc099)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b5ced5) (.leaf 0x539d1fa43749ad))
      (.leaf 0x2e5f54554f9)) (.fork (.fork (.leaf 0xb934c8d) (.leaf 0x192764754f6518500a34e8bd2))
      (.leaf
      (words [0x5e2f04ba62c50b12, 0x4e813738c683198c, 0x3450953ddcf483d0, 0xca23a72a59391fe4,
      0xa17a2ee8a6a27a89, 0x2e67b96acfcb3ca])))) (.fork (.fork (.fork (.leaf 0x4dec9a5)
      (.leaf 0x11f63fc88e1)) (.leaf 0x2b95a8be9fb)) (.fork (.leaf 0x17d7433d01b) (.leaf
      (words [0xf503340b7028c099, 0xa4f26b012f04940, 0x8a11f73d8ce812c8, 0x44e2136c4d612fe4,
      0x72e5e41658530539, 0x2a089ce2]))))) (.fork (.fork (.fork (.fork (.leaf 0xae0eb81)
      (.leaf 0x754412e)) (.leaf 0x2e5b64fd929)) (.fork (.leaf 0x4e6cf63)
      (.leaf 0x2e5cb3de7539cfa73a9ce09b5))) (.fork (.fork (.fork (.leaf 0x9c94b0b)
      (.leaf 0x1a8064617c85f097c059214e04e4138a4ba12103d00b0926908e0))
      (.leaf 0x4e413864df0fff34c8bca)) (.fork (.leaf 0x53c538d)
      (.leaf 0x9d2d7d25f3d7cc5e59790599162b56f53944d612f1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x590d63f) (.leaf 0x56fc084)) (.leaf 0x2e6159e565b)) (.fork (.fork (.leaf 0x5f04d51)
      (.leaf 0x1373)) (.leaf 0xb99ee5d9c9908f))) (.fork (.fork (.fork (.leaf 0xbcf299ca2b)
      (.leaf 0x2e50b3a2b8043290c837e0c90)) (.leaf 0x59694f24e292223d489b3)) (.fork
      (.leaf 0x4dd5213)
      (.leaf 0xa2a28a6a29165848a121447f51fa47c50923a18dd236f8bdc2eb0a76293c099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a6104440b7) (.leaf 0x29f6a281228485121047d8e81315c12f))
      (.leaf 0x2b7f9d2e72d)) (.fork (.leaf 0x2e5d3dacf57) (.leaf 0x10de4368f663d88e09328814d)))
      (.fork (.fork (.fork (.leaf 0x1517329cbd1) (.leaf 0x69d135a47d91f23fcc084))
      (.leaf 0xae56b8bae0e89348011fe)) (.fork (.leaf 0x2ce74e5537f)
      (.leaf 0x139f4e6d0c83ff8f6634b4c963238bca298c14d))))))

/-- A part of `db7_16`. -/
def db7_16_185 : Bank ℕ :=
  .fork db7_16_183 db7_16_184

/-- A part of `db7_16`. -/
def db7_16_186 : Bank ℕ :=
  .fork db7_16_182 db7_16_185

/-- A part of `db7_16`. -/
def db7_16_187 : Bank ℕ :=
  .fork db7_16_179 db7_16_186

/-- A part of `db7_16`. -/
def db7_16_188 : Bank ℕ :=
  .fork db7_16_172 db7_16_187

/-- A part of `db7_16`. -/
def db7_16_189 : Bank ℕ :=
  .fork db7_16_157 db7_16_188

/-- A part of `db7_16`. -/
def db7_16_190 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2)
      (.leaf 0x6a8994b4bc50ca3d88d5a3540d31247414d)) (.leaf 0x2ce34e55387)) (.fork (.fork
      (.leaf 0x15d52ff4bdb) (.leaf 0x2ce348551f64324c51)) (.leaf 0x2b95ae2eb83a24d20b))) (.fork
      (.fork (.fork (.leaf 0x1a7f04bc0b7) (.leaf 0x59152142c30084)) (.leaf 0x2b859d3e72b)) (.fork
      (.leaf 0x2e633dccf55) (.leaf 0x167d599ce0e3820df73510d40)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16565951652594164e) (.leaf 0x59d4084)) (.leaf 0x59bd665)) (.fork (.fork
      (.leaf 0x17cf37ecd51) (.leaf 0x15c1)) (.leaf 0xb3dd22947d90dd423cdba))) (.fork (.fork (.fork
      (.leaf 0x2feca31) (.leaf 0x29ff348cc55)) (.leaf 0x59794f64e392263d589b5)) (.fork
      (.leaf 0x4e25227) (.leaf 0x4058d462f20a7628c4099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3bf8efc3be8ef8) (.leaf 0xae3ea1aa8614df530921b2c48a6826a8125))
      (.leaf 0x179358ad5bd)) (.fork (.fork (.leaf 0xb97cca7) (.leaf 0x9cb8f563a04142))
      (.leaf 0xa6a29a0a66))) (.fork (.fork (.fork (.leaf 0x4e249b3)
      (.leaf 0x59ed1f64374f623a00c6828d4084)) (.leaf 0xa83e9ff)) (.fork (.leaf 0x62ed025)
      (.leaf 0xb92acecb3892144828f443a00d0f2c80a4828c49b826d89ac04bc125)))) (.fork (.fork (.fork
      (.fork (.leaf 0xae2eb89) (.leaf 0xed335bcd0e)) (.leaf 0x2e5f652592d)) (.fork (.leaf 0x1465)
      (.leaf 0x2cf79cf5228482d1fa4274dbf2c309a404bc111))) (.fork (.fork (.fork (.leaf 0x9cc4b11)
      (.leaf 0x58f55104ea11f643710da432109e40d10164044dbf)) (.leaf 0x53c94e8537900734d8bce)) (.fork
      (.leaf 0x572d2fb) (.leaf 0x59193764838bda2f28bc92998a622688085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec) (.leaf 0x587409b)) (.leaf 0x273d53d54c3))
      (.fork (.fork (.leaf 0x1aa3324cbf9) (.leaf 0x9d0272e9cb10893d34d4a3438085))
      (.leaf 0x2b96ae3274b9c9a7244848f43))) (.fork (.fork (.fork (.leaf 0x2ce3053413b)
      (.leaf 0xa86a8b29d24f5d)) (.leaf 0xa2a6895)) (.fork (.leaf 0x53b500b)
      (.leaf 0x9d61a774ea136c4d612fe482d00237e8d293454bca050c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6acdab1) (.leaf 0x380cd22)) (.leaf 0x2cf35f757b7)) (.fork (.leaf 0xa284dc3)
      (.leaf 0xb976727423cff3))) (.fork (.fork (.fork (.leaf 0x14f12c6ca69)
      (.leaf 0x47e91f7428908e3a00c572e9cb0a2380125)) (.leaf 0x3190c5a3140ba728a88c2)) (.fork
      (.leaf 0x9d251f7) (.leaf 0xf13))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x489d225)
      (.leaf 0x9d7274b6ad9a9e6999a64058414d04440b7)) (.leaf 0x28c159e5633)) (.fork (.fork
      (.leaf 0x139937ecd31) (.leaf 0x1a964e3d3884c092e848992233d58f552c74a5f))
      (.leaf 0x1a7064217a0))) (.fork (.fork (.fork (.leaf 0x1a8d26b492d)
      (.leaf 0x2e4fb3dd225297c9b9)) (.leaf 0xb936ce5)) (.fork (.leaf 0x9ce508f)
      (.leaf 0x2a08a7d1a4a6901a22686192248151f73a18dba31a8a4f26b014304bc111)))) (.fork (.fork
      (.fork (.fork (.leaf 0x134303fc085) (.leaf 0x2e4f0530142)) (.leaf 0x2e596aa5a95)) (.fork
      (.leaf 0x9cfcf57) (.leaf 0xb3dea2c9c916715929646591162b4274dd036f0dba3510d4234a0bdc2f689a2)))
      (.fork (.fork (.fork (.leaf 0x40d4bfb) (.leaf 0x47d8dbe348c085)) (.leaf 0x4ea139e4e50a5c))
      (.fork (.leaf 0x27294df535f) (.leaf 0xa314f63383cdf83740dbc))))))

/-- A part of `db7_16`. -/
def db7_16_191 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b7) (.leaf 0x102b))
      (.leaf 0x18ff530d463)) (.fork (.fork (.leaf 0x17ab31acbe5) (.leaf 0x27409cda72c422cdbe))
      (.leaf 0xb99ee5db946cffb3d6ce9ae56b8b483d20a))) (.fork (.fork (.fork (.leaf 0x41c0fd)
      (.leaf 0xb3dc9a8)) (.leaf 0x2e539d2673f)) (.fork (.leaf 0x136f427cfff)
      (.leaf 0x2a06a7da8a69c990963d2cf3f3718dbf3178b06)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63f58fb) (.leaf 0x69ed1f6)) (.leaf 0x28955eb579d)) (.fork (.fork
      (.leaf 0x1ab53834d63) (.leaf 0xa82109e)) (.leaf
      (words [0xc26dc9a4268814d, 0xf673d58f523cf8b, 0x85120e423d0023ff, 0x2ae02b7e4df93744,
      0xb976b8])))) (.fork (.fork (.fork (.leaf 0x48a4b1f) (.leaf 0xf413438c572920a34))
      (.leaf 0x6a319245ef121c3d30b11)) (.fork (.leaf 0x647d21d)
      (.leaf 0xa8229fea25909e42590943d08e81))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40d5033) (.leaf 0x6ac9aa869d9a6c47dc928246414d)) (.leaf 0x1aa159a55d5)) (.fork
      (.fork (.leaf 0x11a335bcd29) (.leaf 0xa832a084860ff23d50e802c84b08))
      (.leaf 0x919a464918a460))) (.fork (.fork (.fork (.leaf 0x59849b7) (.leaf
      (words [0x8e3178bfa2c409a2, 0xf423808dc63588c, 0x23d0343d30f483d1, 0x4487120743450964,
      0xa6669815d553b138, 0xda72d6a59a8e6a21, 0xae2aa18a24a74f9c, 0xf6b392b96ae52b8d, 0x2c])))
      (.leaf 0xb396b7d)) (.fork (.leaf 0x6a45035)
      (.leaf 0x2a08a2714dd48a11f74258ff93d08dce3510d303178a6604b8099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2f7c09b) (.leaf 0x272504b8111)) (.leaf 0x2a116a5da79)) (.fork
      (.leaf 0x648cf4b) (.leaf 0x6a399265ef8b13))) (.fork (.fork (.fork (.leaf 0xb92cb1d)
      (.leaf 0x9d24f673d888cd)) (.leaf 0xa2a289ea2510933720c60)) (.fork (.leaf 0x18ff4d752f9)
      (.leaf
      (words [0x4928ac91923240a3, 0xc662f2ca772974a, 0xcdc236f8d4e351, 0x65e9179b47e90924,
      0x17a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3540d4e3530d4a)
      (.leaf 0x1d5e7571d58)) (.leaf 0x53cd4dd)) (.fork (.fork (.leaf 0xa28cc5b)
      (.leaf 0x9ce122848611f74230f583d58f523a0412f)) (.leaf 0x2e67b976e51b3fe72e2eb4b10))) (.fork
      (.fork (.fork (.leaf 0x37ec8d3) (.leaf 0x165840590103d10bc72920a2a269012f))
      (.leaf 0x2e5ba2f68a1)) (.fork (.leaf 0x5965013) (.leaf
      (words [0xcd02dc0a30264085, 0xc12f049411103d40, 0x298a48247014d050, 0xe4370f763dd0e0e3,
      0xb9794d647d90d]))))) (.fork (.fork (.fork (.fork (.leaf 0xa276897) (.leaf 0x5e740a2))
      (.leaf 0x28bb650d909)) (.fork (.leaf 0xb974e05)
      (.leaf 0x2e5d9d6e7296a25214437509f40d50163a1cca32c40b0c293c9aa))) (.fork (.fork (.fork
      (.leaf 0x5f24b1f) (.leaf 0x47dd08c3ffc085)) (.leaf 0xa81289c9cd0f4b2c509ac)) (.fork
      (.leaf 0xaded211) (.leaf
      (words [0x20293c12f02bc099, 0x4e813748c6a2fe8b, 0x8a121447e91f740c, 0x858a13884df93584,
      0x7389cba7265e4165, 0x29f4a292])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x51b5467)
      (.leaf 0x13884850ff32c4cb0c298ca4f)) (.leaf 0x2b9159e5647)) (.fork (.fork
      (.leaf 0x1643373cd47) (.leaf 0x2e5847cd0303d9cb102920084))
      (.leaf 0x2e67b9767549ced22547e908f3d98f6326dc145))) (.fork (.fork (.fork (.leaf 0xa7d49a5)
      (.leaf 0x164a59216444de922928d48c304bc085)) (.leaf 0x3508d3834b88cd)) (.fork
      (.leaf 0xaded0c5) (.leaf 0x1a66698179c36e8d0f2f98bad29dc92d244c8c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1659050c09b) (.leaf 0x652c160)) (.leaf 0xa306759)) (.fork
      (.leaf 0x2b813d8cf43)
      (.leaf 0x2e54b93ae4aade966b597165248490d943250173d88f5d3d50a7728d48e7))) (.fork (.fork (.fork
      (.leaf 0x1373319cbcb) (.leaf 0x2e4e6a59a906a39a8c6a0936448551f6405cff33d58a482308084))
      (.leaf 0x43790d443290a2426108e40d102a40810164031002)) (.fork (.leaf 0x29f54de5373)
      (.leaf 0x650193e434d029))))))

/-- A part of `db7_16`. -/
def db7_16_192 : Bank ℕ :=
  .fork db7_16_190 db7_16_191

/-- A part of `db7_16`. -/
def db7_16_193 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464915)
      (.leaf 0x2a2fa2c566958b935847c009b)) (.leaf 0x59154e3)) (.fork (.fork (.leaf 0x5964bdb)
      (.leaf 0x138c3d98f623830df83290ba626dc085)) (.leaf 0xae56b86a2f288d48491fb))) (.fork (.fork
      (.fork (.leaf 0x1d7f05840cd) (.leaf 0x3d88f5d382cdfa)) (.leaf 0x2ce79d2e737)) (.fork
      (.leaf 0x405d003) (.leaf 0x10173d78a77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17aa5ea17a65e917a2) (.leaf 0x254c8c2)) (.leaf 0x5e9d793)) (.fork (.fork
      (.leaf 0x6954d5f) (.leaf 0x2a11a2a689d69a992453093864e011fb431cff23d30dcd3488d0f29249a8))
      (.leaf 0x2e4eb39ab8143210c637d8c8e))) (.fork (.fork (.fork (.leaf 0x3d34b17)
      (.leaf 0xa7fd388269012f)) (.leaf 0x519945c5148a67)) (.fork (.leaf 0x5935215)
      (.leaf 0x163c4d611f13a1ca6304400b7028c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dd8f743dc8f70) (.leaf 0x59314e44850f443d00f3e2c28a632684111))
      (.leaf 0x193b59a55c9)) (.fork (.fork (.leaf 0x4004d33) (.leaf 0x28939ce12283fc8f402c349a8))
      (.leaf 0x15ca57215c4))) (.fork (.fork (.fork (.leaf 0x53c49b9)
      (.leaf 0x163553414665161302297c915)) (.leaf 0x2e51a85ea09)) (.fork (.leaf 0x686502f)
      (.leaf 0xa7d9a905f0121847d90ca42390883fe4f582e9cb2026b08c304bc11102dc0a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb94ee51) (.leaf 0x5794085)) (.leaf 0x28936a0da71)) (.fork
      (.leaf 0x59bcf67) (.leaf 0xb3deb809d4d21047cd0c529dc9a2239c113))) (.fork (.fork (.fork
      (.leaf 0xa834b1d) (.leaf 0x28b29d24f62)) (.leaf 0x64b192264610273558bee)) (.fork
      (.leaf 0x17974d6d2f1) (.leaf
      (words [0xac24749190440099, 0x4ca42f2ca7729749, 0x7ed03440a90163dc, 0xb53553af4d752144,
      0x28c5643d67]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x324cc8f)
      (.leaf 0x57ac099)) (.leaf 0x28c554554d1)) (.fork (.fork (.leaf 0x316cc51)
      (.leaf 0x598164c4044dbc36e8db83508d372f78b0c2920084))
      (.leaf 0xb99ee5db946cff3ddcf563d309aa))) (.fork (.fork (.fork (.leaf 0xbf7249c8c3)
      (.leaf 0x2b839d22729)) (.leaf 0xa28e899)) (.fork (.leaf 0x5875013) (.leaf
      (words [0x4304bc125028c099, 0xca66293c9ac230c1, 0x7c91f03a04df62e9, 0x44db13584bf920a4,
      0x7cc59914c24e6939, 0x2a179d2e72e5f49]))))) (.fork (.fork (.fork (.fork (.leaf 0x9cb672b)
      (.leaf 0x16592c6c084)) (.leaf 0x638d8d1)) (.fork (.leaf 0x2a253804dd3)
      (.leaf 0xae2e8bb9d5108f3da8f443d089a2))) (.fork (.fork (.fork (.leaf 0x16592c74a71) (.leaf
      (words [0x572ee8b1029cc085, 0x8dbc3588d4e343cc, 0x88d1f7427d08e3fc, 0xe53d54dd535935e4,
      0xa7669a97b2597d63, 0x9a8a4a27e73e6ac9, 0xb932cfaa83a9faa2, 0x2e4e])))
      (.leaf 0x644990863f8922)) (.fork (.leaf 0x29f9485520b) (.leaf
      (words [0x423454c52293c0b9, 0x4dcc3568d4a3510d, 0xa90024000ffe3a0, 0x148190a0423908a4,
      0x9d2d4c])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e1d381)
      (.leaf 0x2e51b39ab7e43210c637d8c8e)) (.leaf 0x2a2f59ed643)) (.fork (.fork (.leaf 0x53c4d3b)
      (.leaf 0x179c59c11f643790dc4058f5e31a0be5230c084)) (.leaf 0x2a25a2ea752))) (.fork (.fork
      (.fork (.leaf 0x9ca49a1) (.leaf 0x12293d8cf44268812f)) (.leaf 0xb966e4b)) (.fork
      (.leaf 0x28b1432d097)
      (.leaf 0x9cb98f95e4164656e935848511fb3a04bad29209ac050c12f049c0e902dc0af)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14dd04bc091) (.leaf 0x434cff2)) (.leaf 0x29ff80ae01b)) (.fork
      (.leaf 0xa314f77) (.leaf 0x405cba729dc111))) (.fork (.fork (.fork (.leaf 0x3294bc1)
      (.leaf 0x47d8ffd3fc8e8036f8084)) (.leaf 0xa8baa24a869205)) (.fork (.leaf 0x275d4ebd35d)
      (.leaf 0x1792599d35848151fd3da8f6205341110264085))))))

/-- A part of `db7_16`. -/
def db7_16_194 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c74b1b) (.leaf 0x192c64610273558bee))
      (.leaf 0x1a9753dd46b)) (.fork (.fork (.leaf 0x19353234bed) (.leaf 0x9ce272e47dd08e4220ff2))
      (.leaf 0xb99ee5db946cffb3d6ce9ae54f4c))) (.fork (.fork (.fork (.leaf 0x289104c411d)
      (.leaf 0x164f)) (.leaf 0xa7e688d)) (.fork (.leaf 0x13a5434d001)
      (.leaf 0xa89967a59e163e58f0a77)))) (.fork (.fork (.fork (.fork (.leaf 0x699da61)
      (.leaf 0xd4328d0084)) (.leaf 0x2a0f5f1d7ab)) (.fork (.leaf 0x97d4e0f)
      (.leaf 0xb976b96ae0e72d436d08f3d88f443288b08))) (.fork (.fork (.fork (.leaf 0x138b2c6ca5d)
      (.leaf 0x47dd0dc4230ff23d88e80)) (.leaf 0x175c5d497485cf8be7)) (.fork (.leaf 0x272548551f1)
      (.leaf 0xa842a0ca82165c59052282c801430494099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x437d0db) (.leaf
      (words [0xfa37d8d2331489ad, 0x108a40d10163d4cd, 0xca27244d650d2423, 0xc9d6e74f9cf272c9,
      0xe5ab962e54a2ee89, 0x2]))) (.leaf 0x2741596562d)) (.fork (.fork (.leaf 0x135b36ecd2f)
      (.leaf 0xb3a921c43710ca4320f633290084)) (.leaf 0x64140af))) (.fork (.fork (.fork
      (.leaf 0x5f3c915) (.leaf 0x53f93a94db51f643710c7428109e3d88c92238014d0494084))
      (.leaf 0xb97eb91)) (.fork (.leaf 0x868d0c7) (.leaf 0x12183d58f542c409b726808e1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d64145) (.leaf 0x2e4b0534142)) (.leaf 0x2b8f6ac5a85)) (.fork
      (.leaf 0x1bf53d34ed7) (.leaf 0xb3dd1f6))) (.fork (.fork (.fork (.leaf 0x2fdcba7)
      (.leaf 0xb3d163447d91f03d8cdfa36ecd22)) (.leaf 0xb96acf2ae290d13808c9a)) (.fork
      (.leaf 0x1a994e45301) (.leaf 0xf7729dc1130264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3744dcf) (.leaf 0x275b64d98fb)) (.leaf 0x2cef541d4e9)) (.fork (.fork
      (.leaf 0xadecc8d) (.leaf 0x2a0f4e3138a4e21371)) (.leaf 0x2e519d6e74f43710cf423108a))) (.fork
      (.fork (.fork (.leaf 0x469c935) (.leaf 0x272d489921447d90db4320f633d108e1))
      (.leaf 0xa8469f5)) (.fork (.leaf 0x1793423d021) (.leaf
      (words [0xab26a09a404bc085, 0xb142c28a6628c49, 0xd10d0f2f28bc72f1, 0xa48610023ff0f4c3,
      0xa8664897ba575538, 0x2b96ae42b8e6a39]))))) (.fork (.fork (.fork (.fork (.leaf 0xa81ea01)
      (.leaf 0x1a9105080b7)) (.leaf 0x649d915)) (.fork (.leaf 0x10dd3dd4e87)
      (.leaf 0xb3de72942208e1))) (.fork (.fork (.fork (.leaf 0x69f4b0d)
      (.leaf 0x121a48551fb3d28c5d315cb13)) (.leaf 0x26d09aa26808e1)) (.fork (.leaf 0xb94d227)
      (.leaf 0x40d10254080a4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x150c54295085419504)
      (.leaf 0x298c084)) (.leaf 0x2cf959e5651)) (.fork (.fork (.leaf 0x179136e4d4b)
      (.leaf 0x11f34368ff23a04084)) (.leaf 0xb99ee5d9d52740423cf6326dc145))) (.fork (.fork (.fork
      (.leaf 0xb38c9ad) (.leaf 0x15bd5158d4e3530d392fa0be62f3cbc6)) (.leaf 0x58a94c24d691f2))
      (.fork (.leaf 0xb92d0c5) (.leaf 0x162e4d611fb40590133748c683178c542f28a4f03d4099)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2dc0ad) (.leaf
      (words [0x542c50b0826d89a2, 0x8dbc325cc933178c, 0xdccf4c3d10f42371, 0x743210c6425908c3,
      0x8949cf921c48451f, 0x2e55b3fecf2a7e2]))) (.leaf 0x9cde725)) (.fork (.leaf 0x2ced3da4f49)
      (.leaf 0x59394dc4df9224486501726d88e1))) (.fork (.fork (.fork (.leaf 0x2f64bcf)
      (.leaf 0x12274855035)) (.leaf 0x5168921)) (.fork (.leaf 0x4e3d375)
      (.leaf 0x6a99666597564e4324d322eb4b1e29c4a6329240a5))))))

/-- A part of `db7_16`. -/
def db7_16_195 : Bank ℕ :=
  .fork db7_16_193 db7_16_194

/-- A part of `db7_16`. -/
def db7_16_196 : Bank ℕ :=
  .fork db7_16_192 db7_16_195

/-- A part of `db7_16`. -/
def db7_16_197 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf
      (words [0x563150bc1239c125, 0x10884040e0a3288c, 0x7dd0ca43210c4428, 0xc530536f4db13584,
      0xa239d6e74b59e163, 0x2e60b92a]))) (.leaf 0x2e614ead389)) (.fork (.fork (.leaf 0x163d3194bd9)
      (.leaf 0x12153fc8f563d088c2)) (.leaf
      (words [0xc8408100236e89b4, 0x121247dd0dc43290, 0xe0e74f9cce72d487, 0xfb3d6ce9ae56b8ba,
      0xb976e4eb932cf])))) (.fork (.fork (.fork (.leaf 0x3840c3) (.leaf 0x3198bdc230c084))
      (.leaf 0x9cf672f)) (.fork (.leaf 0x11f3423cff9) (.leaf 0x167a3d9cd44343ca77)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59c566f) (.leaf 0x47dc110)) (.leaf 0x69dd7a7)) (.fork (.fork
      (.leaf 0x190d3734d55) (.leaf 0x2cfca2751f63a00b14))
      (.leaf 0x2e5db3e2a00a2d28b09d527369cc522947dd096423cf4c37d8dbb31789ac))) (.fork (.fork (.fork
      (.leaf 0x353ca3b) (.leaf 0xa7fd7c85f097c04de13764dd136548509b626909a2))
      (.leaf 0x2fd8bec2f88bba2e98a2b)) (.fork (.leaf 0x53ad21b)
      (.leaf 0x14d552d149648511fb3a04a77293c9ac0440099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d60f563d50f52) (.leaf 0x14f653c94f05394f4a3d00f3e)) (.leaf 0x190758e55c9)) (.fork
      (.fork (.leaf 0x3c1cd15) (.leaf 0xa8191f63fc8f572c349a8)) (.leaf 0x4d7935c4d69358))) (.fork
      (.fork (.fork (.leaf 0x5254953) (.leaf 0x530d1f6436509d422cf62)) (.leaf 0x2cf3a88ea05))
      (.fork (.leaf 0x647d027) (.leaf 0x1a6c64111fb4074ff3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2cf4b3cacf0b3bacec) (.leaf 0x5874085)) (.leaf 0x27336a3da67)) (.fork (.leaf 0x15b9)
      (.leaf 0xb3de7409cb0113))) (.fork (.fork (.fork (.leaf 0xa284b1f) (.leaf 0xd4e3530d23))
      (.leaf 0x596965059190173500bd8)) (.fork (.leaf 0x593d381)
      (.leaf 0x17e059995bd54493a84ba0f723d7814f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3180c5e3170c5a) (.leaf 0x69040b7)) (.leaf 0x2895538d4cf)) (.fork (.fork
      (.leaf 0x7524c6b) (.leaf 0x10963fc8f633d58f543a04143)) (.leaf 0x9d4a74847d8f77))) (.fork
      (.fork (.fork (.leaf 0x58c14f) (.leaf 0x2cffa8b2a03)) (.leaf 0x2b8ba2f6893)) (.fork
      (.leaf 0x1517437500b) (.leaf 0x28a0a2311f63a04bc1230c111)))) (.fork (.fork (.fork (.fork
      (.leaf 0x218c862a188861a184) (.leaf 0x3d5ce80)) (.leaf 0x5f857d7)) (.fork (.leaf 0xa7d4dd3)
      (.leaf
      (words [0xe626d49b226b0914, 0xe0c3538d4c3280b, 0x89121b423d0203d5, 0xc53a54564c113024,
      0x7d95ef17ba5ec950, 0x52b906a517e15f71, 0xb3e2cf4b3caceaae, 0xb976e4c])))) (.fork (.fork
      (.fork (.leaf 0x16452c24a71) (.leaf 0xa28122847dd0a04224e8136e8c5726d4143))
      (.leaf 0x120447e91f0)) (.fork (.leaf 0x28a3488d1fb) (.leaf 0x148d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4d95363) (.leaf 0x6a11a7c47dd0893fccd1526b40b7))
      (.leaf 0x2a09596563f)) (.fork (.fork (.leaf 0x1467357cd37)
      (.leaf 0x2e56b38eb7da87d22648490c93738d233438ca22c68a3423808cc)) (.leaf 0xa2a289ea251095)))
      (.fork (.fork (.fork (.leaf 0x1be92684933) (.leaf 0xb3de73f4894084)) (.leaf 0xb3d6ce3))
      (.fork (.leaf 0x275d437508f) (.leaf
      (words [0x2f049c0b7028c099, 0xcb2029209ac23841, 0x8a12144814f583a1, 0x659616284e2137e4,
      0x272]))))) (.fork (.fork (.fork (.fork (.leaf 0x13950534085) (.leaf 0x3c44d0e))
      (.leaf 0x6f75bd3)) (.fork (.leaf 0xa25cf4b)
      (.leaf 0x2e56b952b91595964e5409226484501726d49a3))) (.fork (.fork (.fork (.leaf 0x2f7cbc1)
      (.leaf
      (words [0x802eeca350440084, 0x51f640c8ffd3fc8e, 0x941a4668f17b6571, 0x46a41a7c69e1a5a6,
      0xa7f5ab]))) (.leaf 0x6ac9aa86a78928)) (.fork (.leaf 0x27414e4535b)
      (.leaf 0x19045e7135a4d6130147eca63))))))

/-- A part of `db7_16`. -/
def db7_16_198 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71)
      (.leaf 0x5f610d140c50284078f68)) (.leaf 0x193153c5461)) (.fork (.fork (.leaf 0x17d93264be5)
      (.leaf 0x2a08a7d10a1)) (.leaf 0xa824f56))) (.fork (.fork (.fork (.leaf 0x272504bc113)
      (.leaf 0x1a8f26a0918)) (.leaf 0x2e659d6e739)) (.fork (.leaf 0x4dfd003) (.leaf
      (words [0xc1293c8c9050c12f, 0x920b3fcce87343cb, 0x9395ba53593a84df, 0x69f97e05eb96785,
      0xb3dace2a829ab]))))) (.fork (.fork (.fork (.fork (.leaf 0x193064b992c64a9928)
      (.leaf 0x11f643710a0423108a3fc8f62)) (.leaf 0x28c75f8d7a1)) (.fork (.fork (.leaf 0x8604dd1)
      (.leaf 0xba7)) (.leaf 0x2e5d9cb5212423cff93d9cf40314c99e))) (.fork (.fork (.fork
      (.leaf 0x13772c1ca5d) (.leaf 0xae5ab8e4854b0c2c18161)) (.leaf 0x6a799365f38f5e)) (.fork
      (.leaf 0x6a1d21d) (.leaf 0xa82a7389cb922848991fb47cd08d3d60f562c689b2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x428d09f) (.leaf 0x9ce2724486cf442eb49ad))
      (.leaf 0x272b592d62d)) (.fork (.fork (.leaf 0x350cd2f) (.leaf 0x3d8cf5c3230ba72308084))
      (.leaf 0x52340df))) (.fork (.fork (.fork (.leaf 0x17ad267c919)
      (.leaf 0x2a079cf565848712103fc8e803144b2026dc9a12308085)) (.leaf 0xb92eb7b)) (.fork
      (.leaf 0x74e5093) (.leaf
      (words [0x66293c9a30444085, 0x91f2427d0023ff0a, 0x8b96285309374481, 0x5e997a45e416445,
      0x6999a6]))))) (.fork (.fork (.fork (.fork (.leaf 0x356c0af) (.leaf 0x10cb3d7ce80))
      (.leaf 0x6a65a85)) (.fork (.leaf 0x6a24f49) (.leaf 0xb3fcf772c549ab))) (.fork (.fork (.fork
      (.leaf 0x3504bd9) (.leaf 0xa25672f58d136c485120447ccf633d58f443d08df434b0a2a050c085))
      (.leaf 0xa832a02a7e10a33738c66)) (.fork (.leaf 0x19294e452f9) (.leaf
      (words [0x4926d89ac249c143, 0x4dbe3510c5a29dca, 0x4797b647f50923a0, 0x2a2427389cba7246,
      0xa7fa9f4a25289]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3634d89)
      (.leaf 0x101d3ff0e872e9ca4f239c8c9)) (.leaf 0x2b91545d4dd)) (.fork (.fork (.leaf 0xa7fcc69)
      (.leaf 0x9d6d4fe5358a68)) (.leaf 0x533500c34f0c653174bd42f48111))) (.fork (.fork (.fork
      (.leaf 0x101b244c8e1) (.leaf 0x275f)) (.leaf 0x2e65a3168a9)) (.fork (.leaf 0x167b437d017)
      (.leaf 0x2b96ae42b8e58f16284828f442eecb0a28c48c904bc1250444085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x28bca2ea8b8a2da8b4) (.leaf 0x574c918)) (.leaf 0x2a0964bd90d)) (.fork
      (.leaf 0x3b44e81) (.leaf 0x9ca537c4de93744db93642c1ca5d))) (.fork (.fork (.fork
      (.leaf 0x64a4b21) (.leaf 0x4000e80315cbc6)) (.leaf 0xa84a8aa9d08f61)) (.fork
      (.leaf 0xb38d219) (.leaf
      (words [0xc824648e704440a3, 0x10123ffcff334c0b, 0x281096423908b408, 0xd535535848511f64,
      0x163c58ad5b])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x536d4d7)
      (.leaf 0x2e66b972e522c809b7)) (.leaf 0x2ce9599564f)) (.fork (.fork (.leaf 0x166737dcd43)
      (.leaf 0x2a036a1991e5e94b10)) (.leaf 0xb99ee5dadee7549cf508f3d8c9b72348145))) (.fork (.fork
      (.fork (.leaf 0xadfc9a1) (.leaf 0x12284890dbe2eec085)) (.leaf 0x57214604be091d)) (.fork
      (.leaf 0xb38d0c5) (.leaf 0x58b935847ed0163748dd03718bde29d8099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x179104440a3) (.leaf
      (words [0xa62c808c304bc111, 0x908e40d10163d60b, 0x8491f643290c8427, 0x5f0122848992144,
      0xa08a81a9fea7d9a9, 0x2]))) (.leaf 0xa81e737)) (.fork (.leaf 0x2b973ddcf41)
      (.leaf 0x10c937d8c8e))) (.fork (.fork (.fork (.leaf 0x1397323cbc7) (.leaf 0x2998a5f))
      (.leaf 0x10203540be824600a3)) (.fork (.leaf 0x2a1f4e7d36d) (.leaf 0x1aa8599ce0d0264085))))))

/-- A part of `db7_16`. -/
def db7_16_199 : Bank ℕ :=
  .fork db7_16_197 db7_16_198

/-- A part of `db7_16`. -/
def db7_16_200 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c99f) (.leaf 0x11f73fe4f770494085))
      (.leaf 0x17b35395457)) (.fork (.fork (.leaf 0x2fb4be3)
      (.leaf 0x48992184008f442ee8b2026dc084)) (.leaf 0xf6d))) (.fork (.fork (.fork
      (.leaf 0x204f058c0df) (.leaf 0x58a11f647c0084)) (.leaf 0x2cf79d76733)) (.fork
      (.leaf 0x4c95003) (.leaf
      (words [0x813500bc72eeca2b, 0x162842810163d58e, 0x96964e591964458f, 0x4a28288c9cba7245,
      0x29fea7d28a]))))) (.fork (.fork (.fork (.fork (.leaf 0x17d25f417ce5f317ca)
      (.leaf 0xbc728a8085)) (.leaf 0x27415f1d795)) (.fork (.fork (.leaf 0x6a3cd65)
      (.leaf 0xa29e72e427908d)) (.leaf 0x139))) (.fork (.fork (.fork (.leaf 0x40cca4f)
      (.leaf 0x48912233d04d0e315ca4828d08e0)) (.leaf 0x69b19045e711fc)) (.fork (.leaf 0x5edd21d)
      (.leaf
      (words [0xcd02dc0a30264085, 0xcdbe3158a5d293c0, 0x8511fb47d908e3a1, 0xc53994d64d093384,
      0xa745e9177a5dc163, 0x2a2e28599ffe6f19, 0x259e91])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x404d011) (.leaf 0x486cba726b49a1)) (.leaf 0x1a83592d5d5)) (.fork (.fork
      (.leaf 0x4284dd1) (.leaf 0xae2d3a04e7937b)) (.leaf 0x6449910643990c))) (.fork (.fork (.fork
      (.leaf 0x163b) (.leaf 0x14dc487100b3fccf44)) (.leaf 0x2e63a8bea09)) (.fork
      (.leaf 0x1a714255035) (.leaf
      (words [0x3123808d302dc0af, 0x8ba72c70a4828d4a, 0xd6122247dcff23d0, 0xe9cb9a925f0936c4,
      0x29f]))))) (.fork (.fork (.fork (.fork (.leaf 0x24640a5) (.leaf 0x164b2c2c084))
      (.leaf 0x29f96a05a77)) (.fork (.leaf 0x5f14f55) (.leaf 0x7b0c0d7))) (.fork (.fork (.fork
      (.leaf 0xae3cb07) (.leaf 0xb3a2a2ca81aa02a2767494870f4c3d2c9a8)) (.leaf 0x7589d587538d72))
      (.fork (.leaf 0x17c74e452ef) (.leaf 0xa3150202f28a6224a40a30264085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x34c8d3034b8d2c) (.leaf 0x6f6c127)) (.leaf 0x2a0f53dd4db))
      (.fork (.fork (.leaf 0x9ce4c57) (.leaf 0x9ce122848611f74230f583d58f543a0412f))
      (.leaf 0x2e67b976b8848a0dff34a4c522eb4b16))) (.fork (.fork (.fork (.leaf 0xd4b244c8cd)
      (.leaf 0x27485f3d797)) (.leaf 0x2cf5a2ee89d)) (.fork (.leaf 0x163f428d017)
      (.leaf 0xa82aa06a7da7289c9a72443790ca40a8ff23a00dcc3190a4826d89ac)))) (.fork (.fork (.fork
      (.fork (.leaf 0x274a9d227469d12742) (.leaf 0x11f6319cbba)) (.leaf 0x274b64ed8fb)) (.fork
      (.leaf 0xb38cdfb) (.leaf 0x9d6d0dd427d095405cca32f78bd828c4161))) (.fork (.fork (.fork
      (.leaf 0x17a3) (.leaf 0x28a04084f533d2cd0f315c085)) (.leaf 0x96ca5a89678f1b)) (.fork
      (.leaf 0x2a09488d20b) (.leaf 0x121447e8e81293c14304440a30264085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4e9539f) (.leaf 0x4db91f6423cdba2f40a6928eca2a26d8099))
      (.leaf 0x2b7d5995647)) (.fork (.fork (.leaf 0x583cd47) (.leaf 0x1a6d58d55d53714d0f))
      (.leaf 0x2739423108a))) (.fork (.fork (.fork (.leaf 0xa2349a5) (.leaf 0x9cfd4f753094c0))
      (.leaf 0xb98ee55)) (.fork (.leaf 0xa82509d) (.leaf 0xae4ab8eae11213)))) (.fork (.fork (.fork
      (.fork (.leaf 0x160903d4099) (.leaf 0x10db3d88e80)) (.leaf 0xa256725)) (.fork
      (.leaf 0xa844f57) (.leaf 0x9cad4e353094c0))) (.fork (.fork (.fork (.leaf 0x4c94bc5) (.leaf
      (words [0x5f26e014c02dc084, 0xd3a34c0c662c7ca, 0xd08f403740d50351, 0x547d90163ffcf4c3,
      0x5f017a5487121]))) (.leaf 0xb3f2cf2b3a12192c509ac)) (.fork (.leaf 0x28a74e3d367)
      (.leaf 0x274b599d36f4db135847c10ca42890a029c4a490494111))))))

/-- A part of `db7_16`. -/
def db7_16_201 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f50bd22f40bce)
      (.leaf 0x6f61bd66f51bd2)) (.leaf 0x272d53954c3)) (.fork (.fork (.leaf 0x1a77319cbf9)
      (.leaf 0x1a7c5edd7ac489922448490303d10b082c18a4926a09a2))
      (.leaf 0xb992e5db946cfcb3cab94ae290db3238bbb))) (.fork (.fork (.fork (.leaf 0x2a17053c127)
      (.leaf 0x2ce79d22737)) (.leaf 0xa8568ad)) (.fork (.leaf 0x5285007) (.leaf
      (words [0x61050c12f04440b7, 0xb1a292492223241, 0x23cc533140bc12c8, 0x13748d623538d233,
      0x7a45e411f63d10e8, 0xfa9f669d17c25eb9, 0xa7]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a8e6a31a8a6a21a86) (.leaf 0x2e5f0580143)) (.leaf 0x5f057af)) (.fork
      (.leaf 0x9ce4dbf) (.leaf 0x2e5db3fecfaa8b675e9d6a72d423c9a9))) (.fork (.fork (.fork
      (.leaf 0x516ca67) (.leaf 0x437d0ca3a00d0e2e988c3)) (.leaf 0x14b452a94a05258d3b)) (.fork
      (.leaf 0x272f486d1f7) (.leaf 0x1497))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x482d205)
      (.leaf 0x2e4cb3bace69cf1359489920a48151fd4230a6826d49ad)) (.leaf 0x289f593d635)) (.fork
      (.fork (.leaf 0x4dd4d2f) (.leaf 0x4320f63)) (.leaf 0xa294145))) (.fork (.fork (.fork
      (.leaf 0x192d26d491f) (.leaf 0x164853813784840f4026909a2)) (.leaf 0xae46b7b)) (.fork
      (.leaf 0x9c95089) (.leaf
      (words [0xc26d89a42688111, 0xf423830ca42e9cb, 0x7c908e3ddcf563d1, 0xa5eb121448491f64,
      0x9f469f1a7465298f, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x47dc113)
      (.leaf 0x4bbc085)) (.leaf 0x2cef6a9da89)) (.fork (.leaf 0x3c64f05)
      (.leaf 0xa3168bc545d4ff53291fd))) (.fork (.fork (.fork (.leaf 0xf73329cbad)
      (.leaf 0x11f6422cf6337ecdd036fca34)) (.leaf 0x3290c9a3240bbb)) (.fork (.leaf 0x1bfd4e3d307)
      (.leaf 0x10dd3dd8161)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3834e09)
      (.leaf 0x539d1f73fe49ad)) (.leaf 0x2e5d541d4f1)) (.fork (.fork (.leaf 0xb3acc93)
      (.leaf 0x1927646d4f6518500a34e8bd2)) (.leaf 0x28a9593964458d50954059010))) (.fork (.fork
      (.fork (.leaf 0x4c94955) (.leaf 0x11f6436d0c83d8c8e1)) (.leaf 0x2b8ba8969fb)) (.fork
      (.leaf 0x5ef5021) (.leaf 0x596164e40590103d10bc7293ca31269012f)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa896a23) (.leaf 0x1a6c5e711fb)) (.leaf 0x2b8f652d91b)) (.fork
      (.leaf 0x4df4f45) (.leaf 0x482d0893fcc111))) (.fork (.fork (.fork (.leaf 0x1aaf)
      (.leaf 0xa8211f6427909c31408c3)) (.leaf 0x489921c4848ff3)) (.fork (.leaf 0x519d2ff)
      (.leaf 0xa8bdab369dd034249c8e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x58bd629)
      (.leaf 0x40548e0)) (.leaf 0x2e5d59c5659)) (.fork (.fork (.leaf 0x5eb4d4f) (.leaf 0xa5d))
      (.leaf 0x9cce72d425cc54))) (.fork (.fork (.fork (.leaf 0xb9549b9) (.leaf
      (words [0xf835bcbc924d88c3, 0x13294c313074018d, 0xf81bcc6f195db4de, 0x88011ffe6fc9be86,
      0xa7fe01]))) (.leaf 0x59114dc4dd09a3)) (.fork (.leaf 0x433d0c5)
      (.leaf 0x16444dd12143d10e872c30a4f050c12704440f502dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x194905840ad) (.leaf 0xb3de7552380084)) (.leaf 0x2b819d2e725)) (.fork
      (.leaf 0x2e533d8cf55) (.leaf 0x59bd4fd4e5d01729dc8e1))) (.fork (.fork (.fork
      (.leaf 0x539cbcf) (.leaf 0x4854a6726dc085))
      (.leaf 0x10de43510ca42890a0427909840d102a40810164031002)) (.fork (.leaf 0x2b8d4e8537d)
      (.leaf 0x43790dc431cf71))))))

/-- A part of `db7_16`. -/
def db7_16_202 : Bank ℕ :=
  .fork db7_16_200 db7_16_201

/-- A part of `db7_16`. -/
def db7_16_203 : Bank ℕ :=
  .fork db7_16_199 db7_16_202

/-- A part of `db7_16`. -/
def db7_16_204 : Bank ℕ :=
  .fork db7_16_196 db7_16_203

/-- A part of `db7_16`. -/
def db7_16_205 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x3ddcc8e2eb41430264085))
      (.leaf 0x2cf74ebd383)) (.fork (.fork (.leaf 0x162b314cbdb) (.leaf 0x12154058f563d08e81))
      (.leaf 0x11b))) (.fork (.fork (.fork (.leaf 0x1a9505140b9) (.leaf 0x3748dc336f8d0e))
      (.leaf 0x2b8f9d66729)) (.fork (.leaf 0x3dc4f67)
      (.leaf 0xb952cec59e921c43710023fccf763dc8f693454c8e2f28a62)))) (.fork (.fork (.fork (.fork
      (.leaf 0x598565d) (.leaf 0x26d09aa26808e0)) (.leaf 0x647d7bd)) (.fork (.fork
      (.leaf 0x6354d59) (.leaf 0x136c3830e0a3740dce3510d30343cca63290c6a3198bc6))
      (.leaf 0x2e61b975229423cc8d268c8c9))) (.fork (.fork (.fork (.leaf 0x329ca31)
      (.leaf 0xa7fcf5828a89b826908cd)) (.leaf 0x59d150c4e90f6c)) (.fork (.leaf 0x535d207)
      (.leaf 0x138a48511f13d30e863748d442f70b0c292414304400b7028c099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d0cf41) (.leaf 0xa7d537e42849ad)) (.leaf 0x17b7595d5bd)) (.fork
      (.fork (.leaf 0x3504d0f) (.leaf 0xf702f6cba728ac14c0440084)) (.leaf 0x100a4021006))) (.fork
      (.fork (.fork (.leaf 0x13a7) (.leaf 0x47d90dd4248ff33d88a35)) (.leaf 0x2ce7a85ea03)) (.fork
      (.leaf 0x1909425d029) (.leaf 0x5f0163e58f162847dd09e3fccc542f20ba7292412f0494111028c085))))
      (.fork (.fork (.fork (.fork (.leaf 0xae5eb95) (.leaf 0x20113714d6e)) (.leaf 0x69ada61))
      (.fork (.leaf 0x539cf49) (.leaf 0xb3de7539cad2103240c572c289a2))) (.fork (.fork (.fork
      (.leaf 0xa234b0b) (.leaf 0x1a6c47ed1f637408cd)) (.leaf 0x596965059190113500bd8)) (.fork
      (.leaf 0x5915375) (.leaf 0x4440a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ff4bfb) (.leaf 0x692c0b7)) (.leaf 0x274b54054c5)) (.fork (.fork
      (.leaf 0x1ab73294bfb) (.leaf 0x1a7664397904814dcf370cd503538912))
      (.leaf 0xb99ee5db946cff3d8cb132c409ab))) (.fork (.fork (.fork (.leaf 0x2e4f053c145)
      (.leaf 0x4e193844e09380)) (.leaf 0x2b81a2c6895)) (.fork (.leaf 0x1501432d00b)
      (.leaf 0x11f73a04a48058414d050c12f049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x6ff5bfb) (.leaf 0x3d50f4a3d00e80)) (.leaf 0x2e535f457c7)) (.fork
      (.leaf 0x28bb380cdc7) (.leaf 0x5f610d143210c63dc8f703da0e872fe4ba72384161))) (.fork (.fork
      (.fork (.leaf 0x5734a71) (.leaf 0x47dce81343cc572c6c8e1)) (.leaf 0x3740dc636f0d0f)) (.fork
      (.leaf 0x289148451fd) (.leaf 0xcc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4bed2f9)
      (.leaf 0x9d6d66458a15d554493aa47dcf7105340b7)) (.leaf 0x2a03594d63f)) (.fork (.fork
      (.leaf 0x13ad383cd31) (.leaf
      (words [0xe023308c204bc084, 0x4ba62c50b12299c8, 0x748dd03590d62350, 0xeb3d12284324e0e3,
      0x2cf]))) (.leaf 0x48291f6))) (.fork (.fork (.fork (.leaf 0x6aa4929)
      (.leaf 0x2cf74894dbd26d0084)) (.leaf 0xb966ced)) (.fork (.leaf 0x2749432508f)
      (.leaf 0x63e57ae4814a48050c12f049c11103d40cd02dc0af0264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x137504bc087) (.leaf 0x351c085)) (.leaf 0x6a9da9d)) (.fork (.leaf 0x9d54f6b)
      (.leaf 0x24600b9))) (.fork (.fork (.fork (.leaf 0x4324c91) (.leaf 0xa86135a2978084))
      (.leaf 0x59f967459a8a76)) (.fork (.leaf 0x27374dfd359) (.leaf 0x9d2d0de437108d3dc4a49))))))

/-- A part of `db7_16`. -/
def db7_16_206 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x297ca5d) (.leaf 0x28bca2ea8b6))
      (.leaf 0x191b538d463)) (.fork (.fork (.leaf 0x5eecbe5) (.leaf 0x27549d251f6))
      (.leaf 0x2e67b976e51a2e922348149b2))) (.fork (.fork (.fork (.leaf 0x25bf04bc107)
      (.leaf 0xb39c9a8)) (.leaf 0x2e559d5673f)) (.fork (.leaf 0x4ded001)
      (.leaf 0x489cf582c80143)))) (.fork (.fork (.fork (.fork (.leaf 0x191c64699186459914)
      (.leaf 0x2a09488d1f6)) (.leaf 0x28a95f0579d)) (.fork (.fork (.leaf 0x6fdcd6f) (.leaf 0x164b))
      (.leaf 0x2e5dadf6740423c14d))) (.fork (.fork (.fork (.leaf 0x4c0ca63)
      (.leaf 0x3d04d0e315ca34)) (.leaf 0x6a5992e5f192263d58b1b)) (.fork (.leaf 0x69b51fd) (.leaf
      (words [0x63293c1430440099, 0x8e8134c0bc82c50a, 0x8510ca428102a3d5, 0x84e1137e4d953594,
      0x72e596138e4e2938, 0x2])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x42610964251092)
      (.leaf
      (words [0x4136e8c522c289a2, 0xd08c4228f443d08f, 0xd713584851212432, 0xe535939a4e5138f4,
      0x7529d2e73c9cc963, 0x32e4aae52a2ea24a, 0x2e4eb9]))) (.leaf 0x200358ad5f9)) (.fork (.fork
      (.leaf 0x120b373cd29) (.leaf 0xa7e28b0a260ff23d24e803488085)) (.leaf 0xa86aa18a85aa14)))
      (.fork (.fork (.fork (.leaf 0x1763254c919) (.leaf 0x2e679cee72d423c9b7)) (.leaf 0xb3deb8f))
      (.fork (.leaf 0x1aab434d035) (.leaf
      (words [0x3526d89ac02dc0af, 0xe812ff0bec2920a, 0x3e50a042290343d3, 0x8a2827389cba7246,
      0x2a0]))))) (.fork (.fork (.fork (.fork (.leaf 0x31ac127) (.leaf 0x2b7b053412e))
      (.leaf 0x2a2f6ad5a79)) (.fork (.leaf 0x6504f69) (.leaf 0x28a4a2410953710c5c))) (.fork (.fork
      (.fork (.leaf 0xb97cb1b) (.leaf 0xf633140bba2e9812f)) (.leaf 0xa83aa04a7e909d3740c68)) (.fork
      (.leaf 0x191b4ded2f9) (.leaf 0xa8bdab34db936c4c04a6302e4085)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3584d5f) (.leaf 0x11c03bc0d882ae0950)) (.leaf 0x2b7b53fd4df)) (.fork
      (.fork (.leaf 0x28c7329cc5d) (.leaf 0x122836e8d0e26e0143)) (.leaf 0x9af))) (.fork (.fork
      (.fork (.leaf 0x3d349af) (.leaf 0x28ad9d211fa4248df837d8dbe36f0c8d)) (.leaf 0x2e5da2ee8a7))
      (.fork (.leaf 0x1667432d017) (.leaf 0x4368ff23a00a48)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa29e8a3) (.leaf 0x1aa85f60f67)) (.leaf 0x29fd645590f)) (.fork (.leaf 0x383cdfb)
      (.leaf 0x2cf7b39daa26a71a8b43390353830d602ff0926))) (.fork (.fork (.fork (.leaf 0x6454b0d)
      (.leaf 0xb938f633d14e80315c8e0)) (.leaf 0xa8328a49cf0f552c709b4)) (.fork (.leaf 0xae15215)
      (.leaf 0x29f4a2827389c90f4c3a049b5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x531d4c3)
      (.leaf 0xb38921447d908f28a8142)) (.leaf 0x597564f)) (.fork (.fork (.leaf 0x593cd47)
      (.leaf 0x2cfaa87ea17a8090dc3fccf673d60f442c409a8))
      (.leaf 0xb99ee5d9d527379cb508f3d8cc5326dc145))) (.fork (.fork (.fork (.leaf 0xa82c9b3)
      (.leaf 0xdf8343cca328d4084)) (.leaf 0x40410063ff0ff23a008e7)) (.fork (.leaf 0xae2d0d5)
      (.leaf 0x59194de4dd920e3cf89a2)))) (.fork (.fork (.fork (.fork (.leaf 0x2e40a5)
      (.leaf 0x3bd0ed63a04ba6)) (.leaf 0xa7fe72f)) (.fork (.leaf 0x2b8b3db4f43)
      (.leaf 0x16713d9cd4329dca5d))) (.fork (.fork (.fork (.leaf 0x4dfcbc9)
      (.leaf 0x6a094e351a94594848f422c24a67)) (.leaf 0xa4e28e8a30)) (.fork (.leaf 0x2a0d4e2536d)
      (.leaf 0x1aa8599ce090264085))))))

/-- A part of `db7_16`. -/
def db7_16_207 : Bank ℕ :=
  .fork db7_16_205 db7_16_206

/-- A part of `db7_16`. -/
def db7_16_208 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930)
      (.leaf 0x2a2f9d2d668599966453093a84db11f229c809b)) (.leaf 0x59e5511)) (.fork (.fork
      (.leaf 0x166b323cbdf) (.leaf 0x3fc8f443d089b7050c085))
      (.leaf 0xb976e51b3d6b8ba8bea25a2ee88c43790dc428109e))) (.fork (.fork (.fork
      (.leaf 0x1ee705840d7) (.leaf 0xdbe36e0d442334084)) (.leaf 0x2cf39d56735)) (.fork
      (.leaf 0x130340cd003) (.leaf 0xa8bd3aa4ea136e4db0a63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5efd7b9) (.leaf 0x2f9ca2a)) (.leaf 0x27315ee5791)) (.fork (.fork
      (.leaf 0x1a77373cd61) (.leaf 0x48a121c4860f583d58f4c3d08a4926e09a804b80b6))
      (.leaf 0x166059793904e193804dd92284898ffd3d60f563d48f423cf8d3234b09b3))) (.fork (.fork (.fork
      (.leaf 0x1003297ca4f) (.leaf 0xa7fda6d)) (.leaf 0x57495c856f8a73)) (.fork (.leaf 0x5e451f1)
      (.leaf 0x244a8b896294d9120b42890a040290003ffcdbe3508d302978a3b2384143))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4004ffd) (.leaf 0x14db486cdba26b49a1)) (.leaf 0x1a7158d55d5))
      (.fork (.fork (.leaf 0x40a4d59) (.leaf 0xff23d58d232c348cd)) (.leaf 0x5e597945e49790)))
      (.fork (.fork (.fork (.leaf 0x5734927) (.leaf 0x14d647d8fff3fcca682380084))
      (.leaf 0x2e5da896a0d)) (.fork (.leaf 0x1a63422d031) (.leaf
      (words [0x1103040b7028c085, 0xa4926e012f04941, 0x8a11f63fe4f582c8, 0x49ce1a9064b17c04,
      0xa8228a]))))) (.fork (.fork (.fork (.fork (.leaf 0xb976e5b) (.leaf 0x165f2c7c084))
      (.leaf 0x28b76a9da6b)) (.fork (.leaf 0x5ec4f41) (.leaf 0x4e0c087))) (.fork (.fork (.fork
      (.leaf 0xadecb09) (.leaf 0x9d252293d88085)) (.leaf 0x6a49a8869f90313578bf6)) (.fork
      (.leaf 0x17b54de52f1) (.leaf 0x135b423908c40090002974a49)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3294ca1) (.leaf 0x68640b7)) (.leaf 0x29ff53b54db)) (.fork (.fork
      (.leaf 0x9cbcc51) (.leaf 0x28a09ce14f05375228436d09f42590204008ff23d8cf563d30f4429208e1))
      (.leaf 0xb9450de43710cf))) (.fork (.fork (.fork (.leaf 0x26948c9) (.leaf 0x274837e4dbd))
      (.leaf 0x2ceba2c689d)) (.fork (.leaf 0x16354255013) (.leaf
      (words [0x2f0494111028c085, 0x8bad2c30a4f05341, 0xd08e0e37e8d4431a, 0xe47dd0204008f633,
      0x66456e94d653092f, 0xa7e1a9c63e9]))))) (.fork (.fork (.fork (.fork (.leaf 0x9cde735)
      (.leaf 0x594c085)) (.leaf 0x25f3652d8f1)) (.fork (.leaf 0xae14e01) (.leaf 0xb97508f26d49a3)))
      (.fork (.fork (.fork (.leaf 0x16612c74a77) (.leaf 0x47dcd0f315c142))
      (.leaf 0x7aa9ea07a58ee9)) (.fork (.leaf 0x2a05487520b)
      (.leaf 0x485120a47e8e81293c14304440a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e4538d) (.leaf 0x15d553c14c34e811f6423cdba2c80b0c26d8099)) (.leaf 0x596d645))
      (.fork (.fork (.leaf 0x15bd3544d47) (.leaf 0x230c085)) (.leaf 0x2e519d5674b434908f))) (.fork
      (.fork (.fork (.leaf 0x9ce49b9) (.leaf
      (words [0xe82f20b1d267c926, 0x501d3ffcf703d58b, 0xed12f94ba1229436, 0x45f617ce5f117c25,
      0x920647991a646191, 0xb99dab06a59]))) (.leaf 0xb986e4b)) (.fork (.leaf 0xa7d50a3)
      (.leaf 0xe86292012f049c11103a40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15bb028c099) (.leaf 0x2e673d88f55)) (.leaf 0x91ae461)) (.fork (.leaf 0xa7fcf4f)
      (.leaf 0x13963dc0bdb2e9ca70297ca2b))) (.fork (.fork (.fork (.leaf 0x13052ff4bc7)
      (.leaf 0x5ed921547d8ff2319cb1e)) (.leaf 0xae42b86adf12112c1899e)) (.fork
      (.leaf 0x28934ded369) (.leaf 0xa2c56673d74dfa3740dbc3510d0f))))))

/-- A part of `db7_16`. -/
def db7_16_209 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f00bba) (.leaf 0x80cc143))
      (.leaf 0x1ab7544d46d)) (.fork (.fork (.leaf 0x1a613144bf7) (.leaf 0xa7d4125))
      (.leaf 0xb99ee5db946b949d727599d5674b9c9108c3d58f4c))) (.fork (.fork (.fork
      (.leaf 0x29f904c4127) (.leaf 0xa8baa2c)) (.leaf 0xa80e897)) (.fork (.leaf 0x4045007) (.leaf
      (words [0x8e2c50a3526b0161, 0xcd233298ca03240c, 0xa04e0a37d8dbc351, 0xb59a96644e810de3,
      0xe60b932b90adf274, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x69dda75)
      (.leaf 0x35148cc)) (.leaf 0x2a255f657ab)) (.fork (.leaf 0x9cbcdb9)
      (.leaf 0x2e5dae5ab949d7272d485508f3d10e87))) (.fork (.fork (.fork (.leaf 0x138f2c7ca63)
      (.leaf 0x436508e3d2cf443a00d0e315cb1b)) (.leaf 0x80a9ec27569bf2)) (.fork
      (.leaf 0x272948551f7) (.leaf
      (words [0x4303340b7028c085, 0xa5d293c9ac26881, 0xff0e873538c562c5, 0x647f1095423901d3,
      0x64e591164258f14d, 0xe9a7469a99025969, 0x8b8a1667ff9bc669, 0x2cf6967a44a])))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x47d51f3) (.leaf 0xb94275b9cfd62e54495024894f7729a09ad))
      (.leaf 0x274f59bd629)) (.fork (.fork (.leaf 0x136d3734d2d) (.leaf
      (words [0x623580a352498084, 0x50c53d8ce0a3824d, 0xa49a904899222434, 0x4ae2ab7c6a71a966,
      0x2e4cb3cace]))) (.leaf 0x85c40e9))) (.fork (.fork (.fork (.leaf 0x1915268491d)
      (.leaf 0xb962e54434cf443a00142)) (.leaf 0xae26b7b)) (.fork (.leaf 0x967d08b)
      (.leaf 0x69d12fe47d8a4804b812504440e903040a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40ac0af) (.leaf 0x405c085)) (.leaf 0x6a4da89)) (.fork (.leaf 0x7ffcef5)
      (.leaf 0x2cf74d6ca622974a35))) (.fork (.fork (.fork (.leaf 0x3d14bad)
      (.leaf 0x163447d8f6337e8dba3488085)) (.leaf 0xb992cfcae510db3830ca4)) (.fork
      (.leaf 0x4c9d307) (.leaf 0xa89a75b59e163c58aca77)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37ecdf7) (.leaf 0x2a23a2f28b6)) (.leaf 0x2e4d53f54f3)) (.fork (.fork
      (.leaf 0xae3cca5) (.leaf 0x9ce67264e1938047ccff23a04d223150a490440085)) (.leaf 0xe05)))
      (.fork (.fork (.fork (.leaf 0x489c9b9) (.leaf 0x489921447d90db4320ff23d8c8e1))
      (.leaf 0x2b7ba85e9fb)) (.fork (.leaf 0x5ecd01f) (.leaf
      (words [0x49230c1430334085, 0x8c682fa0bca2998a, 0x2900237e8dbc328, 0x84bf920b436908b4,
      0x5114eb93a84db135, 0x6e758643963c58a1, 0x9d]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa846a0b) (.leaf 0x24a89282498919)) (.leaf 0x64c591d)) (.fork (.leaf 0x4c1ced7)
      (.leaf 0x2cf759795c056f94ef539546a4c10d583538bf02f98a67297ca4f26d4915))) (.fork (.fork (.fork
      (.leaf 0x6a44b1b) (.leaf 0xc57)) (.leaf 0x3d48f483cf8e813438ba6)) (.fork (.leaf 0xb96d229)
      (.leaf 0x9d6d94064d98fb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x572d5c5)
      (.leaf 0x2c2ca48)) (.leaf 0x2e4f599d65d)) (.fork (.fork (.leaf 0x17a53734d4b)
      (.leaf 0x4228db82384084)) (.leaf 0x2e67b976754485108f3d8c9a4))) (.fork (.fork (.fork
      (.leaf 0xb92c9b3) (.leaf 0xa7fe8a69d0273e3d50b1e26e09b6)) (.leaf 0x59194de4dd920e3cf899f))
      (.fork (.leaf 0xb96d0d3) (.leaf 0x4d893583d10e873748bac26dc143)))) (.fork (.fork (.fork
      (.fork (.leaf 0x191704bc0ad) (.leaf 0x10343584bfc23300b7)) (.leaf 0x9d06725)) (.fork
      (.leaf 0x2cff3ddcf4b) (.leaf 0x164e5399224484cff326d88e1))) (.fork (.fork (.fork
      (.leaf 0x14cd3174bd1) (.leaf 0x121526d8919)) (.leaf 0x9d091f5)) (.fork (.leaf 0x2b7d4e55377)
      (.leaf 0xf6b))))))

/-- A part of `db7_16`. -/
def db7_16_210 : Bank ℕ :=
  .fork db7_16_208 db7_16_209

/-- A part of `db7_16`. -/
def db7_16_211 : Bank ℕ :=
  .fork db7_16_207 db7_16_210

/-- A part of `db7_16`. -/
def db7_16_212 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c3) (.leaf 0xf630264085))
      (.leaf 0x4e7d395)) (.fork (.fork (.leaf 0x5914bdf) (.leaf 0x12274854f42))
      (.leaf 0xb946cffb3d6ce9ae56b8bae0ea2e487121247dcff9))) (.fork (.fork (.fork
      (.leaf 0x1c17058c0c1) (.leaf 0x11f73150bf82fd8bba)) (.leaf 0x2ce79d2e72f)) (.fork
      (.leaf 0x484cff9) (.leaf
      (words [0x142c209b626b09a2, 0xc97324cc5e3150b, 0xd30f443d08dc636f, 0x6425908c3dccf6a3,
      0x21148291fe43210c, 0xca9f8a25273e4871, 0xb956cffb3]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17965e517925e4178e) (.leaf 0xf6337dcd0e)) (.leaf 0x6a1d7b9)) (.fork (.fork
      (.leaf 0x193537d4d55) (.leaf 0xa2c50a24278e80))
      (.leaf 0x2e5db3aa8bba2d289d48a521947dd0c8423c9ab))) (.fork (.fork (.fork (.leaf 0x2c5ca3b)
      (.leaf 0xa7fc9b626908cd)) (.leaf 0x40c10264070a49)) (.fork (.leaf 0x58ad1f3)
      (.leaf 0x3198bdc29dc8c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d7cf5d)
      (.leaf 0xa896a0fa27e8959d490d23808c9a)) (.leaf 0x192759555c9)) (.fork (.fork
      (.leaf 0xf5d37d4d0f) (.leaf 0x9ce10de42810963fc8dce2c349a9)) (.leaf 0x146c51a9466))) (.fork
      (.fork (.fork (.leaf 0x538c9a5) (.leaf 0x571145c4c08a5f2474084)) (.leaf 0x2cf7a8bea05))
      (.fork (.leaf 0x1937431d027)
      (.leaf 0x2a08a7fa9f69ce122848511f64288ff93d10e8131a08c304bc111)))) (.fork (.fork (.fork
      (.fork (.leaf 0xb3fecf9) (.leaf 0x68dc0b6)) (.leaf 0x274b6a85a65)) (.fork (.leaf 0x593cf4b)
      (.leaf 0xb3de75248411fb47d8a77293c9a2))) (.fork (.fork (.fork (.leaf 0xa7e4b09)
      (.leaf 0x2a10a82aa084894b1d050c084)) (.leaf 0x5f217be5ed101d3540be8)) (.fork
      (.leaf 0x5985391) (.leaf 0x9d753aa4ea135d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31a4c67) (.leaf 0x86e4161)) (.leaf 0x28a953d54d1)) (.fork (.fork (.leaf 0x803cc5f)
      (.leaf 0x11f734c8d2328d4085)) (.leaf 0x2e67b976e51b3fcb132c409ab))) (.fork (.fork (.fork
      (.leaf 0x23348c3) (.leaf 0xf723dc0f63)) (.leaf 0x2b8fa306891)) (.fork (.leaf 0x15d540d5013)
      (.leaf 0x247290da30a8b391f62924161053414304bc12504440cd02dc0a30264085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x272c9caa7289c9a724) (.leaf 0x3ba4ba6)) (.leaf 0x6a1d927)) (.fork
      (.leaf 0xa824dd1) (.leaf 0xae2e9f8a7da9f49d4a72c423cf6a3d10f423d04b0c26909a2))) (.fork (.fork
      (.fork (.leaf 0x164b2c2ca77) (.leaf 0x13783fccf63343ca4828d48c3)) (.leaf 0x53694d05318a6c))
      (.fork (.leaf 0xa2ed201) (.leaf 0x1487))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x137c4de93784dd9374) (.leaf 0xf773d609ad)) (.leaf 0x2a17599d63f)) (.fork (.fork
      (.leaf 0x14d7373cd39) (.leaf 0xaded0c93d9cc8f)) (.leaf 0x15165431502))) (.fork (.fork (.fork
      (.leaf 0x7ffc955) (.leaf
      (words [0x503528bba23808c3, 0x8f583d50f443d08d, 0x8490dc4321016400, 0x8a28273848992144,
      0xb962e54b38aa0]))) (.leaf 0xb3dece9)) (.fork (.leaf 0xa275097)
      (.leaf 0x11fb40d0dd03718d502ff0bf928ac922049c0b7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1487035c091) (.leaf 0x2b8f3d88f41)) (.leaf 0x27298096007)) (.fork (.leaf 0xa29cf59)
      (.leaf 0x17a6482d09f40bd02a24648e1))) (.fork (.fork (.fork (.leaf 0x12053194bbb)
      (.leaf 0x11f63ff4ff23a00c662eeca350440084)) (.leaf 0xa3028b6a2b11fb)) (.fork
      (.leaf 0x27494e6535d) (.leaf 0xa861792599d3584814f6205341110264085))))))

/-- A part of `db7_16`. -/
def db7_16_213 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c2cb09) (.leaf 0x6499924648191e))
      (.leaf 0x1a6d534546d)) (.fork (.fork (.leaf 0x190f319cbef)
      (.leaf 0xa2827389cb922848992124280f563d10e81269012f))
      (.leaf 0xb99ee5db946cffb3d6ce99d6e74b9cb9214))) (.fork (.fork (.fork (.leaf 0x273d0514113)
      (.leaf 0xb97ce0a)) (.leaf 0x9d56743)) (.fork (.leaf 0x1397431cfff) (.leaf
      (words [0x66232412f028c085, 0x10023540d322eb4a, 0x6e94c24bf91f7408, 0xc63e97cc5e416645,
      0x1a9]))))) (.fork (.fork (.fork (.fork (.leaf 0x64ed937) (.leaf 0x1389050c084))
      (.leaf 0x2a055edd7a5)) (.fork (.leaf 0x90f4dbd) (.leaf 0xb97675c9cb508f3dc0f63))) (.fork
      (.fork (.fork (.leaf 0x13812c44a5d) (.leaf 0x3d04d0e315cb1d)) (.leaf 0x3630d8235e0d6e))
      (.fork (.leaf 0x1bd347ed1a1) (.leaf
      (words [0x63292414304400b7, 0xe813510d302c50a, 0xe2936548511fb428, 0x25e7565a596138e4,
      0x272e641190])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x43450cf)
      (.leaf 0x58a120b47c0084)) (.leaf 0x273b596d629)) (.fork (.fork (.leaf 0x130735bcd2f)
      (.leaf 0x10df43210c6)) (.leaf 0x53c4143))) (.fork (.fork (.fork (.leaf 0x17bf26ac919)
      (.leaf 0x9cf16584e20ff23a00c512c749b72308124)) (.leaf 0xb956b85)) (.fork (.leaf 0x7b9d0d9)
      (.leaf 0x2a0ea82aa089ce12283740dbc36e8b2026e09b2050c111)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3814159) (.leaf 0x13ab0580084)) (.leaf 0x2b896aa5a81)) (.fork (.leaf 0x3bd4ed7)
      (.leaf 0xb3dd1fb47d8a7726888e0))) (.fork (.fork (.fork (.leaf 0x37fcc97)
      (.leaf 0x2ce8a81a72448511fb47d90a03fc8f633d30f4a36f8dbc3488c662c488c2))
      (.leaf 0xb94aceaae090c737e8c92)) (.fork (.leaf 0x1a634d6d301)
      (.leaf 0x137342340a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3720dc63710dc2) (.leaf 0xb39ab7a9cb921447dd0de428908e42290163fe4f413a1c9b7))
      (.leaf 0x53e54e7)) (.fork (.fork (.leaf 0x2a17324cc6b) (.leaf 0x9d6d4d64228ff229a0085))
      (.leaf
      (words [0xd22c749b626a0111, 0x8f563d50e813808d, 0x3450a240d102a3d8, 0x2484120a481d1fb4,
      0x8979d2273e9cc521, 0x2e5dae2aa18a31a])))) (.fork (.fork (.fork (.leaf 0x423c8e7)
      (.leaf 0xb95272d489921447d90dc4320f633d109a3238412f)) (.leaf 0xa81e9f5)) (.fork
      (.leaf 0x5d9d01f) (.leaf
      (words [0xa726b08c30584111, 0xcf723dc0e873248b, 0xed91f6436901d3fc, 0xc9d7a73a9c99a865,
      0xa26a82a9f6a28288, 0x2e4aadea]))))) (.fork (.fork (.fork (.fork (.leaf 0x29fca7ea9f8a7da9f4)
      (.leaf 0x1a9726dc918)) (.leaf 0x2a1764dd90f)) (.fork (.leaf 0x3d34e87)
      (.leaf 0x2cf79ca521447dd08f3454bad))) (.fork (.fork (.fork (.leaf 0x691cacf)
      (.leaf 0x3a00c57)) (.leaf 0xa8b28c49d70f71)) (.fork (.leaf 0xb3d521d)
      (.leaf 0x64117905d4974856f54c247dd09f423d02a40810023fcca4f02e4085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x14f853d94f453c94f0) (.leaf 0x2ce248991f6423cf40))
      (.leaf 0x2ceb599d657)) (.fork (.fork (.leaf 0x167d3834d45) (.leaf 0x1a8547ccdbb04bc084))
      (.leaf
      (words [0xd03730ca43168a5c, 0xd09f3ff4f633d54d, 0xe2d358483d1f0436, 0x2a24288c9d4a7404,
      0xa00a7ea8baa27689, 0xb992e5da812])))) (.fork (.fork (.fork (.leaf 0xae349a5)
      (.leaf 0x12243d10a35268812f)) (.leaf 0x574946a4c08929)) (.fork (.leaf 0xb3cd0d3) (.leaf
      (words [0x43049c0f502dc099, 0x49b626b092224701, 0x1a0be82f28a7628c, 0x448150314000e813,
      0x64453053744bf921, 0x273a9cba7246439]))))) (.fork (.fork (.fork (.fork (.leaf 0x17c105140a3)
      (.leaf 0x10172f6c084)) (.leaf 0xa846739)) (.fork (.leaf 0x2ce33d7cf49)
      (.leaf 0x2cfeae21ab059bd39743710174018f663d8cd432f64a77239c161))) (.fork (.fork (.fork
      (.leaf 0x13a53264bcb) (.leaf 0x121540d4b122c20918)) (.leaf 0x12143d10b0c269012f)) (.fork
      (.leaf 0x4dfd375) (.leaf 0x599d0ca43110144040ff9))))))

/-- A part of `db7_16`. -/
def db7_16_214 : Bank ℕ :=
  .fork db7_16_212 db7_16_213

/-- A part of `db7_16`. -/
def db7_16_215 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab) (.leaf 0xae))
      (.leaf 0x17c753dd457)) (.fork (.fork (.leaf 0x1793314cbe5) (.leaf 0x1212484120e))
      (.leaf 0xa832a089cf273a4894f59))) (.fork (.fork (.fork (.leaf 0x21ad05640e9)
      (.leaf 0x9d551fb47dca68)) (.leaf 0x2e4d9d2e739)) (.fork (.leaf 0x135f4235001) (.leaf
      (words [0x4d050c12f04940af, 0x4d0f293c8c905841, 0xdf935847dce81358, 0xa593964658f16284,
      0xa2268617cc5e4165, 0x9cb9a9c6981]))))) (.fork (.fork (.fork (.fork (.leaf 0x5f757d9)
      (.leaf 0x58d4085)) (.leaf 0x275d5f95795)) (.fork (.fork (.leaf 0x1aa337ecd61)
      (.leaf 0xa842a08a7f109e3744c6a)) (.leaf 0x2e5da27e74048290dc428108f3fc8f543d249ac))) (.fork
      (.fork (.fork (.leaf 0x4314a49) (.leaf 0x489521442390143fc8f413a04d22315cbc429209b504bc085))
      (.leaf 0x6a1191c5ed12143d10b07)) (.fork (.leaf 0x643d207)
      (.leaf 0x28a09cbd65a5919214404cb112c30a71293c12f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x408501f) (.leaf 0xa7d288c9cfcf523d10f3e)) (.leaf 0x1a8f594d5d5)) (.fork (.fork
      (.leaf 0x4374e0f) (.leaf 0x29fba24922848491f63fc8f412c34b0a)) (.leaf 0x6ab1aaa6aa1aa6)))
      (.fork (.fork (.fork (.leaf 0x593c9ab) (.leaf 0x165858ad4f04e2108f405412f))
      (.leaf 0x2e63a8bea11)) (.fork (.leaf 0x69f5035) (.leaf
      (words [0xcd02dc0a30264085, 0x8c9050c12504440, 0x7dcff23d10ba7292, 0x49c916444dd12144,
      0x29f]))))) (.fork (.fork (.fork (.fork (.leaf 0x298c087) (.leaf 0x2a0d48a51f6))
      (.leaf 0x2a036a2da77)) (.fork (.leaf 0x638cf0d) (.leaf 0xb39c14f))) (.fork (.fork (.fork
      (.leaf 0xb38cb15) (.leaf 0x27493d88f5f2334084)) (.leaf 0x9d027369cb108936f8c56)) (.fork
      (.leaf 0x17cf4e6d2f1) (.leaf 0x53552144058e812e9ca77293c9ac0440099)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x34ecd37) (.leaf 0x645412f)) (.leaf 0x2a2f544d4db)) (.fork
      (.fork (.leaf 0x275b328cc53) (.leaf 0x3fc8f633d1012f))
      (.leaf 0xb99ee5db94675e9ccd21447dcca63290c992eb49b2))) (.fork (.fork (.fork
      (.leaf 0xd8d25448d3) (.leaf 0x2a2c54554d9)) (.leaf 0x2cffa31689d)) (.fork (.leaf 0x592d017)
      (.leaf
      (words [0x2f04440f502dc085, 0x891c230c14d050c1, 0x838ca62998a48248, 0x643790dc3dd8f743,
      0x65a59394fe4db11f, 0x2a176439]))))) (.fork (.fork (.fork (.fork (.leaf 0xa23e88d)
      (.leaf 0x4374ff2)) (.leaf 0x28916475909)) (.fork (.leaf 0xb3fce0f)
      (.leaf 0xb976cfa9d6e7296a71a8f5f6121443750d1427d09540d50022c309b626a8163))) (.fork (.fork
      (.fork (.leaf 0x5edcb13) (.leaf 0xe81343cc57)) (.leaf 0xa7f28949cb0f412c309a4)) (.fork
      (.leaf 0xa89d207) (.leaf 0x29f49ce272e6a5192c59615bd48a121447e8e812c74a77293c9a404bc099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x515d453) (.leaf 0x163f53591f6423cdba28eca2a))
      (.leaf 0x2b8959bd645)) (.fork (.fork (.leaf 0x1633370cd41)
      (.leaf 0x193164b992064797b553d94e851a945c47cd0283560d3a34c0bf02474084))
      (.leaf 0x2e67b9767559ce108f3d8cf41))) (.fork (.fork (.fork (.leaf 0xa2849b9)
      (.leaf 0x6a152294890f442c74a34268812f)) (.leaf 0xa7229a0a5e)) (.fork (.leaf 0x2a1943250a3)
      (.leaf 0x47ed02a3a1cba7292012f049c1110264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x164504c4099) (.leaf 0x1a7704900b6)) (.leaf 0xa27e72f)) (.fork (.leaf 0x3d54f41)
      (.leaf 0x1a976a29a8040c90303580bf8))) (.fork (.fork (.fork (.leaf 0x13653174bc7)
      (.leaf 0x17b648551f63fc8f56)) (.leaf 0xb98ae58b9392232c709b4)) (.fork (.leaf 0x29f54df536d)
      (.leaf 0x2e5f4338f663838e0c37e8df83240bbb))))))

/-- A part of `db7_16`. -/
def db7_16_216 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f74bdb) (.leaf 0x15d64c18935))
      (.leaf 0x273553b54c5)) (.fork (.fork (.leaf 0x6a2cbf9) (.leaf 0x3fc89b7)) (.leaf 0xc9d)))
      (.fork (.fork (.fork (.leaf 0x2b7f053c131) (.leaf 0xa2a564458d50954059010))
      (.leaf 0xa25e893)) (.fork (.leaf 0x14d7427d009)
      (.leaf 0xa82a9f6596964648150a3405cd3234c0d233190bd829c4a63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6a7da9d) (.leaf 0x59f95164eb8f63)) (.leaf 0x5f057b7)) (.fork (.leaf 0x27593824db9)
      (.leaf 0xb97673b9cb508f))) (.fork (.fork (.fork (.leaf 0x14e12c24a69)
      (.leaf 0x9c9121547dcf433d00111)) (.leaf 0x25b2912a2e285e8dd1)) (.fork (.leaf 0x2739488d1f7)
      (.leaf 0x22fb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4855213)
      (.leaf 0x63fd62b423c9ad)) (.leaf 0x28a1596d639)) (.fork (.fork (.leaf 0x4e24d2d)
      (.leaf 0x28c5)) (.leaf 0x10164008ff83a188e1))) (.fork (.fork (.fork (.leaf 0x1a852694929)
      (.leaf 0x2e50b3de9fba2d92253dccdc631789b6)) (.leaf 0xae4eb85)) (.fork (.leaf 0x9cd508d)
      (.leaf 0x58f14d548511fa47d909d3fccdbc34c0a49050c1110304085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x12ff02dc085) (.leaf 0x34cc084)) (.leaf 0x2cf76ac5a8b)) (.fork (.leaf 0x9cbcf49)
      (.leaf 0x191b4ded3044c08a5f))) (.fork (.fork (.fork (.leaf 0x4054bdf)
      (.leaf 0x4d093383ffcd31)) (.leaf 0xf703d98f5c)) (.fork (.leaf 0x20354e3d325)
      (.leaf 0xa770264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b54ed3)
      (.leaf 0xa8bea03539d1fa43749ad)) (.leaf 0x2e6554554f7)) (.fork (.fork (.leaf 0xb92cc91)
      (.leaf
      (words [0xa3288a48050c085, 0x91f34254ff23a04e, 0xcbd9365f697d05ea, 0xcb3ee8b6a2a28929,
      0xb3facf]))) (.leaf 0x3d58f543a18bac))) (.fork (.fork (.fork (.leaf 0x4dd49a5)
      (.leaf 0x47d8ff326dc8e1)) (.leaf 0x2b8fa8be9fb)) (.fork (.leaf 0x17d3432d01d) (.leaf
      (words [0x2f04940f502dc099, 0xb202c78b0a230c1, 0x1a0c542fe8bf22fa, 0x74288f633d10e813,
      0x3944db13584bf91f, 0x17cc5309]))))) (.fork (.fork (.fork (.fork (.leaf 0xae06b7f)
      (.leaf 0x29ff806dbf2)) (.leaf 0x2cf56505927)) (.fork (.leaf 0x4e44f59)
      (.leaf 0xb3dd20b29d8111))) (.fork (.fork (.fork (.leaf 0x25c12c24ae1) (.leaf 0x179c47ec085))
      (.leaf 0x4e293804dd8fff34b0bc4)) (.fork (.leaf 0x53a5381) (.leaf 0x5e4979047c491905340a3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x58fd63d) (.leaf 0x29c4084))
      (.leaf 0x2e6559fd659)) (.fork (.fork (.leaf 0x5f14d4d) (.leaf 0x12ef))
      (.leaf 0x2e5da7fa9f448a122548410a14228e812eb412f))) (.fork (.fork (.fork (.leaf 0xbc7298ca31)
      (.leaf 0xa7fd2153d548c2)) (.leaf 0x59594ee4e1921e3d389ab)) (.fork (.leaf 0x4db5205)
      (.leaf 0x164547c50a23fe4110)))) (.fork (.fork (.fork (.fork (.leaf 0x1a4b03fc0b7) (.leaf
      (words [0x353cfcb1b2380084, 0x97b05e994f94ded0, 0xa89a9c6a51a9264b, 0x1b3dea0fa23a7266,
      0x2e5]))) (.leaf 0x2b7b9d0e72d)) (.fork (.leaf 0x2e553d9cf55) (.leaf 0x10dd3288ca0))) (.fork
      (.fork (.fork (.leaf 0x15113284bcf) (.leaf 0x4854085))
      (.leaf 0xb99ee5db946ce9ae56b8bae0ea2fa822896a23e75447d90a24279098)) (.fork (.leaf 0x4e25383)
      (.leaf 0x43210c4324414d))))))

/-- A part of `db7_16`. -/
def db7_16_217 : Bank ℕ :=
  .fork db7_16_215 db7_16_216

/-- A part of `db7_16`. -/
def db7_16_218 : Bank ℕ :=
  .fork db7_16_214 db7_16_217

/-- A part of `db7_16`. -/
def db7_16_219 : Bank ℕ :=
  .fork db7_16_211 db7_16_218

/-- A part of `db7_16`. -/
def db7_16_220 : Bank ℕ :=
  .fork db7_16_204 db7_16_219

/-- A part of `db7_16`. -/
def db7_16_221 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x3d98c8e2eb41430264085))
      (.leaf 0x2cf54e8537f)) (.fork (.fork (.leaf 0x579cbdd) (.leaf 0x48551f6434ce80))
      (.leaf 0xb976e51b3d6ce9ae2eb83a8928bba24288c4871214484920a))) (.fork (.fork (.fork
      (.leaf 0x1a8b04ec0b9) (.leaf 0x40d10254080a48)) (.leaf 0x2b8b9d4e72d)) (.fork
      (.leaf 0x2e673dccf59) (.leaf 0x59f566f599d0173ddcf663820a77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x595d655) (.leaf 0x2a1148951f6)) (.leaf 0x640d79b)) (.fork (.fork
      (.leaf 0x17e3382cd4d) (.leaf 0xae528a29ca91f64274e80382cdd128d091d))
      (.leaf 0xb975229423cb1d268c8c9))) (.fork (.fork (.fork (.leaf 0x31aca31) (.leaf 0xa7fcd23))
      (.leaf 0x59994fe4e58f5e)) (.fork (.leaf 0x1469)
      (.leaf 0x121447c4f4c3a18dd22c3014304bc113))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d10f423d00f3e) (.leaf 0xa7f964f58fd0a1)) (.leaf 0x17a558f55bb)) (.fork (.fork
      (.leaf 0x329cc93) (.leaf 0x2898a259097)) (.leaf 0xd3a34e0d36))) (.fork (.fork (.fork
      (.leaf 0x4e3c9b9) (.leaf 0x11f647c50dd3d88dd23730d0e)) (.leaf 0xa826a05)) (.fork
      (.leaf 0x18fb422d027) (.leaf 0x9ce272e6a41a8663e57c04234a4926e09ac04bc0a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0xae4eb91) (.leaf 0xd6e2ae4a34)) (.leaf 0x218b6a0da3d)) (.fork
      (.leaf 0x5374f43) (.leaf 0xb3deb8a9d4e738482d1fa431509d36fcb0c2690111))) (.fork (.fork (.fork
      (.leaf 0x9cecb1b) (.leaf 0x11f647c90dc431d08b404ca492334084))
      (.leaf 0x53d14ea538100934e0bd0)) (.fork (.leaf 0x58ad35b)
      (.leaf 0x17cf47dcf6304440a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ff0bfa2fe0bf6) (.leaf 0x967c113)) (.leaf 0x273f53dd4c5)) (.fork (.fork
      (.leaf 0x1aa7325cbf7) (.leaf 0x2a089d0273648a121147dd08a42250313d58e81348c085))
      (.leaf 0x2e67b976e51b3fcf633d30b132c409ab))) (.fork (.fork (.fork (.leaf 0x2cfb058c13b)
      (.leaf 0x11f647c91f0)) (.leaf 0x2b7ba2ce893)) (.fork (.leaf 0x53dd00b) (.leaf
      (words [0x1c2334143028c085, 0x8d152fa0bca28ec9, 0xbf920b4081002374, 0x856e94d64ea136c4,
      0x1ab0643967]))))) (.fork (.fork (.fork (.fork (.leaf 0x6fa5be7) (.leaf 0x11f336fcd22))
      (.leaf 0x2cfd5f857b7)) (.fork (.leaf 0x28b337ecdc5)
      (.leaf 0xb976cf5b3cab8aae2191c434502a40a101d3568c9a2fe4bf2))) (.fork (.fork (.fork
      (.leaf 0x53f4a67) (.leaf 0x47dd08e3d28f403a00dd0315cb1b)) (.leaf 0x3190c5a3140bad28a88c2))
      (.fork (.leaf 0x9d751f7) (.leaf 0x146f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4bc52ef) (.leaf 0xb3ee73348711f7)) (.leaf 0x29f7591d63d)) (.fork (.fork
      (.leaf 0x13a53804d33) (.leaf 0x1a946a29a8040c90303580bf8)) (.leaf 0x490110))) (.fork (.fork
      (.fork (.leaf 0x1a9726dc92d) (.leaf 0x2cf748909b7)) (.leaf 0xb956ced)) (.fork
      (.leaf 0x2749432d08d) (.leaf 0x4814c68314c127)))) (.fork (.fork (.fork (.fork
      (.leaf 0x136d0494085) (.leaf 0x165d2c84084)) (.leaf 0x2e616ac5a93)) (.fork (.leaf 0x9d0cf5f)
      (.leaf 0xb3dea2c405cd2829dc8e0))) (.fork (.fork (.fork (.leaf 0x425cc5f)
      (.leaf 0x11fb47d8ff23d8c085)) (.leaf 0x544950853f8a68)) (.fork (.leaf 0x272f4e15359)
      (.leaf 0x2a23a31675b599d64358ad4fd4db13584828f663d8ca7129241610494111))))))

/-- A part of `db7_16`. -/
def db7_16_222 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca35)
      (.leaf 0x10de43290a2428109e425908c40d1016)) (.leaf 0x191b5395461)) (.fork (.fork
      (.leaf 0x5ec4be5) (.leaf 0x47d908e36f8111))
      (.leaf 0x2e67b976e51b3d6ce9ae0aa2fa7fa9f4a2ea896a23120b43790d4))) (.fork (.fork (.fork
      (.leaf 0x247305340ff) (.leaf 0x2a029cc8f4b2c489a9)) (.leaf 0x2e5d9d3e739)) (.fork
      (.leaf 0x13714285003) (.leaf
      (words [0x3124888c904bc099, 0xd5034c8bfa293ca, 0x84920b4058dd036f, 0x58f136c4d612144,
      0xa7da7265e9179]))))) (.fork (.fork (.fork (.fork (.leaf 0x1912644190e643190a)
      (.leaf 0xa8b51f6)) (.leaf 0x28a55f0579b)) (.fork (.fork (.leaf 0x1bcb36fcd6f) (.leaf 0x1000))
      (.leaf 0xb976cf6b38ab8e4dd108f3fccf713d24ca03158bc1))) (.fork (.fork (.fork (.leaf 0x4ba4a5f)
      (.leaf 0xb38d21c)) (.leaf 0x6a399265ef921e3d38b13)) (.fork (.leaf 0x64b5225)
      (.leaf 0xa28272f596964648511f3404cf482c30a71293c12f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x423d089) (.leaf 0x1a966a31a8240d10323588bfa)) (.leaf 0x1ab359fd5d5)) (.fork (.fork
      (.leaf 0x11f736ecd29) (.leaf 0x2cf2a8469faa7e28bba29a8a0a24288c3fc8f443cf8e803488085))
      (.leaf 0x9d7a75c9d6a758))) (.fork (.fork (.fork (.leaf 0x2474913) (.leaf
      (words [0xda2f3cb102688084, 0x8c8e3178bfa2fe0b, 0xd10e023718d62350, 0x8423d0344044f483,
      0x21c484920743490c, 0xa54e2519d3844d89, 0x699967159714ec53, 0x189d6e74f9cb5a96,
      0xab94ae2ab86ae12a, 0xb3daceaae5]))) (.leaf 0xb3b6b89)) (.fork (.leaf 0x1aa3432d031) (.leaf
      (words [0xe1050c1250444099, 0x8c54293c9ac26908, 0xa8ff93d8cf44315, 0x448a121447e91f74,
      0x2724591137]))))) (.fork (.fork (.fork (.fork (.leaf 0x30e40f5) (.leaf 0x137d2c24085))
      (.leaf 0x2a1f6a9da75)) (.fork (.leaf 0x64b4f55) (.leaf 0xa81a89e9cd8f4b))) (.fork (.fork
      (.fork (.leaf 0xb964b1d) (.leaf 0x29f4a2312283d60f563d48f443cf8b2026e0110))
      (.leaf 0xa2a289ea2510953720c60)) (.fork (.leaf 0x19094d952fb)
      (.leaf 0xa6224a40a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf 0xee83b98ee4)) (.leaf 0x53c54e3)) (.fork (.fork (.leaf 0x28b3324cc5d)
      (.leaf 0x122947dcff22380143)) (.leaf 0x2e67b976e51b3fcb10))) (.fork (.fork (.fork
      (.leaf 0x3d0c9a3) (.leaf 0x2e55b3aeb819d251f6423908c36f0c54)) (.leaf 0x2e55a2f68a7)) (.fork
      (.leaf 0x597d017) (.leaf 0x59ecca42f70bc8298c8c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa27e89d) (.leaf 0x17a704900a2)) (.leaf 0x29fb645590d)) (.fork (.leaf 0xb98ce0b)
      (.leaf 0x2e5d9d6e72948510dd427d0354058e87328cb102c30a4f))) (.fork (.fork (.fork
      (.leaf 0x18f7) (.leaf 0x4e64c8e3230bc9)) (.leaf 0xa8328a49cf0f532c709b4)) (.fork
      (.leaf 0xae05215) (.leaf 0x121447ece8104440a30264085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14c653114c253014be) (.leaf 0x11f6423cb2028a89b6)) (.leaf 0x2b8f59e564d)) (.fork
      (.fork (.leaf 0x5914d47) (.leaf 0x17b747cd0283560bf02c4091d2330084))
      (.leaf 0x2e67b9767549cdd22548711f0423cf633d38f4c314cb1a2c589b2))) (.fork (.fork (.fork
      (.leaf 0xa8049a9) (.leaf 0x4d691f74274e802924084)) (.leaf 0x40410063ff0ff23a008e1)) (.fork
      (.leaf 0xae050cb) (.leaf
      (words [0x522f28a6226dc085, 0x8f443d08dba3510c, 0x23108a4008f633d5, 0xb9ca14fe4e213584,
      0xae02b7cadea74]))))) (.fork (.fork (.fork (.fork (.leaf 0x1671056409b)
      (.leaf 0x2cff3d88f4b)) (.leaf 0xa7d672d)) (.fork (.leaf 0x2b833d7cf45) (.leaf 0xd443508d0f)))
      (.fork (.fork (.fork (.leaf 0x4dd4bcb) (.leaf 0x2e55ae21215)) (.leaf
      (words [0x14574946a4c080b7, 0x9a3c68c9a286879a, 0x9b9a646969a50691, 0x6a59a8c6a09a786,
      0x1ab46aa9aa]))) (.fork (.leaf 0x2a074e15371) (.leaf 0xf6637f8c9b))))))

/-- A part of `db7_16`. -/
def db7_16_223 : Bank ℕ :=
  .fork db7_16_221 db7_16_222

/-- A part of `db7_16`. -/
def db7_16_224 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927) (.leaf
      (words [0x8136e81610494085, 0xd0c44050ff93d98e, 0x3454c34e6d35a47d, 0x9a2b674f9d2d4ff5,
      0x2a1]))) (.leaf 0x596d4f3)) (.fork (.fork (.leaf 0x1667323cbdb)
      (.leaf 0x432cffd3fc8dbe2e9c9b72688085)) (.leaf 0xa7fe7349cca72e))) (.fork (.fork (.fork
      (.leaf 0x1eaf049c0d7) (.leaf 0x4d6cbbb24648c2)) (.leaf 0x2cf59d4e72f)) (.fork
      (.leaf 0x12f940a5003) (.leaf 0x7a59d2e3154a49)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ecd7b1) (.leaf 0x26c89a826788e023308c2)) (.leaf 0x272b5ed5795)) (.fork (.fork
      (.leaf 0x1a6536f4d63) (.leaf
      (words [0x4137e8df82c30a49, 0x90c74070f673d30f, 0x4797be5eb11fb47d, 0x1a2a6896a24a8906,
      0xb94aa04a7ea8b]))) (.leaf 0xb975229423c9a0))) (.fork (.fork (.fork (.leaf 0x3d64b1f)
      (.leaf 0xa7fcdbd34b4d0f)) (.leaf 0x51a94605158a69)) (.fork (.leaf 0x5965227)
      (.leaf 0x596964e4df9374485100a3fccf562c30a5d26b08e1050c12f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3fe0ff2) (.leaf 0x2ceea2da8a7a2628953fe4f633830e022f049ad))
      (.leaf 0x1a6558b55d3)) (.fork (.fork (.leaf 0x405cd45)
      (.leaf 0xb3f28934860f623d58b1c2c40b0d)) (.leaf 0x590964058f963c))) (.fork (.fork (.fork
      (.leaf 0x14fb) (.leaf 0x6a61a8e6a110323590bfc)) (.leaf 0x2e53a85ea11)) (.fork
      (.leaf 0x690502f) (.leaf
      (words [0xb8247012f04440a3, 0x8f582eb4b2029249, 0x7d90c84279034405, 0x8489921c48512124,
      0x9f66a41a865f0122, 0x2a08a7fa]))))) (.fork (.fork (.fork (.fork (.leaf 0xb96ee57)
      (.leaf 0x29fd48451f6)) (.leaf 0x289d6a35a71)) (.fork (.leaf 0x5d94ef5)
      (.leaf 0x53b94ec53a14e6))) (.fork (.fork (.fork (.leaf 0x2c44b07) (.leaf 0xb962e4d48a4b1c))
      (.leaf 0x6a49a8869f902f3578bf6)) (.fork (.leaf 0x17b34ded2ef) (.leaf
      (words [0x2c3258bce29dca66, 0xd623510d4034c0d, 0x830e0837e0df436f, 0x34be501b3d98f633,
      0x7d75e997a459ed45, 0xa315]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x326cc97) (.leaf 0x7b9c161)) (.leaf 0x29f953954db)) (.fork (.fork (.leaf 0x9ca4c53)
      (.leaf
      (words [0x1329208e10580085, 0xcc5d2ff0bf02f98b, 0x584d583538d33343, 0x33d30f4436f8db83,
      0x9640810023fc8f6, 0x7d63e53754d64e35, 0x9cda72c64c167a59, 0x2738])))
      (.leaf 0xb99ee5db946cff9cca72e3a1cb10))) (.fork (.fork (.fork (.leaf 0x25248c9)
      (.leaf 0x2b97a8b29f9)) (.leaf 0x2ce5a2b6899)) (.fork (.leaf 0x162d423d015) (.leaf
      (words [0x2f04940f5028c099, 0x9a224708c3050c1, 0x4c8ca32f78a4826b, 0x63a00df636f0d503,
      0x20a47c91f043790c, 0x5136c4d612fe4899, 0x5991658530939a4e, 0x179d2d9355f497cc,
      0x2ce2ae3aa]))))) (.fork (.fork (.fork (.fork (.leaf 0x9cd6731) (.leaf 0x16704e80f67))
      (.leaf 0x230364c58d9)) (.fork (.leaf 0xadecdf7) (.leaf 0x2e5dae2d08f3a1c9b2))) (.fork (.fork
      (.fork (.leaf 0x16592c6ca77) (.leaf 0x47dcd0f315ca340508085))
      (.leaf 0x6f71bd26f20ed32a60930)) (.fork (.leaf 0x2a014865205)
      (.leaf 0x5e9d5bd4dbd2f14814c6a2f7cbdc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13904e3938c4e29388) (.leaf 0x47dc9ad)) (.leaf 0x593d649)) (.fork (.fork
      (.leaf 0x15113824d37) (.leaf 0x11f74000085)) (.leaf 0xa88a8ba9d48f6a))) (.fork (.fork (.fork
      (.leaf 0x9cbc9af) (.leaf 0x192f649d91d4be4fff34c0bc8)) (.leaf 0xb956e4f)) (.fork
      (.leaf 0xa7d509d) (.leaf 0xa2851fb4058bad2c80a76293c12f049c099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14f50514091) (.leaf 0x2a09050c124)) (.leaf 0x2b9586fe18b)) (.fork
      (.leaf 0xa7ecf43) (.leaf 0x1a9e6a71204432508940c0ff3239c125))) (.fork (.fork (.fork
      (.leaf 0x12f12f9cbc9) (.leaf 0x2a0fa80a9f8a7d122847d8ff23738c66))
      (.leaf 0xae42b86adf120f2c1899e)) (.fork (.leaf 0x288d4ded365)
      (.leaf 0x274b69d98fa5ea97a7599d6434db1358482920543290a229c412504440a5))))))

/-- A part of `db7_16`. -/
def db7_16_225 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1d) (.leaf 0x974c143))
      (.leaf 0x1a9953d546d)) (.fork (.fork (.leaf 0x6854bfd)
      (.leaf 0x288ea2327409c9d79a4070f563a04db82c30b0629249b8269011002dc0a3))
      (.leaf 0x2e67b976e51b3fecf5b3a674b9cb8f77))) (.fork (.fork (.fork (.leaf 0x28a5051411d)
      (.leaf 0x2a27)) (.leaf 0xa7fe89b)) (.fork (.leaf 0x13af437cfff)
      (.leaf 0x10343584bfc234c0b7)))) (.fork (.fork (.fork (.fork (.leaf 0x69b5a6b)
      (.leaf 0xf5f37ecd0e)) (.leaf 0x2a195f4d7a9)) (.fork (.leaf 0x9c9cdb9)
      (.leaf 0x2e5dae5ab949d7275b9cb5644423cf443a049a2))) (.fork (.fork (.fork
      (.leaf 0x13912c84a5f) (.leaf 0x59e93a03d9cf623234bde230c161)) (.leaf 0x20087a81d386f40c5f))
      (.fork (.leaf 0x272d48551f3)
      (.leaf 0x69e9a74641164258f13594bf91fc4058d463174c542fa0be22998099))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x47d91f447c91f0) (.leaf 0xae127549d054c3489d1f73fccf6729a09ad))
      (.leaf 0x274b59ad62b)) (.fork (.fork (.leaf 0x13653714d2f) (.leaf 0x2cea48710dc4320f63))
      (.leaf 0x6f440c1))) (.fork (.fork (.fork (.leaf 0x5f84913)
      (.leaf 0x4db51f63734d3231a8c682c80143)) (.leaf 0xb996b8f)) (.fork (.leaf 0x8c550cf)
      (.leaf 0x4e249b6)))) (.fork (.fork (.fork (.fork (.leaf 0x400c087) (.leaf 0x25748cc))
      (.leaf 0x6a45a87)) (.fork (.leaf 0x1d5d3d34edf) (.leaf 0x58b55d536e8d623508d0f3158c52)))
      (.fork (.fork (.fork (.leaf 0x3bccbad) (.leaf 0x58d11f63d8cdfa36e8d22230c085))
      (.leaf 0xb98acfaae490d93828ca2)) (.fork (.leaf 0x1aa94e85301)
      (.leaf 0x275b69891f23d7c0a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x37dcdf5)
      (.leaf 0x69b190e5f497cc5e597925e4166456f53944d612f147dca722450912)) (.leaf 0x2cf7545d4ed))
      (.fork (.fork (.leaf 0xae0cc93) (.leaf 0xa244b0c2c189a4)) (.leaf 0xb99ee5db94673247dcf62)))
      (.fork (.fork (.fork (.leaf 0x484c9a5) (.leaf 0x2e5448991f643710c83d148e1))
      (.leaf 0xa8269fd)) (.fork (.leaf 0x17a5427501b) (.leaf
      (words [0x61050c12f04440b7, 0xca4926b092224701, 0x28f773248c542e9, 0x84e2936c4bf91f64,
      0x79059e15ba53593a, 0xd17c25ed97ae5e91, 0xadeaa0aa7fa9f669]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a10a83aa0ca82aa08) (.leaf 0xa314f62)) (.leaf 0x64bd915)) (.fork (.leaf 0x488cf53)
      (.leaf 0xb946cf79ca48e7))) (.fork (.fork (.fork (.leaf 0x6a1cb11) (.leaf 0x289c315c084))
      (.leaf 0x2c70b122c20a49)) (.fork (.leaf 0xb955225) (.leaf 0x64399045e411f0422502f24488e1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x545d513) (.leaf 0x407ca48))
      (.leaf 0x2cff59ed657)) (.fork (.fork (.leaf 0x179536f4d51) (.leaf 0x3fc8084))
      (.leaf 0x2e67b97565848511f6423cf633d08dba348c9b426a09a404ec131))) (.fork (.fork (.fork
      (.leaf 0xb3d49af) (.leaf 0x139447c10893d70dfa37e0d432f38a6605801240444085))
      (.leaf 0x58e14d04da1200)) (.fork (.leaf 0xb9450cb)
      (.leaf 0x2ce6adea72e48511f743790a2423908a40a90163fe4f413a1c9b7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18ed041c0af) (.leaf 0xa7fa72e47e8f4d)) (.leaf 0x9cbe72d)) (.fork
      (.leaf 0x2cf73dccf49) (.leaf 0x595964e537137e489121c405cf582c409b62384087))) (.fork (.fork
      (.fork (.leaf 0x14672fdcbcf) (.leaf 0x4854e8024648e0)) (.leaf 0x5730a75)) (.fork
      (.leaf 0x4e2537b) (.leaf 0x1aa959c55d53d9cd0f))))))

/-- A part of `db7_16`. -/
def db7_16_226 : Bank ℕ :=
  .fork db7_16_224 db7_16_225

/-- A part of `db7_16`. -/
def db7_16_227 : Bank ℕ :=
  .fork db7_16_223 db7_16_226

/-- A part of `db7_16`. -/
def db7_16_228 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53c14d) (.leaf 0x2eb41430264085))
      (.leaf 0x2e5f4ea538f)) (.fork (.fork (.leaf 0x1643319cbdf) (.leaf 0x4854f623d08a35))
      (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2eb83a8be8b4))) (.fork (.fork (.fork
      (.leaf 0x1bdb049c0c1) (.leaf 0x166743290c44040ff2)) (.leaf 0x9ce6733)) (.fork
      (.leaf 0x11ff425cff9) (.leaf 0x29f8a2427283d10f422c209a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59ed679) (.leaf 0x272d485120e427cff2)) (.leaf 0x6a0d7ad)) (.fork (.fork
      (.leaf 0x6454d59) (.leaf 0xa2c673e428909e3a00142)) (.leaf 0xa29d38f4d91362))) (.fork (.fork
      (.fork (.leaf 0xd8d2ae4a3b) (.leaf 0x29ff9d0273a9cad0893158c50))
      (.leaf 0x3578d543528d223438a35)) (.fork (.leaf 0x53d5225)
      (.leaf 0x9cb94ca48511fb3a04d4434c0b0c29dca49050c11002dc0a3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d5cf55) (.leaf 0x51b146a298c929)) (.leaf 0x191d592d5c9)) (.fork (.fork
      (.leaf 0x371cd15) (.leaf
      (words [0x413830ca42c28085, 0x10884008ff23d7cf, 0x3091f64369096423, 0xcae529faa2d962a5,
      0xb992cf]))) (.leaf 0x4e913a24e8139e))) (.fork (.fork (.fork (.leaf 0x537499f)
      (.leaf 0x47d91f2428908b3fccf62)) (.leaf 0x2cf9a8be9ff)) (.fork (.leaf 0x64a5027)
      (.leaf 0x1093317c0c1)))) (.fork (.fork (.fork (.fork (.leaf 0xb3d6cf3) (.leaf 0x584c084))
      (.leaf 0x27416a5da65)) (.fork (.leaf 0x5914f41) (.leaf 0x2a10a2a27403d60f562c809b8))) (.fork
      (.fork (.fork (.leaf 0x28ab) (.leaf
      (words [0x728d09a12474143, 0x8f623d60f533740b, 0x28d03240c10273fc, 0x757554f851a91f64,
      0xe58ae5ab9464757b, 0xb96a]))) (.leaf 0x5f197bc5ec901b3538be6)) (.fork (.leaf 0x596538b)
      (.leaf 0x190f428102a24748e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31a8c683198c64) (.leaf 0x8c2c14d)) (.leaf 0x289553854d1)) (.fork (.fork
      (.leaf 0x7ac4c6b) (.leaf 0xff23d8cf573a04143)) (.leaf 0x27409cfa7383d649b826c8111))) (.fork
      (.fork (.fork (.leaf 0x29248e1) (.leaf 0x2a2c382cdd3)) (.leaf 0x2b8ba2ee895)) (.fork
      (.leaf 0x15c54095011) (.leaf
      (words [0x2f04440cd028c099, 0xa49247014d050c1, 0xdb13584bf91f62eb, 0xc4ea13944e293764,
      0xa8664397a459e163, 0xfa9f691ca30a6ac1, 0xb3dab90a85ea0aa7, 0x2e60]))))) (.fork (.fork (.fork
      (.fork (.leaf 0x24669192462918245e) (.leaf 0x2f2cba6)) (.leaf 0x69f591b)) (.fork
      (.leaf 0xa7fcdd3) (.leaf 0xb97672747dd08f))) (.fork (.fork (.fork (.leaf 0x16492c24a73)
      (.leaf 0x11f74278d0f315ca48)) (.leaf 0x4db93644d68a5e)) (.fork (.leaf 0x28a948a51fd)
      (.leaf 0xd6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4dbd36d)
      (.leaf 0x120647dd08936f09ad)) (.leaf 0x2a0f597d641)) (.fork (.fork (.leaf 0x14cb370cd37)
      (.leaf 0x4324d0e323c8cc)) (.leaf 0xe0e37e8d2328e88d2))) (.fork (.fork (.fork
      (.leaf 0x251493b) (.leaf 0xb3dc9a3)) (.leaf 0xb3e6ce3)) (.fork (.leaf 0xa24d097)
      (.leaf 0xa8228a04850f5731489ac238412f)))) (.fork (.fork (.fork (.fork (.leaf 0x13ab058c087)
      (.leaf 0xf62382cd0e)) (.leaf 0x29ff6fcdbe1)) (.fork (.leaf 0xa284f53)
      (.leaf 0x150347dd0172e9ca77))) (.fork (.fork (.fork (.leaf 0x11f13144bbb)
      (.leaf 0x219a8619a513564bed2c54ae22b10a35)) (.leaf 0x9d727529d211f3)) (.fork
      (.leaf 0x273d4e4535f) (.leaf 0x43290c93d8814d))))))

/-- A part of `db7_16`. -/
def db7_16_229 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c30b0a2c20b06) (.leaf 0x194e651193a))
      (.leaf 0x193553f545d)) (.fork (.fork (.leaf 0x18ef311cbed) (.leaf 0x9d7274f47d91f3))
      (.leaf 0xb99ee5db946cffb3d6ce9ae55205))) (.fork (.fork (.fork (.leaf 0x273304ec113)
      (.leaf 0x1a8726a0927)) (.leaf 0x2e679d7e73d)) (.fork (.leaf 0x4e3d001) (.leaf
      (words [0xd232414303340a3, 0xcd4e2fa0be22c74b, 0x88901e3fccf543a1, 0x6a71a946a497ae4,
      0x2cf6b389ab]))))) (.fork (.fork (.fork (.fork (.leaf 0x64c592f) (.leaf 0x2980a5e2970084))
      (.leaf 0x29fb5ed57a9)) (.fork (.leaf 0x86f4e0f)
      (.leaf 0xb976cffa86289c9cb566e4df9212482908f3da0f583d30c9631489b726b09a1))) (.fork (.fork
      (.fork (.leaf 0x13792c34a63) (.leaf 0x1a946a492284860f583d20e8026e09b5238012e))
      (.leaf 0x6ac19485f80f70)) (.fork (.leaf 0x6a45229)
      (.leaf 0x9cbd79d4dc53594850ffd3a18a71292414304400b7028c099))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x43250c5) (.leaf 0x121b3d109ad)) (.leaf 0x2733593d629)) (.fork (.fork
      (.leaf 0x12f93564d33) (.leaf 0x3d8cba72308084)) (.leaf 0x535c127))) (.fork (.fork (.fork
      (.leaf 0x17b926a4913) (.leaf 0xa81e73d596121c4050e803144b2026dc8c2)) (.leaf 0xb93eb7f))
      (.fork (.leaf 0x7a5d089) (.leaf 0x9b626d08c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x36fc113) (.leaf 0x535c124)) (.leaf 0x2b816a8da83)) (.fork (.leaf 0x6a4cf53)
      (.leaf 0x14f853c12142c80b0c26d89a4238412f))) (.fork (.fork (.fork (.leaf 0x36e4c51)
      (.leaf 0x272f47d8f63)) (.leaf 0xb94aceaae090c537e8c92)) (.fork (.leaf 0x192d4e452fb)
      (.leaf 0x4dcd0a2425c0a30264085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36fcdb9) (.leaf 0x69b11fb4074ff3)) (.leaf 0x2b97544d4e5)) (.fork (.fork
      (.leaf 0xa824c67) (.leaf 0x11f73fc8143))
      (.leaf 0xb99ee5db9468a49ce273059611f74224f573a048c9))) (.fork (.fork (.fork
      (.leaf 0x102924848e7) (.leaf 0xb954f493d10f42)) (.leaf 0xa3068b7)) (.fork (.leaf 0x40d5021)
      (.leaf 0xb982e4a9d6e74b9cb967858f14c147dd0ca431108e42210144040ff931449b6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x28c6a3128c2a3028be) (.leaf 0x103124608e0)) (.leaf 0x2a0964bd90f))
      (.fork (.leaf 0x4234e87) (.leaf 0x17c74e3d2e8))) (.fork (.fork (.fork (.leaf 0x1933)
      (.leaf 0x4000e80315c8e0)) (.leaf 0xa87a8b69d38f69)) (.fork (.leaf 0xb3a521f)
      (.leaf 0x48511f604440a30264085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x53954e3)
      (.leaf 0x11f6423c9b7)) (.leaf 0x2ce35995653)) (.fork (.fork (.leaf 0x16713804d43)
      (.leaf 0x11f336ecbf02474084)) (.leaf 0x2cf0b3baceca88ea05))) (.fork (.fork (.fork
      (.leaf 0xae1499f) (.leaf 0xa2327246a4192848610a040d0f423a04b1f26d48e0))
      (.leaf 0x57294624be891f)) (.fork (.leaf 0xb3a50cb) (.leaf
      (words [0xbc36e89b626b08e1, 0x10003d60f563a04d, 0x85120547f508c405, 0x9cb964453053744,
      0x28a]))))) (.fork (.fork (.fork (.fork (.leaf 0x17a7049c0a5)
      (.leaf 0xa8bd3aa4ea136e4db0085)) (.leaf 0xa826741)) (.fork (.leaf 0x2b8f3dd4f45)
      (.leaf 0x2cfeae2166f594939743710c5405cf663d8cc9629dc9b8239c085))) (.fork (.fork (.fork
      (.leaf 0x139b323cbcb) (.leaf 0x59194c148550063cf8c512c20a6629749a1))
      (.leaf 0x4700ef03620ab825400df)) (.fork (.leaf 0x2a254e85373) (.leaf 0x6aa16670264085))))))

/-- A part of `db7_16`. -/
def db7_16_230 : Bank ℕ :=
  .fork db7_16_228 db7_16_229

/-- A part of `db7_16`. -/
def db7_16_231 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26949a3)
      (.leaf 0x164f4054d3234c0bca2f2009b)) (.leaf 0x17b953a5453)) (.fork (.fork (.leaf 0x5d3cbe9)
      (.leaf 0x400c9b7)) (.leaf 0x2a18a2c27483d88f60))) (.fork (.fork (.fork (.leaf 0x2167044c0e9)
      (.leaf 0x9cfe7389cca72e9ca121447dcff236e8c52)) (.leaf 0x2cff9d76735)) (.fork
      (.leaf 0x135b422cfff) (.leaf
      (words [0xc9058414d04bc0af, 0xcbbb28ac9b626b08, 0xdd0f563a04dba343, 0xc58a10de42810323,
      0x7cc596964e591963, 0xb9a9c6889a1863e5, 0xa7fa9f4a2928a09c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17dc5f697d85f597d4) (.leaf 0x164504bc085)) (.leaf 0x274f5f5d791)) (.fork (.fork
      (.leaf 0x6a44d65) (.leaf 0xa82272f427908d)) (.leaf 0x289b))) (.fork (.fork (.fork
      (.leaf 0x428ca4f) (.leaf 0x484cf442c3012f)) (.leaf 0x69e99125ea920a)) (.fork
      (.leaf 0x5f05229) (.leaf 0x1a7a69d164258f15cc4dbd301))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x408101e407101a) (.leaf 0x121b3d10b2129c49ad)) (.leaf 0x1a8f59555d3)) (.fork (.fork
      (.leaf 0x4324dfb) (.leaf 0xa7ee89247d8f563d04b0d2c288cc)) (.leaf 0x6999a646989a60))) (.fork
      (.fork (.fork (.leaf 0x592c9a3) (.leaf 0x58f935b40590143ffcff23d8c8e104b8084))
      (.leaf 0x2e65a8b6a0f)) (.fork (.leaf 0x69f502f)
      (.leaf 0xa81a9fe9cba7244db135848a121447dd0a04050ff93a04bde293c099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x252c0d7) (.leaf 0x29f948551f6)) (.leaf 0x29fb6a0da7b)) (.fork
      (.leaf 0x5f64f69) (.leaf 0x9ccc113))) (.fork (.fork (.fork (.leaf 0xae5cb0d)
      (.leaf 0x2e5d9d252293d888cc)) (.leaf 0x974a5c896f8c46)) (.fork (.leaf 0x17c74e3d2f1)
      (.leaf 0x17c1407901c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x34c4d2f)
      (.leaf 0x643c127)) (.leaf 0x2a2554354d7)) (.fork (.fork (.leaf 0x274f325cc51)
      (.leaf 0x28a1a2727409cfa73848a11f73fc8f443a04a3426e012f))
      (.leaf 0x2e67b976e51b3fd2143148bad26cc9aa))) (.fork (.fork (.fork (.leaf 0xd6124b48d3)
      (.leaf 0x2a2c5f8d7ab)) (.leaf 0x2cffa31e89b)) (.fork (.leaf 0x5915013) (.leaf
      (words [0xcd02dc0a30264085, 0xc12f049411103d40, 0xd8ce0e247014d050, 0xa535920847dd0de3,
      0x2e5eae398f]))))) (.fork (.fork (.fork (.fork (.leaf 0x9d5674f) (.leaf 0xa3028b6a2b11fa))
      (.leaf 0x2753650d8ff)) (.fork (.leaf 0xb3dce09) (.leaf 0x6a61a8948410352c409a8))) (.fork
      (.fork (.fork (.leaf 0x5eccb0b) (.leaf 0xa2868969cd93864dc936c4d8d21c47d909e404d0023d30e81))
      (.leaf 0xa7f28949cb0f3f2c309a4)) (.fork (.leaf 0x2a11489520b) (.leaf 0x59152142c30099)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4ead3a9)
      (.leaf 0x14d647d908f2f40a7229a0a3b28c49b7)) (.leaf 0x2b7f59ad64d)) (.fork (.fork
      (.leaf 0x162b36ecd43) (.leaf 0xa259a905f0122847ccff23d58b1e2c70a3526a0084))
      (.leaf 0x9cbd08c))) (.fork (.fork (.fork (.leaf 0xa25c9ad) (.leaf 0x9cd54ed53094c0))
      (.leaf 0xb97ee5b)) (.fork (.leaf 0xa8250a3) (.leaf 0x53b90022c4ca7726b0085)))) (.fork (.fork
      (.fork (.fork (.leaf 0x162b044c09b) (.leaf 0x10343590bfc24640b7)) (.leaf 0xa25e737)) (.fork
      (.leaf 0xa89cf77) (.leaf 0xae5ab90ae39ab76a156785934a77))) (.fork (.fork (.fork
      (.leaf 0x135f315cbc7) (.leaf 0xa8229f569b57d859994fe4ea536d489921547d90d24278c6a2c80084))
      (.leaf 0xb3f2cf2b3a121b2c509ac)) (.fork (.leaf 0x28bb4e95367) (.leaf 0x2b8548489a2))))))

/-- A part of `db7_16`. -/
def db7_16_232 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f78bdc2f68bd8) (.leaf 0x18e26360d59))
      (.leaf 0x2735539d4c3)) (.fork (.fork (.leaf 0x69f4bf7) (.leaf
      (words [0x4928d08cc23080b7, 0xdc23580d0e2c68a, 0x28cf673d58f4c3d1, 0x9489921c48491f64,
      0xe64b952b93a84522, 0x2]))) (.leaf 0x2e67b976e51b3fecf5b3a672e))) (.fork (.fork (.fork
      (.leaf 0x514131) (.leaf 0x9d7a7549d251f3)) (.leaf 0xa27688d)) (.fork (.leaf 0x14c5423d00b)
      (.leaf
      (words [0x8e315cc542eb414d, 0x8df837d0dbc3240c, 0x31d08b3ddcf3e37e, 0xadf273447d90ca4,
      0x2e4cae5eb8]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a986a59a946a49a90)
      (.leaf 0x2974085)) (.leaf 0x2b815f457b5)) (.fork (.leaf 0x274b37dcdbf)
      (.leaf 0xb976b969d7272d423c9a2))) (.fork (.fork (.fork (.leaf 0x14dd2c24a67)
      (.leaf 0x4360ff23d88f4b3a00d0e315cb10)) (.leaf 0x6969a506919a3c40c8d5f)) (.fork
      (.leaf 0x273b488d1f1) (.leaf 0xf4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x484d20f)
      (.leaf 0x9cf1a674230a6726d49ad)) (.leaf 0x28a75965633)) (.fork (.fork (.leaf 0x4e0cd2f)
      (.leaf 0x160)) (.leaf 0xb954143))) (.fork (.fork (.fork (.leaf 0x699c92d)
      (.leaf 0xe0d3800df6)) (.leaf 0xae4eb7f)) (.fork (.leaf 0x9c9508f) (.leaf
      (words [0xc102dc0a30264085, 0xa49050c13104440, 0xdb11fa47d8ff936f, 0xea7d1a74643563c4,
      0xa82a9f]))))) (.fork (.fork (.fork (.fork (.leaf 0x48a4145) (.leaf 0x4ebc085))
      (.leaf 0x2cfd6ac5a87)) (.fork (.leaf 0x9c94f45) (.leaf 0x2cf79d68a68))) (.fork (.fork (.fork
      (.leaf 0x4004bcb) (.leaf 0xb3d11f63d8cdbe)) (.leaf 0x3828e0037d8d23)) (.fork
      (.leaf 0x20074d7d329) (.leaf 0x699162a4d601270264085)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x383ce0d) (.leaf 0xb97acfe539cff32c809ad)) (.leaf 0x2e5d54254f9)) (.fork
      (.fork (.leaf 0xb3dcca7) (.leaf
      (words [0x5f2b1095c0584143, 0xd8d93d14e813564c, 0x6da180652d931649, 0x59cbe5f497ba1bc8,
      0xb3eeb9]))) (.leaf
      (words [0xbb2c50b122c18161, 0x90164040f412f1cb, 0x28109e425503440b, 0x65939212482d1fe4,
      0x89ea24e7289c9da8, 0xb99e])))) (.fork (.fork (.fork (.leaf 0x1361)
      (.leaf 0x2cf6a85d2264324f6336f0c682384110)) (.leaf 0x2b91a8be9f5)) (.fork (.leaf 0x5f2501f)
      (.leaf
      (words [0xac248812f0494099, 0x4ca22eb4b20293c9, 0x8a11f73dc8f623a0, 0x14e2136c4d612fe4,
      0x79059e165854494c, 0x6e7389cb994a63e9, 0x2a089d]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xae06b7b) (.leaf 0x1bf24e0d329)) (.leaf 0x64ad921)) (.fork (.leaf 0x4e24f53)
      (.leaf 0x5998a72058c09b))) (.fork (.fork (.fork (.leaf 0x22fd2c54acf)
      (.leaf 0x2a0ea29a73e3d60f562c789b6)) (.leaf 0x4e293804dd8ffd34b0bc4)) (.fork
      (.leaf 0x5375375) (.leaf 0x190463e8bfc2fc8bbb24648c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x58e5633) (.leaf 0x432c8e0)) (.leaf 0x2e5559bd661)) (.fork (.fork (.leaf 0x5edcd4f)
      (.leaf 0x1339)) (.leaf 0xb99ee5db946a10a839214423cc68))) (.fork (.fork (.fork
      (.leaf 0xb97c9b7) (.leaf 0x29ff6f59bd259114903b48d6a2f28a2a268c8c2))
      (.leaf 0x59514ec4e1121c3d309a9)) (.fork (.leaf 0x12eb) (.leaf
      (words [0x28248811002dc099, 0xa72293c9b624b09, 0x4cf433a04d442f7, 0x89c9162847e90924,
      0x29f4a28272]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a23035c0b7)
      (.leaf 0x16713d9cd432974084)) (.leaf 0x2b7b9d2e72b)) (.fork (.leaf 0x2e4f3d8cf59)
      (.leaf 0xae3ab7a9d2d21c434d0173d9ce013508c8e2c44b0629dca4f))) (.fork (.fork (.fork
      (.leaf 0x53c4bd3) (.leaf 0x121526dc085)) (.leaf 0x2a25a2ee74e)) (.fork (.leaf 0x4e3537f)
      (.leaf 0x274b6acdaa137d8dbc28d492d))))))

/-- A part of `db7_16`. -/
def db7_16_233 : Bank ℕ :=
  .fork db7_16_231 db7_16_232

/-- A part of `db7_16`. -/
def db7_16_234 : Bank ℕ :=
  .fork db7_16_230 db7_16_233

/-- A part of `db7_16`. -/
def db7_16_235 : Bank ℕ :=
  .fork db7_16_227 db7_16_234

/-- A part of `db7_16`. -/
def db7_16_236 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x44c111) (.leaf 0x482cf770264085))
      (.leaf 0x2e534e6538f)) (.fork (.fork (.leaf 0x162f314cbdf)
      (.leaf 0x2ceeb3a2a05a27d1f73fc8e80)) (.leaf 0x1099))) (.fork (.fork (.fork
      (.leaf 0x1ab105840b7) (.leaf 0x2b8f3d88f5d3a00c92)) (.leaf 0x2b8f9d6e72d)) (.fork
      (.leaf 0x406cff3) (.leaf
      (words [0xa32f70bda058c099, 0xe0e3830df636f0c, 0x9610ce3fe0f663d6, 0x9d2d67b59bd65e5,
      0xe64b982b96ae52b9, 0xb99a]))))) (.fork (.fork (.fork (.fork (.leaf 0x59a5667)
      (.leaf 0x120647ed1f2)) (.leaf 0x64ad7c3)) (.fork (.fork (.leaf 0x18f936e4d55)
      (.leaf 0x2a06a29a8929cfa72a425908b3d30dc636f0c663144ba7))
      (.leaf 0x2e5da89a8b49d6e7529cc9229433908f3808dfe32589a9))) (.fork (.fork (.fork
      (.leaf 0xd37299ca35) (.leaf 0x29ff3438c5426908cd)) (.leaf 0xb602b00a2)) (.fork
      (.leaf 0x5375215) (.leaf 0x135848511fa3a1811003d40cd02dc0a30264085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d2cf49) (.leaf 0xa820f5726d89b4)) (.leaf 0x17cf599d5bd)) (.fork
      (.fork (.leaf 0xed335bcd15) (.leaf 0x2e5ba286753)) (.leaf 0x121c4869218))) (.fork (.fork
      (.fork (.leaf 0x51ac92d) (.leaf 0x11f643750923fccf62)) (.leaf 0x2ceba85ea07)) (.fork
      (.leaf 0x6455027) (.leaf 0x6a41a8658f162b48511f73fccbc82eb4a49051412f04440cd028c099))))
      (.fork (.fork (.fork (.fork (.leaf 0xb3aece5) (.leaf 0xd6f24cc8cc)) (.leaf 0x272b6a15a65))
      (.fork (.leaf 0x53fcf5f) (.leaf 0x2cf7ae012253d10c9329dca4f26888e7))) (.fork (.fork (.fork
      (.leaf 0xa25cb11) (.leaf 0x193664390a3409c92a24980b6)) (.leaf 0x596965059190133500bd8))
      (.fork (.leaf 0x592d375) (.leaf 0xa8bea22a861a9e5e9163f56f55124db0f5f29c80b9028c085))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x315cc51) (.leaf 0x91cc14d))
      (.leaf 0x2753542d4c7)) (.fork (.fork (.leaf 0x1bef)
      (.leaf 0xa83a9fa486d1f7425cff23d60f563d48f443a04dba343cb1e)) (.leaf 0xf563d50f4c3d28e81)))
      (.fork (.fork (.fork (.leaf 0x2e610584143) (.leaf 0x2a2c328cc6b)) (.leaf 0x2b8da2ee88d))
      (.fork (.leaf 0x15114365007) (.leaf 0xa28288c47d90a23a04bc1230c111)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2010803a00c802a008) (.leaf 0x425ce80)) (.leaf 0x2e615f857c3)) (.fork
      (.leaf 0x28c5383cdc7) (.leaf 0x2e5d423cff3))) (.fork (.fork (.fork (.leaf 0x58a4a71)
      (.leaf 0xa88ea07a7ee8b6a2850d13808c9a)) (.leaf 0x42790944228e81)) (.fork
      (.leaf 0x289748651fd) (.leaf 0x147d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x135e4d7135a4d61356) (.leaf 0x120b2c489ad)) (.leaf 0x2a05593d643)) (.fork (.fork
      (.leaf 0x3504d37) (.leaf 0x10c93830d0e323c8cc)) (.leaf 0x2a06a27a7363d2cb16))) (.fork (.fork
      (.fork (.leaf 0x2544933) (.leaf 0xb3dd22526d0084)) (.leaf 0xb986cf9)) (.fork
      (.leaf 0x27594365089) (.leaf
      (words [0x2f049c0f502bc099, 0x8e862c80a4f26e01, 0xe2137e4dd922847e, 0x2686179059614c14,
      0x8a49ce272e9c99a2, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x13890514085)
      (.leaf 0x2b973d88f41)) (.leaf 0x805dbdf)) (.fork (.leaf 0xa24cf43)
      (.leaf 0xb3dea25a81a8bba2716715969649481d0173d10dd23718c6a31789a2))) (.fork (.fork (.fork
      (.leaf 0x4374ca5) (.leaf 0xa7f51f63ff4ff23a00d62319cbbb0440084)) (.leaf 0x652193e64d091c))
      (.fork (.leaf 0x27354e1535d) (.leaf 0x6ac8f72058c0a5))))))

/-- A part of `db7_16`. -/
def db7_16_237 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67) (.leaf 0x3da0f66))
      (.leaf 0x192553b5463)) (.fork (.fork (.leaf 0x17cf323cbe5) (.leaf 0x1a8464717b43d10b07))
      (.leaf 0xb99ee5db946cf5ae56b8aa2ea8969cb9205))) (.fork (.fork (.fork (.leaf 0x46c111)
      (.leaf 0x593c9a8)) (.leaf 0x2e559d3e741)) (.fork (.leaf 0x4dfcffd) (.leaf
      (words [0x4304bc111028c085, 0x4a4824708c905341, 0x82ce803538d152f0, 0x459393a84db12fe4,
      0xcf6a85d90e59e166, 0x2]))))) (.fork (.fork (.fork (.fork (.leaf 0x19266491922648191e)
      (.leaf 0xa7fa9f448a122647d90a24270ff2)) (.leaf 0x28ad5f3579b)) (.fork (.fork
      (.leaf 0x200f371cd8d) (.leaf 0x1648))
      (.leaf 0xae5ab8ca25a88c487121243290c8423cff93d8cf45314c9ac))) (.fork (.fork (.fork
      (.leaf 0x4da4a63) (.leaf 0x11f73d04d0e315cba6)) (.leaf 0x6a5992e5f192263d58b1d)) (.fork
      (.leaf 0x69f5215) (.leaf 0x405901529d8099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x42890a0427909c) (.leaf 0x29faa24a73c9cc908c4228f443d08f4136e8c522c289a2))
      (.leaf 0x27295915629)) (.fork (.fork (.leaf 0x37e4d29) (.leaf 0x28b09d2673e3d88f452c7c085))
      (.leaf 0x4e84087))) (.fork (.fork (.fork (.leaf 0x5e84919)
      (.leaf 0xa832a0659616444870e812f20a2a26dc142)) (.leaf 0xb3e6b91)) (.fork (.leaf 0x6f6d09f)
      (.leaf 0xa82a73a6a497c248a120547dd0a040a8ff336ecbca293c9b7050c085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x34cc087) (.leaf 0x137504b8085)) (.leaf 0x6a1da85)) (.fork (.leaf 0x69f4f43)
      (.leaf 0x2cfab39921b2c489aa))) (.fork (.fork (.fork (.leaf 0x343cba7)
      (.leaf 0x9cbd1f63d8cbbb)) (.leaf 0xa83aa04a7e909f3740c68)) (.fork (.leaf 0x19214e052f5)
      (.leaf 0xa86aa186a7da7704940b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3594d61) (.leaf 0x1902371cd59)) (.leaf 0x2b8353fd4e5)) (.fork (.fork
      (.leaf 0xa7d4c6b) (.leaf 0x11f73fc8dba050c084)) (.leaf 0xb99ee5db946cff))) (.fork (.fork
      (.fork (.leaf 0x3d649b7) (.leaf 0x6a85a65)) (.leaf 0x2e67a31e8a5)) (.fork
      (.leaf 0x1673434d017)
      (.leaf 0x272669817904db135847dce812fe8bac293c8c9050c12f04940b7028c099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x28b2a2c28aea2b28aa) (.leaf 0x24600b6)) (.leaf 0x2a07647d90f)) (.fork
      (.leaf 0x4044e81) (.leaf 0xb992e5d9d2e72a6aa5228489121d4230f6736f0c9831a8c642ff0bfa2c789b6)))
      (.fork (.fork (.fork (.leaf 0x6494b15)
      (.leaf 0xb3aaa186a09a7c69810d343190c54238f443a00df6315cba626d89a22460160))
      (.leaf 0xa8628b09d20f5d)) (.fork (.leaf 0xae5d213) (.leaf 0x9ce12143a04a49049411102e40a3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x14da53614d653514d2)
      (.leaf 0x27419ce9660597938948a122647d8f773d60f5636ecb2128d49b22384143)) (.leaf 0x5965653))
      (.fork (.fork (.leaf 0x5964d45) (.leaf 0x47cd0292c4091d2330084))
      (.leaf 0x2e67b9767549cf522547dd08f3d8cc5326dc145))) (.fork (.fork (.fork (.leaf 0x26a499f)
      (.leaf 0x4890f4428d49a526888c304bc084)) (.leaf 0x56f94564bb8915)) (.fork (.leaf 0xae3d0df)
      (.leaf 0x4bc11103a40c102dc0a30264085)))) (.fork (.fork (.fork (.fork (.leaf 0x176703a40a5)
      (.leaf 0xa28288c47e90a04230f563d08e81)) (.leaf 0xa80672f)) (.fork (.leaf 0x2b913dc4f3f)
      (.leaf 0xb38a74b59c54fd4e5d0dc405cf6737d8d293238a7729988e7))) (.fork (.fork (.fork
      (.leaf 0x4e24bc7) (.leaf 0x121547d90352c74b1229a0918)) (.leaf 0x100234c8bca2988085)) (.fork
      (.leaf 0x2a0f4e45371) (.leaf 0x1aa8599ce0d351cc8e0264085))))))

/-- A part of `db7_16`. -/
def db7_16_238 : Bank ℕ :=
  .fork db7_16_236 db7_16_237

/-- A part of `db7_16`. -/
def db7_16_239 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944)
      (.leaf 0xa8be75b4ea136c4d6ca63)) (.leaf 0x17a1533d457)) (.fork (.fork (.leaf 0x167b328cbdb)
      (.leaf 0x432d0023fc89b72688085)) (.leaf 0x2e67b976e51b3fecf5b3a6b95ae2e8bba231204))) (.fork
      (.fork (.fork (.leaf 0x2013049c0df) (.leaf 0x4324f633438ba6)) (.leaf 0x2cfd9d6e72f)) (.fork
      (.leaf 0x4c44ffd) (.leaf 0x163447c0c652f1cbbb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f1d7c3) (.leaf 0x2aeca2a)) (.leaf 0x273b5f0d791)) (.fork (.fork (.leaf 0x69fcd5f)
      (.leaf 0xa8228a6a2811f6428ce80)) (.leaf 0x2e65b9769f7a2c2892a24288c9d0120f47c108f3d549b6)))
      (.fork (.fork (.fork (.leaf 0x101329dca4f) (.leaf 0x29ff)) (.leaf 0x69518ec5e10ae3)) (.fork
      (.leaf 0x5eb5213) (.leaf
      (words [0xac238414302dc085, 0xb0c2988a5e293c9, 0xa1cd4e3158bc82c5, 0x94d9108e40c0fff3,
      0x902596964e591162, 0xf9bc669d1a6a6411, 0x967a44a8b8a1667f, 0x2cf6])))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4025007) (.leaf 0x9c9d64f47c0b20293c111))
      (.leaf 0x1a7b58fd5d5)) (.fork (.fork (.leaf 0x4234dbd) (.leaf 0x2b8b9cad1f6))
      (.leaf 0x5f717da5f617d6))) (.fork (.fork (.fork (.leaf 0x577c935)
      (.leaf 0x1014401cfff2974084)) (.leaf 0x2e5da88ea0f)) (.fork (.leaf 0x1a63423d035) (.leaf
      (words [0x1c04bc11103040a3, 0xd302f20a4926e09, 0x8511fa47d8ff336f, 0x6a197c058f14d54,
      0xa291a9]))))) (.fork (.fork (.fork (.fork (.leaf 0xb99ee61) (.leaf 0x27390508111))
      (.leaf 0x28c56ad5a71)) (.fork (.leaf 0x5eecf4b) (.leaf 0x648c0af))) (.fork (.fork (.fork
      (.leaf 0xae24b09) (.leaf 0x1a964e3d2f44ba12263d58b1d)) (.leaf 0x6a51a8a6a010353580bf8))
      (.fork (.leaf 0x17b74e152f1) (.leaf 0x28ad9d2d1fa4248df837d8dbe36f0c8d)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x329cca5) (.leaf 0x750c125)) (.leaf 0x2a0953e54d5))
      (.fork (.fork (.leaf 0x9cdcc57) (.leaf 0x9ce14dc48a109f3fc8f633d58f4c3d10f4229208e1050c084))
      (.leaf 0xb99ee5db946cffae20f673d10e872c309aa2690138))) (.fork (.fork (.fork (.leaf 0x32848c3)
      (.leaf 0x2748323cc57)) (.leaf 0x2cf5a2ee897)) (.fork (.leaf 0x1643428d013)
      (.leaf 0x48211f73fe4dd236f8dbc3158c543148125)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d0673b) (.leaf 0x3244bba)) (.leaf 0x272f64958ff)) (.fork (.leaf 0xae3ce0f)
      (.leaf 0x272c423cb0d))) (.fork (.fork (.fork (.leaf 0x59eca73) (.leaf 0x3d64d0f315c085))
      (.leaf 0x85ea1708598efd)) (.fork (.leaf 0x2a0b488d205)
      (.leaf 0x4df9214482d1fa3a04a77293c1430444099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4e6d395) (.leaf 0x163f4e21214482d08f2f38b132c30a66050c098)) (.leaf 0x5975649))
      (.fork (.fork (.leaf 0x15d5358cd45) (.leaf 0xbd3)) (.leaf 0x2b96ae32b8248512122c309a4)))
      (.fork (.fork (.fork (.leaf 0x2751) (.leaf 0x53d94ec538900a34e8bd2)) (.leaf 0xb98ee4f))
      (.fork (.leaf 0xa8150a1)
      (.leaf 0x272e530521448491fb47dd0c742350133510c6a3150bdc2eb49b604bc099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15e5033409b) (.leaf 0x3dccf62)) (.leaf 0xa236729)) (.fork
      (.leaf 0xa824f55) (.leaf 0x2e55b3ae8c6a2c689247ed0963718c5e))) (.fork (.fork (.fork
      (.leaf 0x4c1cbc7) (.leaf 0x29f448551f63fc8f562308085)) (.leaf 0xae3ab84ade9213)) (.fork
      (.leaf 0x28a54e25363) (.leaf 0x47dd0d23fe0f5d3d60e0d36f0d3234c0c542fe0a63232414f))))))

/-- A part of `db7_16`. -/
def db7_16_240 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f24bc5) (.leaf 0x7ae4131))
      (.leaf 0x272953754c1)) (.fork (.fork (.leaf 0x1a6b316cbf7) (.leaf 0x273847dcff224608e0))
      (.leaf 0xb99ee5d3d78f59))) (.fork (.fork (.fork (.leaf 0x2a0b050c125) (.leaf 0x2ce99d2272f))
      (.leaf 0xa8268a5)) (.fork (.leaf 0x51c5007) (.leaf
      (words [0x2504440cd028c085, 0x4df8292414d04bc1, 0x8f162847dd0133fe, 0x65f09678599165a5,
      0x7589ce9ab06a71a8, 0xb982e4cb3da]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a05a7f)
      (.leaf 0x3d88160)) (.leaf 0x5ee57af)) (.fork (.leaf 0x9cdcdbf)
      (.leaf 0xb3cace8a8be8c5486508f3d309ac))) (.fork (.fork (.fork (.leaf 0x4e94a63)
      (.leaf 0x275b58b8f72315cba70584084)) (.leaf 0xae22b60ace2b10a35)) (.fork
      (.leaf 0x273148651f1) (.leaf 0x69f992c64357c05eb920e482d0a0427902034a4be82c7cb0a050c0a3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x47fd1fb) (.leaf 0x273c9cea73858b521347dc9ad))
      (.leaf 0x275b59fd62f)) (.fork (.fork (.leaf 0x136f374cd33) (.leaf 0x121d3d8c085))
      (.leaf 0xa23412f))) (.fork (.fork (.fork (.leaf 0x191f26ac91d) (.leaf
      (words [0x5f26cc9a42380142, 0xd4434e8bdc2f48a, 0x750164024f4c3d0, 0x64de130248712104,
      0x65457155c056f951, 0xa6b8d64a57bf5979, 0xb3]))) (.leaf 0xae16b7f)) (.fork (.leaf 0x97bd0db)
      (.leaf 0xa82a9f49cea7389c91a86643522647f509d425cf4c3a04a49050c0a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x428c127) (.leaf 0x16592c74084)) (.leaf 0x2ce76a7da8b)) (.fork
      (.leaf 0x20213d04ef1) (.leaf 0x2cf753f520529dc8e0))) (.fork (.fork (.fork
      (.leaf 0xf5f324cbad) (.leaf 0x29f4a2b68a0a2311f643210a03d8cf563708dbf3488c5a))
      (.leaf 0xb99acfeae590df3838ca6)) (.fork (.leaf 0x1bdd4dc5307)
      (.leaf 0x6add66758fcf713d8c0a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x380cdff) (.leaf 0x14e7482cff93d5c9ad)) (.leaf 0x2e51540d4f7)) (.fork (.fork
      (.leaf 0xb38cc8d) (.leaf 0xb3fa8b6a29e8a29cbd1f34254ff23808df83268c90)) (.leaf 0xd3d)))
      (.fork (.fork (.fork (.leaf 0x4c0c92d) (.leaf 0xb95122648511f6436d0c83d8c8e1))
      (.leaf 0x2b85a88e9f7)) (.fork (.leaf 0x5edd01b) (.leaf
      (words [0xf624888c903340b7, 0xd0323d08e812ff0b, 0xe9179048a121447d, 0x8a7fa88c9ce272e5,
      0x2a0]))))) (.fork (.fork (.fork (.fork (.leaf 0x2a1aa862a16a852a12)
      (.leaf 0x59f967459a8085)) (.leaf 0x2b8d6515919)) (.fork (.leaf 0x4cb4ef5)
      (.leaf 0x2cf736e8a35))) (.fork (.fork (.fork (.leaf 0x6a5cb21) (.leaf 0x163458a94c247d8ff3))
      (.leaf 0x3d50f4a3d00e87)) (.fork (.leaf 0xb99d227) (.leaf 0x14f04440a30264085))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x15fc57e95f857d95f4) (.leaf 0xfff2920085))
      (.leaf 0x2e4f59ad661)) (.fork (.fork (.leaf 0x17a9374cd4f) (.leaf 0x4228084))
      (.leaf 0x2e67b975215423cf63))) (.fork (.fork (.fork (.leaf 0xb94c9b9)
      (.leaf 0xb9429ff3d50dbc35b8c572920a3423808cc)) (.leaf 0x59194de4dd920e3cf89a1)) (.fork
      (.leaf 0xb97d0df) (.leaf 0x591137440490024000ffe3a00a4826d89ac)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1929050c0af) (.leaf
      (words [0x202c30a6726d88e0, 0x8dbc3238c5e3150b, 0xfccf733cfcdf6371, 0x64db922548711f73,
      0x8a89ca966158a14f, 0x2e5ab3fecf2ae16]))) (.leaf 0x9ce672d)) (.fork (.leaf 0x2e4d3d74f53)
      (.leaf 0x539ca66))) (.fork (.fork (.fork (.leaf 0x14d7319cbd1) (.leaf 0x4854919))
      (.leaf 0x2b95ae22b7ea245212)) (.fork (.leaf 0x2b8d4e95379)
      (.leaf 0x59993014324f663d880a5))))))

/-- A part of `db7_16`. -/
def db7_16_241 : Bank ℕ :=
  .fork db7_16_239 db7_16_240

/-- A part of `db7_16`. -/
def db7_16_242 : Bank ℕ :=
  .fork db7_16_238 db7_16_241

/-- A part of `db7_16`. -/
def db7_16_243 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e1)
      (.leaf 0x47dd0dc40c90303fe4f77)) (.leaf 0x571545d)) (.fork (.fork (.leaf 0x593cbdd)
      (.leaf 0x59149a2)) (.leaf 0xa89d1f7))) (.fork (.fork (.fork (.leaf 0x1d47049c0cd)
      (.leaf 0x16444dd101240090003ff8e8029209b6)) (.leaf 0x2ceb9d2e733)) (.fork (.leaf 0x434cff9)
      (.leaf 0x595938148710173d20b10)))) (.fork (.fork (.fork (.fork (.leaf 0x17a05e7979c5e69798)
      (.leaf 0x2f748c2)) (.leaf 0x6a7d7cf)) (.fork (.fork (.leaf 0x68dcd5f)
      (.leaf 0xae22a04a2da8b0a2a6893486d1fb47d8f4c38089a8))
      (.leaf 0x59613824dd10163d34b10293c9a8268c13b))) (.fork (.fork (.fork (.leaf 0x3d0cb0b)
      (.leaf 0x59114dc4e449b826a49a4)) (.leaf 0x4c112fa4bc0a5d)) (.fork (.leaf 0x590d20b)
      (.leaf 0xa23a88c9d027275e692144070f563a18db82c30b0629249b8269011002dc0a3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3db0f6a3da0f66)
      (.leaf 0x2e5cb96aceeb3aab8aa8629fa538537e48a0e023740c9a31a09ad)) (.leaf 0x192f59855c9))
      (.fork (.fork (.leaf 0xf713824d0f) (.leaf 0xb99ab8aa8468939ce10de3fc8f593d04d222c34a49))
      (.leaf 0x540950053f94fc))) (.fork (.fork (.fork (.leaf 0x53b49ad)
      (.leaf 0x2e625f00b1f26e091d05300b7)) (.leaf 0x2cf7a8b6a07)) (.fork (.leaf 0x1945434d029)
      (.leaf 0xb3da9fe59616464e21214482cff33d60bad2c80a4f26e08c304bc085)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2e52b942e4eb932e4a) (.leaf 0x804c124)) (.leaf 0x275b6adda67)) (.fork
      (.leaf 0x5964f57) (.leaf 0x2cf79d491fb47d8a77293c9a2))) (.fork (.fork (.fork
      (.leaf 0xa80cb13) (.leaf 0xa821a6d47d909e4270f6232908c3)) (.leaf 0x64a992064590253550bec))
      (.fork (.leaf 0x59ed3ab) (.leaf
      (words [0x82f28a622974085, 0x90164000f713a1ce, 0x2890a0423903440a, 0x55f9d3af4d750ca4,
      0xa8be8c]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x323cc8d)
      (.leaf 0x57d409b)) (.leaf 0x28b7541d4cb)) (.fork (.fork (.leaf 0x2177317cc2f) (.leaf
      (words [0x522f28b0c050c085, 0xe8136e0c6a31a0c, 0x8f909f3fc8f633d6, 0xea2a28a6a27a89c5,
      0x2a0]))) (.leaf 0x2e67b976e51b3fe7322c549aa))) (.fork (.fork (.fork (.leaf 0xbe3244c8c3)
      (.leaf 0x2e539d2273d)) (.leaf 0xa286897)) (.fork (.leaf 0x57d5013)
      (.leaf 0x47d88c3058414d050c12f049411103d40cd02dc0a30264085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9cae727) (.leaf 0x31a4ba6)) (.leaf 0x6a45931)) (.fork (.leaf 0x2a1737ecdd3)
      (.leaf 0xb3f6cf5b3bacec482908f3d8cf4c3d249ac))) (.fork (.fork (.fork (.leaf 0x164f2c4ca75)
      (.leaf 0x11f7343cc5728d4143)) (.leaf 0x5e9179a5e40912)) (.fork (.leaf 0x29f94845207)
      (.leaf 0xd4d249c0b9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4df5379)
      (.leaf 0x275447dcf5332849ad)) (.leaf 0x2a1f59bd63d)) (.fork (.fork (.leaf 0x539cd37)
      (.leaf 0x4324bda2ee88c2)) (.leaf 0x4018d362f38a66))) (.fork (.fork (.fork
      (.leaf 0x20232694953) (.leaf
      (words [0xb626909a2050c085, 0xb1e2c74b0a28d09, 0xfc8f423740d3234b, 0x46a157ba4e313883,
      0xa8229f4a23272]))) (.leaf 0xb3e6cef)) (.fork (.leaf 0xa29d097)
      (.leaf 0x2a08a7d28a09cb9214481d1fe47dd0a23d10e813748c6a31509ac238412f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14c1044408f) (.leaf 0x58d11fb2f1cbbb)) (.leaf 0x289980a600b)) (.fork
      (.leaf 0xa2d4f69) (.leaf 0x10172e9ca772384085))) (.fork (.fork (.fork (.leaf 0x487cbc1)
      (.leaf 0xa29d7c75e7179a)) (.leaf 0xa3128baa2c11fd)) (.fork (.leaf 0x27534e9535d)
      (.leaf 0xa2c5792599d35848151fd3da8f6205341110264085))))))

/-- A part of `db7_16`. -/
def db7_16_244 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c4cb11) (.leaf 0x1a8a5ee921a3d28b13))
      (.leaf 0x1a85537546b)) (.fork (.fork (.leaf 0x647cbed) (.leaf 0x272e48a11fb3d08e81050c110))
      (.leaf 0xb99ee5db946cffb3d6ce9ae5674b9cb8f4c))) (.fork (.fork (.fork (.leaf 0x27590584111)
      (.leaf 0x647c9a8)) (.leaf 0xa7d6891)) (.fork (.leaf 0x139b431d003)
      (.leaf 0x120b4008ffc34c8c642eb4a4f28c4085)))) (.fork (.fork (.fork (.fork (.leaf 0x652d949)
      (.leaf 0x358ca34)) (.leaf 0x2a0f5f1d7a9)) (.fork (.leaf 0x96e4dd1)
      (.leaf 0xa7ea892423cf443d089a2))) (.fork (.fork (.fork (.leaf 0x13852c54a63)
      (.leaf 0x11f74338f443d00dbc3288c572c189a5)) (.leaf 0x13244c693104c18bc9)) (.fork
      (.leaf 0x201548151bf) (.leaf 0x4d652143a1811003d40cd02dc0a30264085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x436d0d9) (.leaf
      (words [0xc64044f6326d49ad, 0xd4c3489921243210, 0xd2e73c9cea73853f, 0xcb3bace6a89aa239,
      0xb97ae4]))) (.leaf 0x2741596562b)) (.fork (.fork (.leaf 0x4cfcd33)
      (.leaf 0xb3fd0d34328f713d8ca480580084)) (.leaf 0x58d409b))) (.fork (.fork (.fork
      (.leaf 0x17c126cc919) (.leaf 0x3144b1d26dc8c2)) (.leaf 0xb95eb85)) (.fork (.leaf 0x813d0db)
      (.leaf 0x11f7049411103d40c102dc0a30264085)))) (.fork (.fork (.fork (.fork (.leaf 0x3c240f5)
      (.leaf 0xb964142)) (.leaf 0x2b856aa5a85)) (.fork (.leaf 0x6f5ced7) (.leaf 0xb3dca77268c085)))
      (.fork (.fork (.fork (.leaf 0x2f54bad) (.leaf 0x2ceba80a72447ed1f63fc8f6337e8dbe36f0d22))
      (.leaf 0xb96acf2ae290cf3808c9a)) (.fork (.leaf 0x1a7b4dcd301) (.leaf 0x698d62a5309301))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3748dd03738dcc)
      (.leaf 0x274b5f497a748150de428908e40d103140a101e40590023748d23)) (.leaf 0x2ce553f54e9))
      (.fork (.fork (.leaf 0x2a253264c6b) (.leaf 0x13713198bc4230c085)) (.leaf
      (words [0x812c749b626a0111, 0x8ff93d88f563d50e, 0x89921248291fb47c, 0x6a28e7489cc672e4,
      0xe5db946a0ca82a8b, 0x2])))) (.fork (.fork (.fork (.leaf 0x26dc8e7)
      (.leaf 0xb952b7a9cb51f6436d0c83d8cf442c309a22384143)) (.leaf 0xa7fe9fd)) (.fork
      (.leaf 0x5e15021) (.leaf
      (words [0x1103340b7028c099, 0x8c9058414304bc1, 0xfa0bca293ca2b247, 0x847d8f443a04c542,
      0x7a458f137e4db135, 0x2a0aa7fa9f66439]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a06a812a02a8029fe) (.leaf 0xbf924608c2)) (.leaf 0x2a23650d913)) (.fork
      (.leaf 0x10cb3d7ce87) (.leaf 0xb3de72947dd0882f04bad))) (.fork (.fork (.fork (.leaf 0x1a69)
      (.leaf 0xa2452143d30f42315c12f)) (.leaf 0xa89a8be9d58f75)) (.fork (.leaf 0xb3fd21d)
      (.leaf 0x1a76643962a56f51fd47c0a72))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x53e54f7)
      (.leaf 0x122647d908f)) (.leaf 0x2cf359d5655)) (.fork (.fork (.leaf 0x5db4d4f) (.leaf
      (words [0x3424748cc05300b7, 0x8ca23198b1e2924a, 0xd10e803708d60343, 0xe43710344058f673,
      0x226487121247d90d, 0x229fc64797ac48a5, 0xb952a17a8]))) (.leaf 0x2c80b112c30a4f))) (.fork
      (.fork (.fork (.leaf 0xae3c9a5) (.leaf
      (words [0x4826e09b52448085, 0x8be62f18ba72c80a, 0x538d4c34c0d2e2fe, 0xc4070ff23d08e813,
      0x224488d0ca423908, 0x2137a4dd937448a1, 0x5ec17ae5eb17904e, 0x29f4a232738])))
      (.leaf 0x575946e4c18935)) (.fork (.leaf 0xb3dd0df)
      (.leaf 0x53c135847ed016404cbca293c9b7234c099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17cf053c0a5) (.leaf 0x167a3d9cd44343c084)) (.leaf 0xa8be75f)) (.fork
      (.leaf 0x2ce33d8cf4b) (.leaf
      (words [0xda2c409a22680085, 0xcfff3fccd3a34b0b, 0x3d938a4e19224401, 0x2593964c59296445,
      0x1656595165])))) (.fork (.fork (.fork (.leaf 0x13ad3294bc9) (.leaf 0x121547d90352c24918))
      (.leaf 0x10ca3d88dfa324814d)) (.fork (.leaf 0x4dfd37b) (.leaf 0xb38cb1e2c70a49))))))

/-- A part of `db7_16`. -/
def db7_16_245 : Bank ℕ :=
  .fork db7_16_243 db7_16_244

/-- A part of `db7_16`. -/
def db7_16_246 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b3) (.leaf 0x18cf))
      (.leaf 0x17cd53f5453)) (.fork (.fork (.leaf 0x179b316cbe3) (.leaf 0xae5ab8cae092122c309a4))
      (.leaf 0x2e51b3a6a19a83aa0ca822a04a80a9fe))) (.fork (.fork (.fork (.leaf 0x22e304940f5)
      (.leaf 0x163f58a91f70490084)) (.leaf 0x2e4b9d2e73d)) (.fork (.leaf 0x13654254fff)
      (.leaf 0x272e53091f73a04d15293ca2b26b08c9053414304bc125028c099)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18f463c98f063b98ec) (.leaf 0x47d8124)) (.leaf 0x288d5ecd79d)) (.fork (.fork
      (.leaf 0x1aa737fcd5f) (.leaf 0xa82109e2c40143))
      (.leaf 0x2e5d539108f40590003ff8f493518bde2f189ad26848cd))) (.fork (.fork (.fork
      (.leaf 0x4854b0b) (.leaf 0x15ca537538f4e1d2f9409cd582fc091d))
      (.leaf 0x6a1191c5ed12143d10b09)) (.fork (.leaf 0x6455215) (.leaf 0x179d3708d4e3528d15)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x40d103240c102e)
      (.leaf 0x69d9a6c64397be5ef17b658d14e947dcc673150be52f04a73299ca6324b08c3))
      (.leaf 0x1a9759655d5)) (.fork (.fork (.leaf 0x351cd29) (.leaf 0xa7e12283fc8f412c34b0a))
      (.leaf 0x7579d5c7569d58))) (.fork (.fork (.fork (.leaf 0x59649b5) (.leaf 0x17d959c4084))
      (.leaf 0xb38eb7b)) (.fork (.leaf 0x6a35035) (.leaf 0x9ce522826e0143)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2c5c13b) (.leaf 0x42790944228e80)) (.leaf 0x2a096a5da77)) (.fork
      (.leaf 0x6464f41) (.leaf 0x59594ee4e189a9))) (.fork (.fork (.fork (.leaf 0xb3ecb13)
      (.leaf 0x9d6d63e58d13aa3dc8a69)) (.leaf 0x9d027369cb108b36f8c56)) (.fork
      (.leaf 0x17e54eb52ef) (.leaf 0x5e997a431a4be7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x351cd41) (.leaf 0x972a192)) (.leaf 0x53a54df)) (.fork (.fork (.leaf 0xa234c5b)
      (.leaf 0xff23d8cf44)) (.leaf 0x2e67b976e51b3e275e9cce72e4850f632eb49b2))) (.fork (.fork
      (.fork (.leaf 0x37348cd) (.leaf 0xae52b8aa7f68929d2121248412073d10f422c289a2))
      (.leaf 0x2e53a2c68a7)) (.fork (.leaf 0x595d015) (.leaf
      (words [0x2f04440cd02dc099, 0xc92224708c2050c1, 0x370f633a04ca6293, 0xe4db135847d90de4,
      0x79058f14fe535937, 0x5ea0aa7fa9f65e91, 0xa8]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa25688f) (.leaf 0x5f610d140c50284078f67)) (.leaf 0x28996485903)) (.fork
      (.leaf 0xb93cdf7) (.leaf 0x519d3012ff0bfa2f68bcf))) (.fork (.fork (.fork (.leaf 0x5f04b1d)
      (.leaf 0x11f63ffce80315c084)) (.leaf 0xa81289c9cd0f492c509ac)) (.fork (.leaf 0x486520f)
      (.leaf 0x6a5192c59615bd48612143d08e812f78b1d2c40b0c293c9b826d89a42688099))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x518545d)
      (.leaf 0x59114d74ea536947d909f423d0123ddcf4c3838dba34c8bca26d8143)) (.leaf 0x2b8b59cd64b))
      (.fork (.fork (.leaf 0x163f373cd43) (.leaf 0x64b91f340a0d582fc0b202c4491d2330084))
      (.leaf 0xbda2f40bc6))) (.fork (.fork (.fork (.leaf 0x28b9)
      (.leaf 0x12293d88f442e9cb1428d08e004bc084)) (.leaf 0x2f70bd22f208c3)) (.fork
      (.leaf 0x2a27437509f) (.leaf 0x9cb921847dcf633d50e8726dc9a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x164f04ec099) (.leaf 0x1ab305800b6)) (.leaf 0xa296739)) (.fork (.leaf 0x2b7b3d74f41)
      (.leaf 0x6ad90173d7cbdb29dca4f))) (.fork (.fork (.fork (.leaf 0x137331acbc7) (.leaf
      (words [0xd22c24a5f26cc915, 0x900a3d58f4234e8b, 0x7014f64c09226484, 0x264c592759795c85,
      0x1a8]))) (.leaf 0xb98ae58b9392252c709b4)) (.fork (.leaf 0x29f94de536f) (.leaf
      (words [0xac26909a20294099, 0xa71298ca4e26d89, 0x6f0c683150bf82f2, 0x73ddcf6637e8dd03,
      0xc840c9030407d01, 0xad30148711fa47dd, 0xa86675b6a9da6b58, 0xb92ab7a])))))))

/-- A part of `db7_16`. -/
def db7_16_247 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f94be3) (.leaf 0x51d947451c9470))
      (.leaf 0x273d53c54c1)) (.fork (.fork (.leaf 0x6a44bf9)
      (.leaf 0x9cd8ff23d8cf553d10e8026d49a3)) (.leaf 0x2e67b976e5148949b7))) (.fork (.fork (.fork
      (.leaf 0x2b91058412f) (.leaf 0x14f0537100b)) (.leaf 0xa2a688d)) (.fork (.leaf 0x538d00b)
      (.leaf 0xc6831988c3)))) (.fork (.fork (.fork (.fork (.leaf 0x6aa5aa7) (.leaf 0x351cd22))
      (.leaf 0x5f0d7b9)) (.fork (.leaf 0xa23cdc3) (.leaf 0x2e5d9cda727423c9b2))) (.fork (.fork
      (.fork (.leaf 0x14e72c44a69) (.leaf 0x11f64238f433a04d0e315cb1b))
      (.leaf 0x25da91ca30a8688df9)) (.fork (.leaf 0x274148951f7) (.leaf 0x25a9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x48a12264891222) (.leaf 0x58ad1f729749ad))
      (.leaf 0x28b159a5639)) (.fork (.fork (.leaf 0x4e44d33) (.leaf 0x2a2d))
      (.leaf 0x165653b93863d389a9))) (.fork (.fork (.fork (.leaf 0x1a85268492d)
      (.leaf 0xb3dd3882f20b0c28a8085)) (.leaf 0xae3eb8b)) (.fork (.leaf 0x9ce5089)
      (.leaf 0xa8228a09cb992248151fd3a18dba2fe8bac2c5012f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x131b035c085) (.leaf 0x28a1488d1fa)) (.leaf 0x2cff6acda8f)) (.fork (.leaf 0x9cdcf4d)
      (.leaf 0xb96567159516524044d443508bda26d89b2))) (.fork (.fork (.fork (.leaf 0x4084be7)
      (.leaf 0x47d908b3fc8a490444085)) (.leaf 0x43690d04318ff3)) (.fork (.leaf 0x27274ddd359)
      (.leaf 0x17e34371020244c8e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ba8ee83b98ee4) (.leaf 0x14e747e89ad)) (.leaf 0x544d4ff)) (.fork (.fork
      (.leaf 0xb954c9b) (.leaf 0x192f649d91d57250133510bdc)) (.leaf 0xca432888c3))) (.fork (.fork
      (.fork (.leaf 0x4dfc9a9) (.leaf 0x58d11fb3ffcff3)) (.leaf 0x2b93a8be9fd)) (.fork
      (.leaf 0x17e3436d01d) (.leaf
      (words [0xc304bc12503d40a3, 0xba72c80a4826b08, 0xe212284828f763a0, 0xa9d2d93659614c24,
      0x2e4]))))) (.fork (.fork (.fork (.fork (.leaf 0xae26b85) (.leaf 0x11c135b8d22))
      (.leaf 0x2e5d651592d)) (.fork (.leaf 0x4eacf73) (.leaf 0x2cf747d91f1423c111))) (.fork (.fork
      (.fork (.leaf 0x9c9cb07) (.leaf 0x6a51a9069f191c40ccf563d50a4926a08e0))
      (.leaf 0x4e313824de100134b8bc6)) (.fork (.leaf 0x53dd389) (.leaf 0x4d6cbbb24648c9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x591d645) (.leaf 0x5734084)) (.leaf 0x2e6359ed65d))
      (.fork (.fork (.leaf 0x17cd37d4d4b) (.leaf 0x1671))
      (.leaf 0xb976ceaae5275248a5219436d0c8423ce0c3804c51))) (.fork (.fork (.fork
      (.leaf 0xbdb29dca31) (.leaf 0xa7fdbe83d00ed235bcd223144a2a24cc8c2))
      (.leaf 0x59794f64e392263d589b3)) (.fork (.leaf 0x4ddd20f) (.leaf 0x2a0842790933d5ce81))))
      (.fork (.fork (.fork (.fork (.leaf 0x1a6d04740b9) (.leaf 0x47dd0a24284125))
      (.leaf 0x2b8b9d3e725)) (.fork (.leaf 0x2e5f3ddcf53)
      (.leaf 0xb3d967b59bd396405cf663d88f5e3288bda))) (.fork (.fork (.fork (.leaf 0x15bd2fa4bdf)
      (.leaf 0x29f59cb272469850303150bf8)) (.leaf 0xb99ee5db946cf8b3bace9ae56b8bae0ea2fa896a02))
      (.fork (.leaf 0x2ce94e5537f) (.leaf 0x193b4e6d0ca3d88d2f2fc8a63247414d))))))

/-- A part of `db7_16`. -/
def db7_16_248 : Bank ℕ :=
  .fork db7_16_246 db7_16_247

/-- A part of `db7_16`. -/
def db7_16_249 : Bank ℕ :=
  .fork db7_16_245 db7_16_248

/-- A part of `db7_16`. -/
def db7_16_250 : Bank ℕ :=
  .fork db7_16_242 db7_16_249

/-- A part of `db7_16`. -/
def db7_16_251 : Bank ℕ :=
  .fork db7_16_235 db7_16_250

/-- A part of `db7_16`. -/
def db7_16_252 : Bank ℕ :=
  .fork db7_16_220 db7_16_251

/-- A part of `db7_16`. -/
def db7_16_253 : Bank ℕ :=
  .fork db7_16_189 db7_16_252

/-- A part of `db7_16`. -/
def db7_16_254 : Bank ℕ :=
  .fork db7_16_126 db7_16_253

/-- The clauses of the refutation of the board 7_16. -/
def db7_16 : Bank ℕ :=
  db7_16_254

end RACatalog.S4N0.RA2963
