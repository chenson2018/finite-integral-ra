/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_5 of $2963_{3013}$

The board of the chart 5 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_5.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_5. -/
def board6_5 : Board :=
  ⟨36,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0x828318c6318c6318, 0x7bdeb5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7bdeb5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7bdeb5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7bde,
        0xd0f7bdef7bdef7bd, 0x10894912906d6b5a, 0x1082f7bdef7bde42, 0xb5ad0f7bdef7bde1,
        0x8f7bde922520cad6, 0x82f7bdef7bde4210, 0xad6b5ad0f7bde110, 0x7bdef7bde44a4194,
        0xf7bdef7bde42108f, 0x2922d6b5ad011082, 0xdef7bde110829483, 0xbdef7bde42108f7b,
        0x65244ad6b5ad0f7, 0xf7bde11082f7bde9, 0xf7bde42108f7bde, 0xde0ca4894ad6b5ad,
        0xbde11082f7bdef7b, 0x7bc642108f7bdef7, 0x21041f785ef23def, 0xffffffffffffffff,
        0xdef7bc6fffffffff, 0xfff20822f789ef23, 0xffffffffffffffff, 0xf23def7bc6ffffff,
        0xffffff10444f789e, 0xffffffffffffffff, 0x85ef23def7bc6fff, 0xfffffffff08884f7,
        0xffffffffffffffff, 0xff0bde47bdef7bc6, 0xfffffff21041ffff, 0xbc6fffffffffffff,
        0xfffff13de47bdef7, 0xffffffffff20822f, 0xef7bc6ffffffffff, 0x44ffffff13de47bd,
        0xfffffffffffff104, 0x7bdef7bc6fffffff, 0x8884ffffff0bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc6ffff, 0x41ffffffffff17b, 0xffffffffffffff21, 0x27bc8f7bdef7bc6f,
        0xf20822ffffffffff, 0xc6ffffffffffffff, 0xfff27bc8f7bdef7b, 0xffff10444fffffff,
        0xf7bc6fffffffffff, 0xffffff17bc8f7bde, 0xfffffff08884ffff, 0xbdef7bc6ffffffff,
        0xffffffffff791ef0, 0xfffff21041ffffff, 0xef13def7bc6fffff, 0xfffffffffffff791,
        0xffffffff20822fff, 0x791ef13def7bc6ff, 0xffffffffffffffff, 0x6ffffffffff10444,
        0xfff791ef0bdef7bc, 0x884fffffffffffff, 0x7bc6ffffffffff08, 0xffffff23de17bdef,
        0x1fffffffffffffff, 0xdef7bc6fffff2104, 0xfffffffff23de27b, 0x822ffffffffffff,
        0x27bdef7bc6fffff2, 0xffffffffffff23de, 0xff10444fffffffff, 0x3de17bdef7bc6fff,
        0xfffffffffffffff2, 0xfffff08884ffffff, 0xf47bc2f7bdef7bc6, 0xffffffffffffffff,
        0xbc621041ffffffff, 0xffff47bc4f7bdef7, 0xffffffffffffffff, 0xef7bc620822fffff,
        0xfffffff47bc4f7bd, 0xffffffffffffffff, 0x7bdef7bc610444ff, 0xffffffffff47bc2f,
        0x4fffffffffffffff, 0x888]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xf200000000000, 0x0, 0x0, 0xf0400000000, 0x0, 0x0, 0xf00800000, 0x0, 0x0,
        0xf000040, 0x0, 0x800000000000000, 0xf0000, 0x0, 0x1000000000000, 0xf00])⟩

/-- A part of `db6_5`. -/
def db6_5_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f007a) (.leaf 0x1d6d3d7cefb))
      (.leaf 0x5975225)) (.fork (.leaf 0x705cb3b) (.leaf 0x2042810203c))) (.fork (.fork (.fork
      (.leaf 0x1937053c0af) (.leaf 0x4270f713d84e0c3828dfe3438c7831909c626f48e0))
      (.leaf 0x6f21a6063e17903c80ae9)) (.fork (.leaf 0x9ce4deb) (.leaf 0x101f3530914)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4c2d309) (.leaf 0x3800d192cec8e123588b8))
      (.leaf 0x2b938c8e2f1)) (.fork (.leaf 0x1bf731ecc07)
      (.leaf 0x275c97d25b28c90f733a1cdc3343cc352e9c9d726288dc))) (.fork (.fork (.leaf 0x918c9ab)
      (.leaf 0x160b)) (.fork (.leaf 0x405cff9) (.leaf 0x3a1cd1f2b54a4924c88b8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31fcc7d) (.leaf 0x1eca37acd87)) (.leaf 0x6ea5771)) (.fork
      (.leaf 0x11a7301cbbd) (.leaf 0x26b899023748be))) (.fork (.fork (.fork (.leaf 0x103b24dc8e7)
      (.leaf 0x427cd0e3010be82f98ba72e7091823588c2)) (.leaf 0x9d227209be26d08e1)) (.fork
      (.leaf 0x5dc4f05) (.leaf
      (words [0x4928d493224648bf, 0x4bf62e8caec2b50a, 0x5a8d4e347cc3d30e, 0x66f117765dc10293,
      0x6f39bc]))))) (.fork (.fork (.fork (.fork (.leaf 0x919e463)
      (.leaf 0x10b242c10a04248e813788d1831a0c5e274c9b9265c8e0)) (.leaf 0xb3668a7)) (.fork
      (.leaf 0x5374dd7) (.leaf 0x274a3dc8f553c9ce803788ddb3718c34275c98b23808d7))) (.fork (.fork
      (.leaf 0x10792b64a4f) (.leaf 0x3d64d152c709b4)) (.fork (.leaf 0x1bb541d5039)
      (.leaf 0x3dd0f703d80f5c3d58f523a04ba6)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2af0aba2ae0ab6) (.leaf 0x9ae267c8d6)) (.leaf 0x4e7d395)) (.fork (.leaf 0xae14b33)
      (.leaf 0x1b9e5d98ac5))) (.fork (.fork (.fork (.leaf 0x29848bf)
      (.leaf 0x2b913d84e0931e4c5e2e9c99e)) (.leaf 0x1a5e6951a4a6900d63)) (.fork (.leaf 0x3b6ce81)
      (.leaf 0x572d46d51750293fd4f083a5ce873584d19345492823988d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x649d921) (.leaf 0x4000ded2e748c3)) (.leaf 0x96f65bb)) (.fork (.leaf 0xa84cc65)
      (.leaf 0x2b93adf6727382cdf4376c9d0))) (.fork (.fork (.leaf 0x2cf7275c9a9) (.leaf 0x14d))
      (.fork (.leaf 0x15df40fd013) (.leaf 0x107541c503c40c8d1f3450c352e9cba328ac914))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3d54f53) (.leaf 0x3788dc426a88e023088b9))
      (.leaf 0x6975a4b)) (.fork (.leaf 0x17893124be5) (.leaf 0x3bb8d862ad894e))) (.fork (.fork
      (.leaf 0x5dc4915) (.leaf 0x10203540be824600a3)) (.fork (.leaf 0x3c8cf0f)
      (.leaf 0x1bbe41d503a3018c0024d093224c08c9)))) (.fork (.fork (.fork (.fork (.leaf 0x356c0af)
      (.leaf 0x10333780d183438ba62e70a2a268092723848d6)) (.leaf 0x56e94524ba91823528915)) (.fork
      (.leaf 0x1bd93724d6b) (.leaf 0x382ce03376c9d726388b8))) (.fork (.fork (.leaf 0x16072b0ca77)
      (.leaf 0xdf837d8df4)) (.fork (.leaf 0x2727429d089) (.leaf 0x3d84e80))))))

/-- A part of `db6_5`. -/
def db6_5_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2664997) (.leaf 0x645d7a4))
      (.leaf 0x520d321)) (.fork (.leaf 0x2bacad7) (.leaf 0x57411983580929))) (.fork (.fork (.fork
      (.leaf 0x44c0f5) (.leaf 0x42610963a04c78)) (.leaf 0x6e81b966e31b8240e0c07)) (.fork
      (.leaf 0x2a2b382cdcf) (.leaf 0xd683004bdb2f20bba28c493323848bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x581d605) (.leaf 0x3464ba72e70b3b28ac8b8)) (.leaf 0x915644b)) (.fork
      (.leaf 0x91acc3d) (.leaf 0x22d842dcf083c10f0230d0acc))) (.fork (.fork (.leaf 0x28bf275c98f)
      (.leaf 0xdd3)) (.fork (.leaf 0x130b40ecfff)
      (.leaf 0x108140bceaf3a2ce87347cd0e2fe4bf12b54a4f28ac8e123748bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x380cdff) (.leaf 0x139a4e6123248c0e032e748c2)) (.leaf 0x6f3d8ff))
      (.fork (.leaf 0x14b33104bd3) (.leaf 0x59b96644054bd8))) (.fork (.fork (.fork
      (.leaf 0x4e3c9b9) (.leaf 0xc392e708c3)) (.leaf 0x922a48091da46c41d4c3e)) (.fork
      (.leaf 0x3bc4edd) (.leaf 0x63a98e85e0177e30fcc002fd8be62f90be22e98a2b)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa31e8c5) (.leaf 0x3794d18343cb9c28d48d6)) (.leaf 0xb366b79)) (.fork
      (.leaf 0x638cd55) (.leaf 0xddb2e749d7263898b))) (.fork (.fork (.leaf 0x13132a8ca5d)
      (.leaf 0x2cfcae52a298c9e3058b722d842d10943dcce813824c6f31809d726fc98c)) (.fork
      (.leaf 0x22f742dd06d) (.leaf 0x10203460a4f28d4a2a23848c2)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f7cbd9) (.leaf 0x9bd26e08e0)) (.leaf 0x18fb58bd5cb)) (.fork
      (.leaf 0x3004ba7) (.leaf 0x217074e0c5f))) (.fork (.fork (.fork (.leaf 0x35bc935)
      (.leaf 0xd0e2e9cb9c28d08e023088b8)) (.leaf 0x10b442a90a04258e81)) (.fork
      (.leaf 0x138b3d4ce95) (.leaf
      (words [0xa328c491523208bf, 0xc322fe4bc02eb4b, 0x5a0d4a347cd14314, 0x83a88e8e3a28e873,
      0x3ab0ea]))))) (.fork (.fork (.fork (.fork (.leaf 0x1c0a7021c067011c02)
      (.leaf 0x37c0d0e2e748e0)) (.leaf 0x9cce71f)) (.fork (.leaf 0x3644d19)
      (.leaf 0x22d941d0f223c60d0f30f0acc))) (.fork (.fork (.leaf 0x370ca35) (.leaf 0x28b5)) (.fork
      (.leaf 0x5f9d01f) (.leaf 0xe87347cbda2ef4a4f28d4a2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x420d07f) (.leaf 0x3a00dff37b4d192cc4a3527509b423848b8)) (.leaf 0x96ce2eb)) (.fork
      (.leaf 0x1a4930e4bf9) (.leaf 0xb39aa2b91ace09376cb33275c98e))) (.fork (.fork
      (.leaf 0x1bfd26e4937) (.leaf 0x1307)) (.fork (.leaf 0xa284f55) (.leaf 0xc072fdcba72924a2b))))
      (.fork (.fork (.fork (.fork (.leaf 0x145f02bc091)
      (.leaf 0x2cef42acf743d80f583d58ef23a04e0231e0c5c3168ba62c90b20))
      (.leaf 0x59e15104ea124038209d3)) (.fork (.leaf 0x8c1cdef)
      (.leaf 0x9d5a48a3dc8e873460d0f30d0ade2b50a3b23708b8))) (.fork (.fork (.leaf 0x63d4ae3)
      (.leaf 0x57515d257415ce)) (.fork (.leaf 0xae150a9) (.leaf 0xd0e2e70a4928d08b8))))))

/-- A part of `db6_5`. -/
def db6_5_2 : Bank ℕ :=
  .fork db6_5_0 db6_5_1

/-- A part of `db6_5`. -/
def db6_5_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912) (.leaf 0x69d57a4))
      (.leaf 0x1bc547a51a7)) (.fork (.leaf 0x20532cecab9) (.leaf 0x9d2a7489d1a744))) (.fork (.fork
      (.fork (.leaf 0x3540cb) (.leaf 0x10984254f733a04c78)) (.leaf 0x2b18abc2ac8aa82938a31)) (.fork
      (.leaf 0x28b737fcdc3) (.leaf 0xf743dc0dec293c9d323748bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x51d5471) (.leaf 0xf773d54e0e3830e0037b0d8a3464ba62c94aa728d0a2b27288d7))
      (.leaf 0x9c46443)) (.fork (.leaf 0x22e53194c33) (.leaf 0x10a73a18ddb370cd18275c8dc))) (.fork
      (.fork (.leaf 0x9ce49b7) (.leaf 0x108)) (.fork (.leaf 0x11dd41d4ff3)
      (.leaf 0x10813ab8eaa3a40e8c2f60bba2e70ae1293ca3528ac8e1230c8bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x365cd95) (.leaf 0x40f90203a04a49)) (.leaf 0x5f7d7cd)) (.fork
      (.leaf 0x13093004bc5) (.leaf 0x9c9a71c3c94ae8))) (.fork (.fork (.fork (.leaf 0x473495f)
      (.leaf 0x3d60ba72e748d6)) (.leaf 0x150e54114fa53c100b)) (.fork (.leaf 0x68ecefb) (.leaf
      (words [0x1f3118ad428d48bf, 0x119e46010333564d, 0x3895dc57595b8469, 0x46ee9a626951a4a6,
      0x1bc]))))) (.fork (.fork (.fork (.fork (.leaf 0x27189c5a7149c4a710)
      (.leaf 0x3768d0f23588b9)) (.leaf 0xb366a0f)) (.fork (.leaf 0x5ddcd4f)
      (.leaf 0x3d80ddb3148c35275c9cb272098b23588c3))) (.fork (.fork (.leaf 0x11df2b5ca55)
      (.leaf 0xff72ef0bba)) (.fork (.leaf 0x74bd08b)
      (.leaf 0x4095016405100a3fd8e982960a56293ca3528c48b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c9cb25) (.leaf 0x2f9ca2a)) (.leaf 0x21bf545d49b)) (.fork
      (.leaf 0xd6f300cba3) (.leaf 0x6ac19483dc0b3f))) (.fork (.fork (.fork (.leaf 0xbe3244c8c3)
      (.leaf
      (words [0xb726a098a23588c2, 0x89d227289c626f09, 0x280f723dc0f6b382, 0x8a8b2a2aa3128bea,
      0xb3f2cf6b362b7]))) (.leaf 0x9d1a5de91da30e37dc9be)) (.fork (.leaf 0x11dd3c34e8b) (.leaf
      (words [0x312458914239c8c8, 0x8bec2f44bad2e8ca, 0x550d503528c5030c, 0x94078ff33c98f083,
      0x12f2463502]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a3da89)
      (.leaf 0x9d727569d10f773d84f272cfcaec2ba0a48)) (.leaf 0x97c65e7)) (.fork (.leaf 0x3c1cd15)
      (.leaf 0x274a9d227263c88df4376c9d7))) (.fork (.fork (.leaf 0x2aeca31) (.leaf 0x1aaf)) (.fork
      (.leaf 0x5d2501d) (.leaf 0x108e3c68e873478c472e9cae2293ca2b23848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x404d011) (.leaf 0x1a8f)) (.leaf 0x705dc11)) (.fork
      (.leaf 0x18e130dcbf1) (.leaf 0xb3a2ce6ade8f61))) (.fork (.fork (.leaf 0x192326ac91f)
      (.leaf 0x86)) (.fork (.leaf 0x9c84f25) (.leaf 0xe87343cc342eb4aea2b308dc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x11b3035c07b) (.leaf 0x103c40c8ba72e70a2b24608e0235c8b9))
      (.leaf 0x581149c4cd11cc365095b)) (.fork (.leaf 0x1ecd37b4d7f)
      (.leaf 0x383ce0c3828ddb346498f))) (.fork (.fork (.leaf 0x5e0cad9) (.leaf 0x48f123a48e1236))
      (.fork (.leaf 0xa2c5099) (.leaf 0x106d2b44a48))))))

/-- A part of `db6_5`. -/
def db6_5_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c0a2a) (.leaf 0xd512f94b9c))
      (.leaf 0x17d74e752ed)) (.fork (.leaf 0x9c44aef) (.leaf 0x54413a838209d3))) (.fork (.fork
      (.fork (.leaf 0x2743053c111) (.leaf 0x425cf753a04c78)) (.leaf 0x3c98f1c3c48f0834548dc))
      (.fork (.leaf 0x2ce937e4de7) (.leaf 0x15c440bcffc3fd8ff23460bdb2f20a7329988e1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5e55793) (.leaf 0x21bf5451512526cb392b0ca6a))
      (.leaf 0x91ce471)) (.fork (.leaf 0x271d3194c51) (.leaf 0x10a941b8e87376cdcc31bcc3830d8c34)))
      (.fork (.fork (.leaf 0x26a499f) (.leaf 0x10ad)) (.fork (.leaf 0x5235007)
      (.leaf 0x10003fd8bda2f60bc42ee8b9c23848c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b74edb) (.leaf 0x405ce802f68a48)) (.leaf 0x64f592b)) (.fork (.leaf 0x162f315cbdb)
      (.leaf 0x9d3a744422cc50))) (.fork (.fork (.fork (.leaf 0x54349cb) (.leaf 0x2f60a48))
      (.leaf 0xae4ab88adfab74429cc70)) (.fork (.leaf 0x3c64f05)
      (.leaf 0x1bbf5e357885df5039407901c3c88d1f343cc5230f0ae1)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb3a6ce5) (.leaf 0x1a9440f8e81382cd6e3558d182920a3524d8914)) (.leaf 0xb3dece1))
      (.fork (.leaf 0x696cd63) (.leaf 0x272e8bd90b63dd8f703a04ddb347cc7e2ce8b32275c99526388e1)))
      (.fork (.fork (.leaf 0x14852ab4a67) (.leaf 0x2cfb4250f723824ddb2cec9d7)) (.fork
      (.leaf 0x91ed079) (.leaf 0xb33272c8b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3108c4030f8c3c) (.leaf 0xedd35e4d0e)) (.leaf 0x59c565d)) (.fork (.leaf 0x40a4bf1)
      (.leaf 0x6ef9bb435ac930))) (.fork (.fork (.fork (.leaf 0xeef253c8d7)
      (.leaf 0x42310882bb0ae82920a2a)) (.leaf 0x9cc27269c727123c84ae8)) (.fork
      (.leaf 0x15113dc4e9f) (.leaf 0x103a40e0c05)))) (.fork (.fork (.fork (.fork (.leaf 0x86ae1a5)
      (.leaf 0xf543464b9d29248b8)) (.leaf 0x9d6e747)) (.fork (.leaf 0x4884ded)
      (.leaf 0x3a1cdf4376c9d7))) (.fork (.fork (.leaf 0x3c6cae3)
      (.leaf 0x13184c48ede3b70d152a9093e24f08d7)) (.fork (.leaf 0x1a4941c5031)
      (.leaf 0x108b404cd1f3150c362f4cb9d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4665197)
      (.leaf 0xf5c3b80e0c37e0ba62cec9c626e48e0235c8b8)) (.leaf 0x8bae2d9)) (.fork (.leaf 0x6e04c03)
      (.leaf 0xa8a509c3824994))) (.fork (.fork (.leaf 0x2051274494f) (.leaf 0x15eb)) (.fork
      (.leaf 0xae0cf61) (.leaf 0x1bc147a51a4467918c3c3ceac3aa0e8e3a28ae12b54a56)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1663053c099) (.leaf 0x42510933dacf593a04df93178c5c26d4998))
      (.leaf 0x13064bf12f24ba0a61)) (.fork (.leaf 0x96ccdcf) (.leaf 0x9c98ddb23748b9))) (.fork
      (.fork (.leaf 0x6994aef) (.leaf 0x64c192e64b192a)) (.fork (.leaf 0x4e4d22f)
      (.leaf 0x3658d783464b9d))))))

/-- A part of `db6_5`. -/
def db6_5_5 : Bank ℕ :=
  .fork db6_5_3 db6_5_4

/-- A part of `db6_5`. -/
def db6_5_6 : Bank ℕ :=
  .fork db6_5_2 db6_5_5

/-- A part of `db6_5`. -/
def db6_5_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x6fcd903))
      (.leaf 0x18dd4765193)) (.fork (.leaf 0x7ad4aad) (.leaf 0x91c246e91b246a))) (.fork (.fork
      (.fork (.leaf 0x1aa905640b9) (.leaf 0x109c4250f743dccf563a04dee31e0c5c27589b426288e1))
      (.leaf 0x7019a9e64d97ce3d78b27)) (.fork (.leaf 0x378cdc5) (.leaf 0x3588d4d3450a35247c8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x13904e3938c4e29388) (.leaf 0xd192e98b9c2ceca4928ac8b8))
      (.leaf 0x8c66305)) (.fork (.leaf 0x804cc65)
      (.leaf 0x271692250b6429d0783c88e81376cdc33148b39))) (.fork (.fork (.leaf 0x97549b5)
      (.leaf 0x18e7)) (.fork (.leaf 0x11a540f4ff7) (.leaf
      (words [0x3224508dd230c8bf, 0x8b9d2b5ca4928ac9, 0x450c57312cc022e9, 0xe41c4f703a1cd1f3,
      0x30e6f31a545e5178, 0x91ca])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3584d5f)
      (.leaf 0x1d6c5415499)) (.leaf 0x5e1d77d)) (.fork (.leaf 0x11f7315cbbd)
      (.leaf 0x218e85c0efd))) (.fork (.fork (.fork (.leaf 0x10b526b48e7) (.leaf 0x190c31a4bf1))
      (.leaf 0xf723da0f5e3d50e81)) (.fork (.leaf 0x6314eef)
      (.leaf 0x40a0d63347cc072fd8be22e8ca49)))) (.fork (.fork (.fork (.fork (.leaf 0x96c65ad)
      (.leaf 0x2cd8ae128ada2810a03a04df8378cdc3)) (.leaf 0xa3168a1)) (.fork (.leaf 0x57fcd93)
      (.leaf 0x25d44208f11382cd0f3158c5430f8c342e74b2027408c8))) (.fork (.fork (.leaf 0x4604a59)
      (.leaf 0x15e04058ffe3fd0e9e3a1cd152f64bc62eb4a7729c8a49235c8b9)) (.fork (.leaf 0x6fe503b)
      (.leaf 0x3a1ca56293ca3528c48be)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b84adf) (.leaf 0x3154b9c)) (.leaf 0x5195453)) (.fork (.leaf 0x2cecb27)
      (.leaf 0x69a9902))) (.fork (.fork (.fork (.leaf 0x26a48b9)
      (.leaf 0xe81383cba62c709d623588c3)) (.leaf 0x9c8a5ba914a2ea373499a)) (.fork (.leaf 0x3dace87)
      (.leaf 0x3c9ce873150c502eb4a31)))) (.fork (.fork (.fork (.fork (.leaf 0x1a526941a4e6931a4a)
      (.leaf 0xe0337b4d192f1cb9d)) (.leaf 0x2b9397c65bd)) (.fork (.leaf 0xb3c4c7b)
      (.leaf 0x24728c98f223c30e0b37e4aea2b509d7))) (.fork (.fork (.leaf 0xbbb294ca2b)
      (.leaf 0x230b)) (.fork (.leaf 0x162f423d013) (.leaf 0x40490103a30bd82950a4f28d48bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dd4f73) (.leaf 0xe9928d48b8)) (.leaf 0x6f2dbad))
      (.fork (.leaf 0x17bf31fcbe5) (.leaf 0x3d60df02c809b8))) (.fork (.fork (.leaf 0x17d12704919)
      (.leaf 0x108e3c98c562bb8111)) (.fork (.leaf 0x96f4f17) (.leaf 0x1a546908f023a1cd152e98ae3))))
      (.fork (.fork (.fork (.fork (.leaf 0x400c087)
      (.leaf 0x9cfa7383d64e013148b312bb0aea2b38a4827208b9)) (.leaf 0x57614704c211a035a0937)) (.fork
      (.leaf 0x1c1b383cd6f) (.leaf 0x10b03a1cdf937c0ddb2c7498f))) (.fork (.fork
      (.leaf 0x165d2c84a77) (.leaf 0x10a0427909c)) (.fork (.leaf 0x9d7508d)
      (.leaf 0x10b6429ce80))))))

/-- A part of `db6_5`. -/
def db6_5_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b5) (.leaf 0x17a4429d01b))
      (.leaf 0x573d2fd)) (.fork (.leaf 0x2ba4adf) (.leaf 0x5329362370898d))) (.fork (.fork (.fork
      (.leaf 0x248105640ff) (.leaf 0x10973d70e813830c782e989d426d48e1))
      (.leaf 0x2ba0ade2b50aca28d48b8)) (.fork (.leaf 0x2b853804dd7)
      (.leaf 0x101b4028d4a2f8cbde2f60bad2e88a3124648c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167e59f167a59e1676) (.leaf 0x3464b3b272c8b8)) (.leaf 0x2b7391c6455)) (.fork
      (.leaf 0x25bd31bcc4b) (.leaf 0x42550143fd8df5370cc5a2f60bba275c9b6263898c23588b8))) (.fork
      (.fork (.leaf 0x2a1526f4995) (.leaf 0x137f)) (.fork (.leaf 0x4e95001)
      (.leaf 0x106d3a1cd1f2e9cba32b58a4f28ac93224508e6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a44e8f) (.leaf 0x10164050d192f70bd82e98a3528a88b8)) (.leaf 0x63958db)) (.fork
      (.leaf 0x15df301cbdb) (.leaf 0x75d9d6c))) (.fork (.fork (.fork (.leaf 0x520493f)
      (.leaf 0x75b166647091c046b91a838049bf)) (.leaf 0x27569d327429ce108d)) (.fork
      (.leaf 0x1ee93dc4ee5) (.leaf
      (words [0xce24a89292450912, 0xcc3c2fd8be52b84a, 0x534d1f315cc5230f, 0x83a38e8a3a1cd5f3,
      0x3a3c88f163ab0ea, 0xd15be463518640f1, 0x6f15bb66ed58fc5d, 0x1bcc]))))) (.fork (.fork (.fork
      (.fork (.leaf 0xaddeb73) (.leaf 0x10a93764d1831c4c5030d8c3430c8ba628a89a0))
      (.leaf 0xae1eb7d)) (.fork (.leaf 0x192b37acd55)
      (.leaf 0xddb3714dc2347cc713140c322eb4ba328c498a))) (.fork (.fork (.leaf 0x13952c94a5d)
      (.leaf 0x2cfcae12b7a42d10b33dacf5e3d58f5431f0c78)) (.fork (.leaf 0x422d077)
      (.leaf 0x6f797a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fe4bf7)
      (.leaf 0x2ca4a48)) (.leaf 0x1ecd59755ef)) (.fork (.leaf 0x31a4bad) (.leaf 0x47991dc))) (.fork
      (.fork (.fork (.leaf 0x37e49c1) (.leaf 0x3650d763438a4928ac8b8))
      (.leaf 0x218e861217a85c0efd)) (.fork (.leaf 0x148d3bbcea1)
      (.leaf 0x107f3c30e8d3a1cd1f3000bf72f88ba32b30a732964a4f28d4a3124a88c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1eda7b61ed67b51ed2) (.leaf 0x382cd182e74a4928a89d7))
      (.leaf 0x2b939d6e729)) (.fork (.leaf 0x37bcd1f)
      (.leaf 0x2b84a30a71096ba4468c9e2ee42d0f5d37dcddb3148b3a2b509d7263898a))) (.fork (.fork
      (.leaf 0x3a8ca6b) (.leaf 0x2cfab372cd842a9095)) (.fork (.leaf 0x18ed4205029)
      (.leaf 0xba72924a31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x428509f)
      (.leaf 0xd683528d18343cba72e70a4923088b8)) (.leaf 0x9c562dd)) (.fork (.leaf 0x1a67315cbf9)
      (.leaf 0xadd4f5437b09a1))) (.fork (.fork (.leaf 0x1d77271c93b) (.leaf 0x1311)) (.fork
      (.leaf 0xa844f57) (.leaf 0x3a1cd1f3100ba729248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150f0584091) (.leaf 0x28b6424ce8131e0c5a)) (.leaf 0x35a0d5e3550d4a3438a3b)) (.fork
      (.leaf 0x9174ddb) (.leaf 0x4260de231f8c7c31e8a34239c8b8))) (.fork (.fork (.leaf 0x68d4abb)
      (.leaf 0x5e3178a5e21786)) (.fork (.leaf 0xb3f50b5) (.leaf 0x2f78bc02e748c3))))))

/-- A part of `db6_5`. -/
def db6_5_9 : Bank ℕ :=
  .fork db6_5_7 db6_5_8

/-- A part of `db6_5`. -/
def db6_5_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493d) (.leaf 0x19033714d61))
      (.leaf 0x2741489d1f5)) (.fork (.leaf 0x8b64ad1) (.leaf 0xb3aace8b39ace4))) (.fork (.fork
      (.fork (.leaf 0x1ee105640d7) (.leaf 0x10953dd8f663a04df637b0c782c709d723848d6))
      (.leaf 0x5269490521947c4020bd1)) (.fork (.leaf 0x2a0b37acdcd)
      (.leaf 0x193c40ccd5f2e74b3c2c78a4928ec92723848bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x543550b) (.leaf 0x3828e003464ba62cec8b8)) (.leaf 0x9d26473)) (.fork
      (.leaf 0x8c7cc37) (.leaf 0x9c9909c41b906c3c98f243730c563150c5223588b8))) (.fork (.fork
      (.leaf 0x28a726e498f) (.leaf 0x1361)) (.fork (.leaf 0x48fcff3)
      (.leaf 0x6ed8f223aa4ea13a5ce8b3a1cd1f3438ba72b58ad5293ca2b24c891423848bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3794de3) (.leaf 0xd182e748e1)) (.leaf 0x6ea58db)) (.fork
      (.leaf 0x4ea4bc5) (.leaf 0xae42a283dccb38))) (.fork (.fork (.fork (.leaf 0x4bbc919)
      (.leaf 0x301cba72924a2b)) (.leaf 0x6ad9aac6a89a9840c4bfc)) (.fork (.leaf 0x6e7cefb)
      (.leaf 0x6908f063c08e873564c342fbcbad2e8c8c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d4674f) (.leaf 0x701cf6137d4dd12660915)) (.leaf 0xa876a0f)) (.fork
      (.leaf 0x17cd37d4d4b) (.leaf 0x161741fd0774059014))) (.fork (.fork (.leaf 0x12332c9ca59)
      (.leaf 0x2b9242a4e09376cd1931c09d7)) (.fork (.leaf 0x85c5095)
      (.leaf 0x40e101a405cea23a60a56293ca3528c48b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2eb0ba6) (.leaf 0xe032ccca34)) (.leaf 0x576d5bd)) (.fork (.leaf 0xddb31ccba3)
      (.leaf 0x5d797544068be3))) (.fork (.fork (.fork (.leaf 0xc5f263c8c9) (.leaf 0x10ab))
      (.leaf 0x9ac268899826388d7)) (.fork (.leaf 0x3a7ce95) (.leaf 0xeaa3a1cba628c4914230c8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x6ee5bb5) (.leaf 0x37b4b9d)) (.leaf 0x28af9d16711))
      (.fork (.leaf 0xf713824d0f) (.leaf 0x9d2a7489c98df4376c9d7))) (.fork (.fork (.leaf 0x353ca3b)
      (.leaf 0xe05)) (.fork (.leaf 0x17a1426501d)
      (.leaf 0x47a50753ff0ff43c64e983a50bda2f60bc42ee8b9c29c8a54293ca3a23848b9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x40cd02f) (.leaf 0xf733578d592ceca4923848b8)) (.leaf 0x86ee1a7))
      (.fork (.leaf 0x18ff315cbef) (.leaf 0x2ce6a8ae4553824ddb373cdc82ccca2a275c98e))) (.fork
      (.fork (.leaf 0x1aa5272c927) (.leaf 0x12e9)) (.fork (.leaf 0x27453d74f21) (.leaf
      (words [0xd72b5091e23708bf, 0xcbec2e74aea2b84a, 0xc18f023a1cd57347, 0x63c90f203c68f103,
      0xbae6ea18e2573919, 0x1bc26f01]))))) (.fork (.fork (.fork (.fork (.leaf 0x130102e4087)
      (.leaf 0x41e0e812924a2a)) (.leaf 0x59414e84e0121837809ab)) (.fork (.leaf 0x21bd3834d95)
      (.leaf 0xae0cf5f3a1ce0b380cddb3100b9c292498f))) (.fork (.fork (.leaf 0x62e4aa7)
      (.leaf 0x5189460517145a)) (.fork (.leaf 0xa8650a1) (.leaf 0xde331fcb9c))))))

/-- A part of `db6_5`. -/
def db6_5_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67) (.leaf 0x3a04d1929248e1))
      (.leaf 0x4cc531b)) (.fork (.leaf 0xa284b21) (.leaf 0x4c292ec3a58a5f))) (.fork (.fork (.fork
      (.leaf 0x2b71050c131) (.leaf 0x3dc8e813834c78)) (.leaf 0x5e417865df17723534912)) (.fork
      (.leaf 0x37fcdf5) (.leaf 0xe873438bc12eb4b9d2924a3124548e723248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18e063798dc63698d8) (.leaf 0x1eca48d92264880d7e2f00ba62e74a2a251c8c2))
      (.leaf 0x9d1e5db)) (.fork (.leaf 0x3194c5b)
      (.leaf 0xadd2b728c88f743da8f5d3828e08343cc573148b3a2c709d7))) (.fork (.fork
      (.leaf 0x2b97275c9a1) (.leaf 0x14f1)) (.fork (.leaf 0x15c14085013)
      (.leaf 0x18ec42310883c90f203a1cc4a30d4bf92bb0ace293ca35))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3c24f05) (.leaf 0xd96361cb9c)) (.leaf 0x7015a9d)) (.fork (.leaf 0x5d9cbe5)
      (.leaf 0x2cf6b3610b5))) (.fork (.fork (.fork (.leaf 0x59649b5) (.leaf 0xded))
      (.leaf 0x2920a3428a88b8)) (.fork (.leaf 0x23013d4cf09) (.leaf
      (words [0xeb2b84ad524508bf, 0x8d1f30fcba62e8ca, 0xa28e803588d4e352, 0x73c80f183c58ea83,
      0x1bbe5df907]))))) (.fork (.fork (.fork (.fork (.leaf 0x298c087)
      (.leaf 0x97325ca6fddbc46f09bb06eb90b1422107041a903b34608e0)) (.leaf 0x2f60bce2f10bba2e708c3))
      (.fork (.leaf 0x6ea4d6b) (.leaf 0xddb347c9d726388b9))) (.fork (.fork (.leaf 0x15012ca4a6b)
      (.leaf 0xb282c98b24)) (.fork (.leaf 0x25cd42dd083) (.leaf 0x420cd18)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x317cc5d) (.leaf 0x1eca4e35325)) (.leaf 0x64fd7d7))
      (.fork (.leaf 0x4284c69) (.leaf 0x974a46a37ac9b2))) (.fork (.fork (.fork (.leaf 0xf67271c8d7)
      (.leaf 0xff92ef0a48)) (.leaf 0x2ce2adeaa12a2a8f61)) (.fork (.leaf 0x16253c64eaf)
      (.leaf 0x3a1cd58347cc3d3014bf72fbcba62e8ca35230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x23128c4230e8c3230a) (.leaf 0x3a04de3343cb9d26d48d7)) (.leaf 0xadde8a1)) (.fork
      (.leaf 0x4dd4dd7) (.leaf 0x24898c7908c42090783dc4f093a1cddb311c8dc))) (.fork (.fork
      (.leaf 0xffd2974a49) (.leaf 0xf693d7cefb)) (.fork (.leaf 0x1a8342ad033)
      (.leaf 0x10783464c392e8c8c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x120047f91fc47e91f8) (.leaf 0x3a04d1928ac8e123088b8)) (.leaf 0x28c78c962df)) (.fork
      (.leaf 0x1bbb30fcc07) (.leaf 0x109c4260de2376cc603178c5c2650990))) (.fork (.fork
      (.leaf 0x8bdc9ab) (.leaf 0xe0)) (.fork (.leaf 0xb3dcf71)
      (.leaf 0xf0f3a1cd1f2b54a4924c891423208b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17c3050c0a3) (.leaf 0xa2fa8af74e10964250f723d58e8131e0c6431709b823848c2))
      (.leaf 0x1b9e68d98ce5d98ac5)) (.fork (.leaf 0x97b4e03) (.leaf 0x101437fcb9d27508e1))) (.fork
      (.fork (.leaf 0x6ebcad1) (.leaf 0x6e21b866e11b80)) (.fork (.leaf 0x520d1b5)
      (.leaf 0x1ecb3dccee7))))))

/-- A part of `db6_5`. -/
def db6_5_12 : Bank ℕ :=
  .fork db6_5_10 db6_5_11

/-- A part of `db6_5`. -/
def db6_5_13 : Bank ℕ :=
  .fork db6_5_9 db6_5_12

/-- A part of `db6_5`. -/
def db6_5_14 : Bank ℕ :=
  .fork db6_5_6 db6_5_13

/-- A part of `db6_5`. -/
def db6_5_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x1d6c48e51cb))
      (.leaf 0x177f477d185)) (.fork (.leaf 0x1d692c74aa9) (.leaf 0x8c223068c12300))) (.fork (.fork
      (.fork (.leaf 0x1a4103cc0b9) (.leaf 0xf733d58e0937b4d0e)) (.leaf 0x6fa1a8064617b0)) (.fork
      (.leaf 0x9d4ce03) (.leaf 0x3dd0f6a3d80f5c3a04e0a293c9d2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4cb532b) (.leaf 0x3800d192e9cb3b23848b8)) (.leaf 0x2cfd8c962fd)) (.fork
      (.leaf 0x705cc07) (.leaf 0xa8a275c97c648c8c90f733a1cddb2eb4ae2275c8dc))) (.fork (.fork
      (.leaf 0x923c9d7) (.leaf 0xfe)) (.fork (.leaf 0x118f409cff5) (.leaf
      (words [0x4928eca2b27408bf, 0x8c002fb0be22e98a, 0x820d5530f4c06300, 0xa4078f703a1ce0c3,
      0x5f797ce40f903])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x353cd4d)
      (.leaf 0x1eca2744945)) (.leaf 0x6fe57c1)) (.fork (.leaf 0x4734bc1) (.leaf 0x164e58c0ead)))
      (.fork (.fork (.fork (.leaf 0x1097263c8e7) (.leaf 0x3438ba72e70a3423808c2))
      (.leaf 0x2cf8b342ca8b20293ca30)) (.fork (.leaf 0x5f04f55)
      (.leaf 0x10293a00d1f315cc3c30d4c073010bf62e8ca4928d4a2b24508bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x922e489)
      (.leaf 0x2a24a88a8baa2e28a6a2810a73740d0f31c09d026f49ae265498c23808d7)) (.leaf 0xb3d68bd))
      (.fork (.leaf 0x545ce0f) (.leaf 0xb3de71f4280f583c9cddb31f8c7c))) (.fork (.fork
      (.leaf 0x2ca4a4f) (.leaf 0xeac3a60a6a29548d7)) (.fork (.leaf 0x1bcf422d03f)
      (.leaf 0x20353d60f563bc4ee5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b44acb)
      (.leaf 0xf73383cd0e)) (.leaf 0x57f548d)) (.fork (.leaf 0xb3dcb3b) (.leaf 0x1a4a6388ad9)))
      (.fork (.fork (.fork (.leaf 0xaa924f48bf) (.leaf 0xf733d58e8127588d6))
      (.leaf 0x9c4a5aa910a2da370c98a)) (.fork (.leaf 0x108b3c9ce87) (.leaf 0x3a1ca2a23088b8))))
      (.fork (.fork (.fork (.fork (.leaf 0x652d949)
      (.leaf 0x103835b0d623560c043000bc02960a5723808d723088b9)) (.leaf 0x97265bf)) (.fork
      (.leaf 0xae14c6f) (.leaf
      (words [0x8737e0ddb31189d7, 0xf663c90f203c24e, 0x299096423908c41e, 0x4a29a8a09c990aa4,
      0x2b84addab7])))) (.fork (.fork (.leaf 0x26f49b3) (.leaf 0x14ff)) (.fork (.leaf 0x57fd013)
      (.leaf 0x422d08140f103240a101e3a00d683528d1f3450c352e98a3523848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3d84f5f) (.leaf 0x119e40f10383fe4a5723808d7)) (.leaf 0x25c96a25a57))
      (.fork (.leaf 0x178f315cbe7) (.leaf 0x4238f263158aee))) (.fork (.fork (.leaf 0x17a12634919)
      (.leaf 0xeee3618ab625380e1)) (.fork (.leaf 0x24733d7cf0d)
      (.leaf 0x3a1cd58347cd0e3118ba72e8cad829248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a6c087) (.leaf 0x6f01bb66971a5a64097bf42d90b040f103a40c8e8135bcd18))
      (.leaf 0x15c251692f24628921)) (.fork (.leaf 0x1c0137c4d6b) (.leaf 0xe0b3788ddb275c98e)))
      (.fork (.fork (.leaf 0x162f2bb4a75) (.leaf 0xf603d78f5c)) (.fork (.leaf 0x9ce508f)
      (.leaf 0xe0e37c0b9d))))))

/-- A part of `db6_5`. -/
def db6_5_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9a9) (.leaf 0x2a0d5f157a4))
      (.leaf 0x542d39d)) (.fork (.leaf 0x24732c94ad7) (.leaf 0x57e11c0362094f))) (.fork (.fork
      (.fork (.leaf 0x232105840f3) (.leaf 0x10973d70e813830e0231e0ba627509cb26d88e1))
      (.leaf 0x218e8099ebe7558c7d)) (.fork (.leaf 0x2b7937bcddb) (.leaf
      (words [0xad28c493324a48c9, 0x4bf92f68bd82ee8b, 0xd6a35a0d60300, 0x8461918040ed00a4,
      0x56f95b]))))) (.fork (.fork (.fork (.fork (.leaf 0x162e58b162a58a1626)
      (.leaf 0xd192e70b3b2b108b8)) (.leaf 0x2a29922644d)) (.fork (.leaf 0x25b13184c49)
      (.leaf 0x2454429d08c42210783a1cddb370cc5b31008c3))) (.fork (.fork (.leaf 0x267c995)
      (.leaf 0x217b)) (.fork (.leaf 0x134b41e5001)
      (.leaf 0xeaf3a5ce8b3a1cd1f3438c352e9cad62b5093224508b8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x383ce0d) (.leaf 0x24c8914235c8b8)) (.leaf 0x63158b3)) (.fork
      (.leaf 0x15c12fa4bdb) (.leaf 0x193c64c9029))) (.fork (.fork (.fork (.leaf 0x4e949cb)
      (.leaf 0x2f68b9d)) (.leaf 0x97c25e697725d24204c46)) (.fork (.leaf 0x1d773d9cedb)
      (.leaf 0x18e5573918d4204f193aa0c49)))) (.fork (.fork (.fork (.fork (.leaf 0xa88ea1f)
      (.leaf 0xd182e9c9d223848d6230c8b8)) (.leaf 0xb3deb97)) (.fork (.leaf 0x63f4d59)
      (.leaf 0x42c8ddb347cc7f2e749d726388b8))) (.fork (.fork (.leaf 0x13592ba4a5d)
      (.leaf 0xadd2b7242c109c3d78f543830e0937e0ddb3464c78)) (.fork (.leaf 0x8c1d071)
      (.leaf 0x5ec17a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f9cbe5)
      (.leaf 0x3794d0e)) (.leaf 0x1bbb585d5df)) (.fork (.leaf 0xf0d30f4ba7)
      (.leaf 0x2bb8ad028d48be))) (.fork (.fork (.fork (.leaf 0x3744999)
      (.leaf 0x8c8a31e41c4f733c18f02)) (.leaf 0x5ef97b45ea97a0)) (.fork (.leaf 0x13ab3dcce97)
      (.leaf 0x10814028ff5312cbbe2e748c3)))) (.fork (.fork (.fork (.fork (.leaf 0x75cdd6f)
      (.leaf 0x4259092346099123808c2)) (.leaf 0x2a159d1671d)) (.fork (.leaf 0x10993714d1f)
      (.leaf 0x28c2a2f8e0f376cdcd31e899026388d7))) (.fork (.fork (.leaf 0xe032ccca3b)
      (.leaf 0xb3bace942d0c78)) (.fork (.leaf 0x18db41ad025)
      (.leaf 0x35b0d4e347cbac2e70a3428ac8c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x42610964251092) (.leaf 0x166e40510103dc4e082cc4b252960a4828d49d327048b8))
      (.leaf 0x9756305)) (.fork (.leaf 0x1a533104bfb) (.leaf 0xb39ab73a8ae4553824ddb275c98e)))
      (.fork (.fork (.leaf 0x251493b) (.leaf 0x1035)) (.fork (.leaf 0xa2f4f6b)
      (.leaf 0x6edd61740f8c073008ad724dc932247c8e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14b90424091) (.leaf 0x3ddcd0e2ce89d2)) (.leaf 0xc022fe0bee2f90a2b)) (.fork
      (.leaf 0x8c7ce0b) (.leaf 0x8bf22f68ba22de42dcddb311cc352e9c98f))) (.fork (.fork
      (.leaf 0x64ecb29) (.leaf 0x593164a5921646)) (.fork (.leaf 0xb3650b7)
      (.leaf 0x1d6d3da4edd))))))

/-- A part of `db6_5`. -/
def db6_5_17 : Bank ℕ :=
  .fork db6_5_15 db6_5_16

/-- A part of `db6_5`. -/
def db6_5_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927) (.leaf 0x190242cd031))
      (.leaf 0x21b148e51cb)) (.fork (.leaf 0x21bb2cfcac7) (.leaf 0xa86aa18a852a12))) (.fork (.fork
      (.fork (.leaf 0x1d63050c0cb) (.leaf 0x2b9642d10963dd0f723dc0e8138309d226788d6))
      (.leaf 0x3bf8ef43ba8ee03a18bad)) (.fork (.leaf 0x28c7383cdc5)
      (.leaf 0x40e901d3fe4ea22e9ca4f28d4a3123248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c653114c253014be) (.leaf 0x1a9464b0f673bf0e0e3834e0837f8df73464b212b14a34))
      (.leaf 0x9cbe465)) (.fork (.leaf 0x8c04c35) (.leaf 0x10a7382cddb370cba7275c8dc))) (.fork
      (.fork (.leaf 0x268498d) (.leaf 0x18f1)) (.fork (.leaf 0x11fd4264ff9)
      (.leaf 0x3c88ea93a84e973a2ce87347cd0e3148ba72ba8ad6293ca2b23848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3748dd03738dcc) (.leaf 0xf7237bcb9d28d08e0)) (.leaf 0x692d8e3)) (.fork
      (.leaf 0x13493104bc9) (.leaf 0xb39a8ae3d7cb26))) (.fork (.fork (.fork (.leaf 0x48c49c1)
      (.leaf 0x10323018ba728ac8c2)) (.leaf 0x5f817d65f317c24074be2)) (.fork (.leaf 0x6a54f55)
      (.leaf 0x10293a00d1f30f4c072fd8ba62e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27369cd27329cc272e) (.leaf 0x407901a3544d182e708e0)) (.leaf 0xb3dea29)) (.fork
      (.leaf 0x5e54d4f) (.leaf 0x22d941b0c34))) (.fork (.fork (.leaf 0x481ca55)
      (.leaf 0xae4eb7d9154e0937e49d0)) (.fork (.leaf 0x7ad50ab)
      (.leaf 0x102f40590143fd8e982958a55293ca3528c48b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2cecb39) (.leaf 0xc532bbca2a)) (.leaf 0x54154f3)) (.fork (.leaf 0x3154ba3)
      (.leaf 0x3bf8ee03a18bad))) (.fork (.fork (.fork (.leaf 0x24fc8c9) (.leaf 0x3a04ba62c708d6))
      (.leaf 0x9d625f0922232038249d0)) (.fork (.leaf 0x4824e91)
      (.leaf 0xeaa3a1cd1f2f44ba628c4914230c8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x6ad5ab1)
      (.leaf 0xa4828a89ae26b09a226608d7)) (.leaf 0x9cde711)) (.fork (.leaf 0xf5337acd0f)
      (.leaf 0x8ba10a7427d06e41b0f04376cc34))) (.fork (.fork (.leaf 0xc572baca31) (.leaf 0x28c1))
      (.fork (.leaf 0x177f41dd01d) (.leaf 0x108341b4d1e314cc4930f4c392f6c8e1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x408501d) (.leaf 0x2057)) (.leaf 0x761dd69)) (.fork
      (.leaf 0x18ef311cbed) (.leaf 0x4250e09376c9d7))) (.fork (.fork (.leaf 0x6984927)
      (.leaf 0x90)) (.fork (.leaf 0x27393d4cf23) (.leaf 0xe87347cba329248b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x121904e407b) (.leaf 0x3a04d1829208d7)) (.leaf 0x58b94c64d791f6))
      (.fork (.leaf 0x20513824d87) (.leaf 0x3830e0a3808ddb346498f))) (.fork (.fork
      (.leaf 0x5e5caed) (.leaf 0x4cd93344cc9330)) (.fork (.leaf 0xa2fd099) (.leaf 0x2bb4a34))))))

/-- A part of `db6_5`. -/
def db6_5_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a53) (.leaf 0x27548e0))
      (.leaf 0x18ff4d6d2fb)) (.fork (.leaf 0x27472c9caeb) (.leaf 0x35b8d503450a3b))) (.fork (.fork
      (.fork (.leaf 0x28b5056411b) (.leaf 0x3a04e0331e09d426d88e1)) (.leaf 0x47d91ec47891d8))
      (.fork (.leaf 0x2cf7382cde7) (.leaf 0xe873530c002f88bc12eb0ba32958a52293ca3124508c9))))
      (.fork (.fork (.fork (.fork (.leaf 0x17d25f417ce5f317ca)
      (.leaf 0xf54382cdf53460ba62ce4a4928d09d7230c8b8)) (.leaf 0x9226473)) (.fork (.leaf 0x9ce4c53)
      (.leaf 0x28c44264f743da8ddb370cc342e709d7))) (.fork (.fork (.leaf 0x2b7b26fc9a3)
      (.leaf 0x22ed)) (.fork (.leaf 0x14df429d007) (.leaf
      (words [0x2b24cc91423848bf, 0xacc2950a4f28d4a, 0xd4bd82ee8ba72e7, 0x42050753c64ea23,
      0x18e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bccef1)
      (.leaf 0x409cbf72fb8ba72c68a48)) (.leaf 0x6edda4b)) (.fork (.leaf 0x59dcbdb)
      (.leaf 0xa8aaa0c4284c66))) (.fork (.fork (.fork (.leaf 0x575c931) (.leaf 0xf5d2aa093c))
      (.leaf 0xb3facf4b3aace042c4c7e)) (.fork (.leaf 0x8bf4f07)
      (.leaf 0x3c98f043a1cd6e35b0d623560d1f343cc4930d0bad2e8caec2b88ad729248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x248c0af) (.leaf 0x103f3a04d613460a4828d48b8)) (.leaf 0xb3decf1))
      (.fork (.leaf 0x1a9337acd5f) (.leaf 0x42d8ddb347c9d726388b8))) (.fork (.fork
      (.leaf 0x532ca67) (.leaf 0x9c026f89bc)) (.fork (.leaf 0x25b5427507f) (.leaf 0x31a4ba6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x315cc51) (.leaf 0xbdb29dca2a))
      (.leaf 0x638d77f)) (.fork (.leaf 0x41e4c41) (.leaf 0x9c7a2e63734996))) (.fork (.fork (.fork
      (.leaf 0x268c8dd) (.leaf 0x106e41b106a30d0a48)) (.leaf 0xb37ab76a83a8a63d54b1e)) (.fork
      (.leaf 0x15ed3b94ea9) (.leaf 0x6950f263a00d583538d152e98a3524508bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x22ea8ba22e68b922e2) (.leaf 0x3dace01378cd0e271c8d7)) (.leaf 0xa8768bb))
      (.fork (.leaf 0x4bb4d4d) (.leaf 0x2a1d37f89c6))) (.fork (.fork (.leaf 0x3dacb33)
      (.leaf 0x59d965857f95e04040ffe3fd0eac3aa4e872f64bc72cfcb1d2960a4e28ac8bf)) (.fork
      (.leaf 0x1a5541fd033) (.leaf 0x347cc523140c3630d0c322eb4a31))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x11d847591d447491d0)
      (.leaf 0x3d9cf5f3d54efc3bc8ee83b78e093800dec3464b9c2c94a34)) (.leaf 0x28a58c062e1)) (.fork
      (.leaf 0x1baf30e4c05) (.leaf
      (words [0xc126b88e1235c8b9, 0x4c5e3150b252c709, 0xd50ddb31f0c7231c, 0x8a28231e3d78f563,
      0xce8b39ab76add28a, 0x2])))) (.fork (.fork (.leaf 0x21b5272495f) (.leaf 0x132f)) (.fork
      (.leaf 0xb364f59) (.leaf 0xd1f3018c0224d8932)))) (.fork (.fork (.fork (.fork
      (.leaf 0x175d03840a3) (.leaf 0xe0e3438b9d2c709b4)) (.leaf 0x15d657315c256e0a75)) (.fork
      (.leaf 0x9764def) (.leaf 0x3544d1f2f90914))) (.fork (.fork (.leaf 0x6e1caa9)
      (.leaf 0x6949a506931a4a)) (.fork (.leaf 0x5165189) (.leaf 0x80e5ecb))))))

/-- A part of `db6_5`. -/
def db6_5_20 : Bank ℕ :=
  .fork db6_5_18 db6_5_19

/-- A part of `db6_5`. -/
def db6_5_21 : Bank ℕ :=
  .fork db6_5_17 db6_5_20

/-- A part of `db6_5`. -/
def db6_5_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88b8) (.leaf 0x17a5429d039))
      (.leaf 0x1a53477d19d)) (.fork (.leaf 0x804cab7) (.leaf 0x978a5e097725da))) (.fork (.fork
      (.fork (.leaf 0x1bbd04240c1) (.leaf 0x109842590943a04c78)) (.leaf 0x1c166ab99465f78b3d))
      (.fork (.leaf 0x28a137b4dc9) (.leaf 0x100a4000bdb2ee88e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4ebd3a9) (.leaf 0x6344ab12564947235c8b8)) (.leaf 0x8c7e319)) (.fork
      (.leaf 0x30f4c33) (.leaf 0x92250a7376cdc33460b3a275c8dc))) (.fork (.fork (.leaf 0x9c4498f)
      (.leaf 0x1629)) (.fork (.leaf 0x46dcff5)
      (.leaf 0x6ed18e45e217745dc0f0c3aa0e8a35b0d683560d512b5c8bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35e0d7635d0d72) (.leaf 0x1d6c48bd1ad)) (.leaf 0x2b7b5f3d7af)) (.fork
      (.leaf 0x48bcbbd) (.leaf 0x24549128f11))) (.fork (.fork (.fork (.leaf 0x4604919)
      (.leaf 0x1a7442dd01c4068d6a31c8c022e9ca2b24548c2)) (.leaf 0x490123648b12223fe4bba)) (.fork
      (.leaf 0x63ecf23) (.leaf
      (words [0x4928d4a2b24c88bf, 0x8c002fd8be62e8ca, 0x560c3d30e4c34301, 0xe4068e8035b8d623,
      0x78e420903a40a101, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x25e297825de97725da)
      (.leaf 0x3a04d0f26f08d7)) (.leaf 0xadeea13)) (.fork (.leaf 0x59dce0b)
      (.leaf 0x108c41b9014382cdf5343cb9d27289b826d88d6230c8b8))) (.fork (.fork (.leaf 0x4694a59)
      (.leaf 0x10b442a90963a04999)) (.fork (.leaf 0x704d03f)
      (.leaf 0x15dc57595c8571947651d146251811a4467903f409d017)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c80b1e2c70b1a) (.leaf 0x2f748c2)) (.leaf 0x1a63531d46d)) (.fork
      (.leaf 0xd512f94ba3) (.leaf 0x70197ce3d78b25))) (.fork (.fork (.fork (.leaf 0xb3b275c8bf)
      (.leaf 0xae32b8aa2f28ba3d58dff37acdd72c689c926cc9a826288d6)) (.leaf 0x9cd25cc91922fc378c9ac))
      (.fork (.leaf 0x464ce91) (.leaf 0x4048ff52f78bda2f00bbc239c8c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a666991a626981a5e)
      (.leaf 0x10063fe4ff63fc8f723ab8bde2f6cbce2ef0b202970a34274c8b9)) (.leaf 0x97965d3)) (.fork
      (.leaf 0x352cd0f) (.leaf 0x9d2a7489c98f223a1cdf4376c9d7))) (.fork (.fork (.leaf 0xbdb29dca31)
      (.leaf 0x163)) (.fork (.leaf 0x59cd017) (.leaf 0x108d3148c50))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x40090003ff8ffc) (.leaf 0xb3decdc)) (.leaf 0x6f1dbc3)) (.fork
      (.leaf 0x5f7cbe7) (.leaf 0x2b7cade8f61))) (.fork (.fork (.leaf 0x18d1256491d)
      (.leaf 0xf5837c0b2026e0143)) (.fork (.leaf 0x25e53da4f1b) (.leaf
      (words [0xd82924a3528ac930, 0xcd143100bad2bb0a, 0x1e0ea83a28e8735a, 0x85e0177e5dd97704,
      0xa425e5178e5e2978, 0x6f11ba86951]))))) (.fork (.fork (.fork (.fork (.leaf 0x21407b)
      (.leaf 0xedf3a04e012e9cb312c948d6)) (.leaf 0x57c948a4c891ba3608947)) (.fork
      (.leaf 0x1d6d37d4d73) (.leaf 0x3a1ce0f37d4d0f2ba8acc2924a3b23708bf))) (.fork (.fork
      (.leaf 0x5d9cac7) (.leaf 0x47391cc47291c6)) (.fork (.leaf 0xa285093) (.leaf 0xc5d26448c2))))))

/-- A part of `db6_5`. -/
def db6_5_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x272c9c7) (.leaf 0x103b24dc8e0))
      (.leaf 0x58ad35b)) (.fork (.leaf 0x25db2c94ae1) (.leaf 0x53c938a37a89b9))) (.fork (.fork
      (.fork (.leaf 0x25df053c109) (.leaf 0x10973a04c782e988e1)) (.leaf 0xc543128c4030d8b9d))
      (.fork (.leaf 0x2b97383cdd9) (.leaf 0xf703d48c063000bac2924a31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5e0577f) (.leaf 0x3dd0f703d70f553a04ba62cf0a49)) (.leaf 0x2b939226455))
      (.fork (.leaf 0x9794c47) (.leaf 0x28c2a2fa8ae42590943dd0f713da8df037b0dc330d0b9c275c8bf)))
      (.fork (.fork (.leaf 0x2a1d271c997) (.leaf 0x245f)) (.fork (.leaf 0x146540c5007)
      (.leaf 0x108c41e0e8b3a1ce0c3808d1530d4ba72e70ad7293ca3528ac8e123748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a8cea1) (.leaf 0x35a0d4a3460d0f2e9cb9c2924a2b23088b8))
      (.leaf 0x63f58e3)) (.fork (.leaf 0x57fcbdf) (.leaf 0x922a46c41dcc3e))) (.fork (.fork (.fork
      (.leaf 0x534c995) (.leaf 0xe0137dcd93)) (.leaf 0x28bea2d28aaa281097)) (.fork
      (.leaf 0x21a13d54eff) (.leaf 0x4094bf1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b96ae52b92ae42b8e) (.leaf 0xd183438ba72920a3527488b8)) (.leaf 0xae46b87)) (.fork
      (.leaf 0x691cd63) (.leaf 0x42d8de4376cd1f31fc9d726388b8))) (.fork (.fork (.leaf 0x5164a6b)
      (.leaf 0x28c2a2f9097)) (.fork (.leaf 0x2455429d079) (.leaf 0x80d1ecb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x301cc03) (.leaf 0xd592fc4b9c)) (.leaf 0x25dd599561f))
      (.fork (.leaf 0x4004bc9) (.leaf 0x63e98dc355491e))) (.fork (.fork (.fork (.leaf 0x3a8c8dd)
      (.leaf 0xff83fd8ff4)) (.leaf 0x918a458913a4443c3cad6)) (.fork (.leaf 0x5364ea3) (.leaf
      (words [0xcc2954a35230c8bf, 0x8bda2e8caea2b40a, 0xbf72fc0be62f8, 0xc3aacd1f30f4c043,
      0x2ea40a10164048f0, 0x715d657215be56e1, 0x57]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2042810203e80f203a) (.leaf 0x3834d192e74a49)) (.leaf 0x2cfd9d76737)) (.fork
      (.leaf 0x467cd6f) (.leaf 0x2b96ae52489915506e3dd0f603d58f223c60d0f3148ad4))) (.fork (.fork
      (.leaf 0x3bccabb) (.leaf 0x3fd0e9e3a1cbce2cfcb1d2998a5829248bf)) (.fork (.leaf 0x64f5025)
      (.leaf 0xe87347cba3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x42dd0b3)
      (.leaf 0x3dc4ee1383cded3460b3b23808c3)) (.leaf 0x9cfe301)) (.fork (.leaf 0x1a8331ccbfb)
      (.leaf 0x42c8c7a268899826388d7))) (.fork (.fork (.leaf 0x1ecd26d4947) (.leaf 0xd6)) (.fork
      (.leaf 0xa894f6b) (.leaf 0xe87347cba729248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x160103a4099) (.leaf 0x3dacf603d58e0d3438b3a2c709d6))
      (.leaf 0x468119646311823a28a55)) (.fork (.leaf 0x91f4dff)
      (.leaf 0x25bd4264ddb31bcc562eb498f))) (.fork (.fork (.leaf 0x692cad7)
      (.leaf 0x63318ca63198c4)) (.fork (.leaf 0x4c2d19f) (.leaf 0xff93a34e80))))))

/-- A part of `db6_5`. -/
def db6_5_24 : Bank ℕ :=
  .fork db6_5_22 db6_5_23

/-- A part of `db6_5`. -/
def db6_5_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x263c98b) (.leaf 0x649d903))
      (.leaf 0x48f5229)) (.fork (.leaf 0x230f2c9cacd) (.leaf 0x4058ff834788e1))) (.fork (.fork
      (.fork (.leaf 0x215303fc0e9) (.leaf 0x3a04e0c2e988d7)) (.leaf 0x5da175e5d5174a4068be9))
      (.fork (.leaf 0x2a1937e4dd1) (.leaf 0x11a4467903f3558c072fbcbdc2f60bbe2ef0bba28c491f))))
      (.fork (.fork (.fork (.fork (.leaf 0x572d5c5) (.leaf 0x40f10323008ba72e70a2b24d093023808c2))
      (.leaf 0x9156449)) (.fork (.leaf 0x244b31a4c3f) (.leaf 0x108c3154c3823588b8))) (.fork (.fork
      (.leaf 0x28b1270498f) (.leaf 0x22db)) (.fork (.leaf 0x12f3409cffd)
      (.leaf 0x3aa4e8b3a1cd1f3438ad624c891423748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c4ded) (.leaf 0xe0237b4bd82ee8b9d26d88e1)) (.leaf 0x6efd8ed)) (.fork
      (.leaf 0x5224bd3) (.leaf 0x139c4e49001))) (.fork (.fork (.fork (.leaf 0x4c94951)
      (.leaf 0xc7d)) (.leaf 0x7ba9ee07b59ecc)) (.fork (.leaf 0x6f1cf27)
      (.leaf 0x17883c98e8035b8d593124c002fd8be62f90be22e98a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa2ce8ad) (.leaf 0x3a04d0f29248c2)) (.leaf 0xa8b6a13)) (.fork (.leaf 0x18b535d4d57)
      (.leaf 0xf60376c9d727209bc262c8e1))) (.fork (.fork (.leaf 0x12432cfca59)
      (.leaf 0x275a9d5908a3dcce873824d1f343cc5330e4c342ce4b202ba88dc)) (.fork (.leaf 0x22e1426506d)
      (.leaf 0x515530f40fd01e40690123fd08e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f28bc82f18bc4) (.leaf 0xde731ecb9c)) (.leaf 0x576d5c7)) (.fork (.leaf 0xe912ef4bad)
      (.leaf 0x6e59b8c40e0c01))) (.fork (.fork (.fork (.leaf 0xc7f26ac8c9) (.leaf 0xff3))
      (.leaf 0x31f8c7431a8c602eb4a30)) (.fork (.leaf 0x13313be4e95) (.leaf 0x10164040bdd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6f7dbdd) (.leaf 0x3dacdfe2cc08b9)) (.leaf 0x28bf9d7e717))
      (.fork (.leaf 0x10213534d1f) (.leaf 0x3c9cd0f314cc3c))) (.fork (.fork (.leaf 0xd8b2aeca3b)
      (.leaf 0x1aa9)) (.fork (.leaf 0x17bf42d501f) (.leaf 0x3fd0eaa3a88bbc29c8a702950a52)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x41b506b)
      (.leaf 0x139a4e612303dacf5d3ab0ea83a60e8e3a30e8a3a04b2529208b8)) (.leaf 0x91be301)) (.fork
      (.leaf 0x191d31ccbf1) (.leaf 0xae46b73a3168a942090783824e0237e0ddb3464b1d29249d7))) (.fork
      (.fork (.leaf 0x6eec937) (.leaf 0x102b)) (.fork (.leaf 0x27553da4f27) (.leaf
      (words [0xea2b7cad7235c8bf, 0xbc82ef8ba72e74a, 0xe873100bec2f7, 0x64619180406d00a4,
      0x45651512ee4bb119, 0xb18da57395be56e1, 0x1bb663f18f863]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1361046c087) (.leaf 0xadc8f763a04dec31e0c6e3168b1c2c689b4))
      (.leaf 0x59a95024e6923237e89bf)) (.fork (.leaf 0x8bccddb) (.leaf 0x9d5e48e9230f723828ad7)))
      (.fork (.fork (.leaf 0x637cad1) (.leaf 0x53694d853514d2)) (.fork (.leaf 0x42c50a7)
      (.leaf 0x29d48b8))))))

/-- A part of `db6_5`. -/
def db6_5_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa0aa62a90aa2) (.leaf 0x3ab48d6))
      (.leaf 0x4d6534f)) (.fork (.leaf 0xa84cb25) (.leaf 0x15d656e0a75))) (.fork (.fork (.fork
      (.leaf 0x534143) (.leaf 0x2ce73dccf563a049d627548d6)) (.leaf 0x63e98f063998dc355c91e)) (.fork
      (.leaf 0x10013a64e87) (.leaf 0x13083004bcf2e74937)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63f58f9) (.leaf 0x7b28ded2e98b9d28a88c2)) (.leaf 0x28a997665ad)) (.fork
      (.leaf 0xa2e4c5d) (.leaf 0x8c3ce0a376cdc331489d7))) (.fork (.fork (.leaf 0x2ce726fc9ab)
      (.leaf 0x2303)) (.fork (.leaf 0x15c7409d013) (.leaf 0x3c64e903a38c472eecba7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c6cf17) (.leaf 0x420cc392e708c3)) (.leaf 0x692da45))
      (.fork (.leaf 0x177730e4be7) (.leaf 0x4070d4c2f90914))) (.fork (.fork (.leaf 0x59f49d5)
      (.leaf 0x3a18d1e29388e6)) (.fork (.leaf 0x231b3dacf09)
      (.leaf 0x40e103240c0c062fe8ba72924a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x2f2c087)
      (.leaf 0x10983798d573460d0e3170bf72e98acc28d4a2a)) (.leaf 0xeac3a88e983a388d7)) (.fork
      (.leaf 0x6f0cd6d) (.leaf 0xddb347cc7a275c98e))) (.fork (.fork (.leaf 0x5724a77)
      (.leaf 0xc683198c64)) (.fork (.leaf 0x2711426508b) (.leaf 0xf263c208d7)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31c4c6f) (.leaf 0x815deca)) (.leaf 0x6955787)) (.fork
      (.leaf 0x11892fa4bbd) (.leaf 0x25da91c8df9))) (.fork (.fork (.fork (.leaf 0x402c8e7)
      (.leaf 0x343cba628a88c2)) (.leaf 0xb3eab92a8aa8c23dc4b3a)) (.fork (.leaf 0x166f3d9cea9)
      (.leaf 0x40bcbfb)))) (.fork (.fork (.fork (.fork (.leaf 0x2448911a444910a440)
      (.leaf 0xe813788dd13460c7c31c8b9c28a89ae235c8b9)) (.leaf 0xae168bb)) (.fork (.leaf 0x4ebce0f)
      (.leaf 0x274a8c48f723d48f093a00de2376c9d7262c8e0))) (.fork (.fork (.leaf 0x40cca4f) (.leaf
      (words [0x3124f88d7230c8bf, 0xcb9c29dca5f2938a, 0xa1cd0e2f70bce2f1, 0xc3bc8ee83b78e9e3,
      0x5fe4c48ffe3fd0ef, 0x1]))) (.fork (.leaf 0x6e7d03b) (.leaf 0x106c41a8c37))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x48e5237) (.leaf 0xe803464d0e2e70b3b23588b8))
      (.leaf 0x2a2d8c9e2e9)) (.fork (.leaf 0x1bc7314cc07) (.leaf
      (words [0xd8275c9c726548dc, 0x8ddb3460c652e98a, 0x1a8f733d64e8037f, 0xfadce8b642dd0a74,
      0x2cf])))) (.fork (.fork (.leaf 0x8c7c9d5) (.leaf 0x15f5)) (.fork (.leaf 0x3dccf55)
      (.leaf 0x1bcd6f0578d57715d656e14724c291804228f223a1cd0e2e98ae12b548bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18cf03a40af) (.leaf 0x4250f743d58e8131e0c5c2cec9b9266098e))
      (.leaf 0x6ed9a4e639977e3c38ad7)) (.fork (.leaf 0x9c5cdc9)
      (.leaf 0x64f0d5f2e74b3c2c78a4928ec9c123848bf))) (.fork (.fork (.leaf 0x6f1caef)
      (.leaf 0x7029c087019c04)) (.fork (.leaf 0x544d243) (.leaf 0x75b5d65))))))

/-- A part of `db6_5`. -/
def db6_5_27 : Bank ℕ :=
  .fork db6_5_25 db6_5_26

/-- A part of `db6_5`. -/
def db6_5_28 : Bank ℕ :=
  .fork db6_5_24 db6_5_27

/-- A part of `db6_5`. -/
def db6_5_29 : Bank ℕ :=
  .fork db6_5_21 db6_5_28

/-- A part of `db6_5`. -/
def db6_5_30 : Bank ℕ :=
  .fork db6_5_14 db6_5_29

/-- A part of `db6_5`. -/
def db6_5_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0x811dd6d))
      (.leaf 0x4665185)) (.fork (.leaf 0x74e4aa5) (.leaf 0x8b822de8b722d8))) (.fork (.fork (.fork
      (.leaf 0x1a19032c0b9) (.leaf 0x3dd0f723d58e8137b8b3a27589b626d08e1))
      (.leaf 0x1bc669798f65e38aed)) (.fork (.leaf 0x9cfcdf1) (.leaf 0x2e749cb27048c9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4c5d315) (.leaf 0x3d7cdf73464b9c2924a3428ac8b8))
      (.leaf 0x2cf58c762fb)) (.fork (.leaf 0x701cc03)
      (.leaf 0x429cf733c9ce81383cddb370cd1f31f0c7a275c99826548d7))) (.fork (.fork (.leaf 0x91cc9c1)
      (.leaf 0x1bab)) (.fork (.leaf 0x11814074ff9) (.leaf 0xe87347cad529248b8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x347cd19) (.leaf 0x1d6c2cc4ac3)) (.leaf 0x6f1d78f)) (.fork
      (.leaf 0x46bcbc1) (.leaf 0x42d90983a1ca4e))) (.fork (.fork (.fork (.leaf 0x41ac8e1)
      (.leaf 0x10a93438c042fa0be62e9cb9c268491823588c2)) (.leaf 0x27589cc27089b8239c8c8)) (.fork
      (.leaf 0x5e1cf17) (.leaf 0x6ee9ba8695107840ecd583538ad52924a35)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2484920a48091fa47c) (.leaf 0x10b34280e813460c7229248e0)) (.leaf 0xb3868a1))
      (.fork (.leaf 0x53ecdf9) (.leaf 0x2bb0ae82b88ade2b38aca28d48b8))) (.fork (.fork
      (.leaf 0x108f2baca4f) (.leaf
      (words [0x2b26d095c235c8bf, 0x8b1c2b1ca5f2924a, 0x628d8035d8d152c7, 0x93a1cdee3650d923,
      0x3123bf0ee83b78e9, 0x13304c51]))) (.fork (.leaf 0x1bc1420503b)
      (.leaf 0x814db8c68f1a3a63518d25d50f70365cd873010be62cf0abb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b14ac3) (.leaf 0x3d64d0e2c709b4)) (.leaf 0x571545d)) (.fork
      (.leaf 0xb364b1f) (.leaf 0x6ed977e3c38ad5))) (.fork (.fork (.fork (.leaf 0x24848bf)
      (.leaf 0x2b794250dc427589a1263898a)) (.leaf 0x6f29bc06ed9bac35ac932)) (.fork
      (.leaf 0x10753c34e81) (.leaf 0x13054bd519340a50133c20f023a84e873584d19345492823988dc))))
      (.fork (.fork (.fork (.fork (.leaf 0x193a64e193664d1932) (.leaf 0x380cded3464bda2e98b9d))
      (.leaf 0x2a2d97d65bb)) (.fork (.leaf 0xa8a4c65)
      (.leaf 0x96fe45542a90783c98f223c80f04343cc523118aea))) (.fork (.fork (.leaf 0x2cfd275c9ad)
      (.leaf 0xdfb)) (.fork (.leaf 0x15df40ed017)
      (.leaf 0x108e3a1cd6c35a0d623560d1f3450ba7293ca2b24a88e1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d64f57) (.leaf 0x1b805d20ee03a04ba62a98a2b)) (.leaf 0x699da4b)) (.fork
      (.leaf 0x178f315cbe5) (.leaf 0x41c0f0830e0ad0))) (.fork (.fork (.leaf 0x5e24915)
      (.leaf 0x103e35b8c0624d80c1)) (.fork (.leaf 0x9154f0f)
      (.leaf 0x1bbe3a1cd1f3438ba72e8cad829248b8)))) (.fork (.fork (.fork (.fork (.leaf 0x374c127)
      (.leaf 0x4284d182e98b9c2b30a2a265492a24a08e1)) (.leaf 0x56e94524ba91823528919)) (.fork
      (.leaf 0x1be7375cd69) (.leaf 0x42dce0b378c9d726b89a8))) (.fork (.fork (.leaf 0x16172b5ca73)
      (.leaf 0xee83b98ee4)) (.fork (.leaf 0x273342cd08b) (.leaf 0x27409c626f09b223808c2))))))

/-- A part of `db6_5`. -/
def db6_5_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c9a1) (.leaf 0x19024255027))
      (.leaf 0x53ed393)) (.fork (.leaf 0x9154ad9) (.leaf 0x51c130835a0937))) (.fork (.fork (.fork
      (.leaf 0x22f904e40f3) (.leaf 0x10973a04e0c31e0ba6274c8e1)) (.leaf 0x21667ff9e9674b8c55))
      (.fork (.leaf 0x2b7537b4dd9) (.leaf 0xc022e74a3124cc8e123248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x586d617) (.leaf
      (words [0x2e26d095b25208b8, 0x8dea3464b9c2cc4b, 0xbfcefc3b78e0137d, 0x65f00f673d7cf553,
      0xecb75b5bfe6fe17c, 0x1]))) (.leaf 0x919e453)) (.fork (.leaf 0x91f4c41)
      (.leaf 0x230737b0dea))) (.fork (.fork (.leaf 0x28bf274c991) (.leaf 0x163b)) (.fork
      (.leaf 0x4c94ffd) (.leaf 0x4238eaf3a5ce8b3a1cd1f3438bba2b84a4f28ac8e123248bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3834e09) (.leaf 0xa76299c8b8)) (.leaf 0x7015933)) (.fork
      (.leaf 0x53ccbcf) (.leaf 0x17de5f0101f))) (.fork (.fork (.fork (.leaf 0x4e6c9c1)
      (.leaf 0xbd3)) (.leaf 0x923a48491ea47041dcc42)) (.fork (.leaf 0x7504edf)
      (.leaf 0xe87347cba32924a35230c8b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a1aa862a16a852a12) (.leaf 0x3a04d0f2cf0a49)) (.leaf 0xb3beb87)) (.fork
      (.leaf 0x63b4d55) (.leaf 0xddb3708a3b26288b9))) (.fork (.fork (.leaf 0x13332b0ca5f)
      (.leaf 0x10a93824ddb31c09d7)) (.fork (.leaf 0x22fb42dd071) (.leaf 0xff82f00bbd2eb4a31))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa0be62f90be2) (.leaf 0xdef2c7ca34))
      (.leaf 0x1a57587d5cf)) (.fork (.leaf 0x3bf4bad) (.leaf 0x80c9eca))) (.fork (.fork (.fork
      (.leaf 0x365c95d) (.leaf 0x3d78f5c)) (.leaf 0x137e4dd136a4d80e99)) (.fork
      (.leaf 0x13933d7ce99) (.leaf 0x1bac40f903c3c68d6f347cc343008acc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1d4074f9d3c74e9d38) (.leaf 0x91f247291b0e0b37e4b9d27408c2))
      (.leaf 0x2a0d9cf671f)) (.fork (.leaf 0x4234d1f) (.leaf
      (words [0x5382cddb2c68994, 0xf723da8f563d50f, 0xd1e2f142c909c3dd, 0x4b37acd8adca7569,
      0xb3f2cf6b3a2ce])))) (.fork (.fork (.leaf 0xdef2c7ca3b) (.leaf 0x272f42d8c7e)) (.fork
      (.leaf 0x40ed027) (.leaf 0x3c1caca))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x423d089)
      (.leaf 0xf553a28e803464b212964a3523848b8)) (.leaf 0x972e2fb)) (.fork (.leaf 0x1a4b30f4bf9)
      (.leaf 0x2cff8c790b7423107e41a8f733a00dfe3460d0f3148aea29208dc))) (.fork (.fork
      (.leaf 0x1c112724933) (.leaf 0xb8)) (.fork (.leaf 0xa2a4f57)
      (.leaf 0x1bb751d1472477d1a4467903930fcb9d2b7cad723248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1487035c091) (.leaf 0x2b90a8a0e0237e0df13464b3a)) (.leaf 0x93424a892024588b9))
      (.fork (.leaf 0x8c4cdf9) (.leaf 0x3dc8e87382cddb30d498f))) (.fork (.fork (.leaf 0x190b)
      (.leaf 0x581960458095fe)) (.fork (.leaf 0xb3650b1) (.leaf 0xb3f274c8b8))))))

/-- A part of `db6_5`. -/
def db6_5_33 : Bank ℕ :=
  .fork db6_5_31 db6_5_32

/-- A part of `db6_5`. -/
def db6_5_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464917) (.leaf 0x6a3d902))
      (.leaf 0x1d7948e51ad)) (.fork (.leaf 0x21a72c9cac3) (.leaf 0xa2ca8b0a2ba8ac))) (.fork (.fork
      (.fork (.leaf 0x1d2504240cb) (.leaf 0xf743d58e81275c8e023588c3))
      (.leaf 0x3be0eee3b90eda3a00ba7)) (.fork (.leaf 0x28bf382cdc3)
      (.leaf 0x10164050d192f70bd82eb4a3528c48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x149e527149a5261496) (.leaf 0xf553824e0037b0d192e98b2e2c94a34)) (.leaf 0x9c8e44b))
      (.fork (.leaf 0x22ef31bcc33) (.leaf 0x376cdc32b5498a))) (.fork (.fork (.leaf 0x9d5c9d3)
      (.leaf 0x1085)) (.fork (.leaf 0x11f7423cff5)
      (.leaf 0x3dd0f703830e083454a4f27509d023748bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3724dc3) (.leaf 0x3018be82e9ca2a)) (.leaf 0x5f9d7d3)) (.fork (.leaf 0x4c84bc9)
      (.leaf 0x2cd8a280f57))) (.fork (.fork (.fork (.leaf 0x485c9af)
      (.leaf 0x3dc0f593438b9d235c8c2)) (.leaf 0x167659b16625961015)) (.fork (.leaf 0x6954f17)
      (.leaf 0x1bb75e3561757715d6469119e4600ae12958a52)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9c8671f) (.leaf 0xdc83460d0f28d49aa)) (.leaf 0xb396a13)) (.fork (.leaf 0x5e04d4f)
      (.leaf 0xdec37a89b7))) (.fork (.fork (.leaf 0x11f72bb4a57) (.leaf 0x42610963828b29275c991))
      (.fork (.leaf 0x7a0d075) (.leaf 0x15ca40bd0274048ff83fd8e9829c8a582958a3528c48b9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc4b2f) (.leaf 0x2a9ca2a)) (.leaf 0x53554cb))
      (.fork (.leaf 0x3654ba3) (.leaf 0x2b18aa82938a31))) (.fork (.fork (.fork (.leaf 0xbf7249c8c3)
      (.leaf 0xe0b37d0c4a30d49d0)) (.leaf 0x9d3a5e691fa31638049c6)) (.fork (.leaf 0x11ed3c64e91)
      (.leaf 0x11f6423cff730f4bbc)))) (.fork (.fork (.fork (.fork (.leaf 0x1aa26a81a9e6a71a9a)
      (.leaf 0x3dd0f583d48e812cf0b202c68a49)) (.leaf 0x9c9e711)) (.fork (.leaf 0x371cd15)
      (.leaf 0xadda8a6a28272691c90a6423908c3d98f243c80f093a1cdf4376c9d7))) (.fork (.fork
      (.leaf 0xc392b34a31) (.leaf 0x2321)) (.fork (.leaf 0x177941c501d)
      (.leaf 0x976923048b91e7420c9d426d88e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x408101e407101a) (.leaf 0x1d7d)) (.leaf 0x8685d69)) (.fork (.leaf 0x18e330fcbf1)
      (.leaf 0x28c44250e09376c9d7))) (.fork (.fork (.leaf 0x1a392564927) (.leaf 0x1003)) (.fork
      (.leaf 0x9cd4f25) (.leaf 0x3a1cd1f2e8ca4924508b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x11f1044407b) (.leaf 0x3d54e813460b2529209c9)) (.leaf 0x58414a84d011d8)) (.fork
      (.leaf 0x203337acd87)
      (.leaf 0x2756979248a91f231e3838e0c3808df83464d0f2cf0ae12b5ca4928ec8dc))) (.fork (.fork
      (.leaf 0x5e3caeb) (.leaf 0x4c113024bf92fc)) (.fork (.leaf 0xa2fd093) (.leaf 0x35b4a34))))))

/-- A part of `db6_5`. -/
def db6_5_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a48) (.leaf 0xbe924548c2))
      (.leaf 0x18e94d2d2f9)) (.fork (.leaf 0x9cbcaeb) (.leaf 0x24d891823708bf))) (.fork (.fork
      (.fork (.leaf 0x4c411d) (.leaf 0xf733a04e0c2e988e0)) (.leaf 0x423908441e907034648e6)) (.fork
      (.leaf 0x2cf3380cde7) (.leaf 0x571118c40bcd182f78ba72924a3528c48e123248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5ec57af) (.leaf 0x5260e0b37d4d182e98b392924a34275c9b524fc8b8))
      (.leaf 0x91f6473)) (.fork (.leaf 0x272731bcc51)
      (.leaf 0xae5ab90a3128bea2cd0a93dd0dec31c09a1))) (.fork (.fork (.leaf 0x2b7b26fc99f)
      (.leaf 0x1919)) (.fork (.leaf 0x14b341e500b) (.leaf 0xe87347cd0e24c891423748b8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b9cee5) (.leaf 0x3588d5828d493324508b8))
      (.leaf 0x6ea5a45)) (.fork (.leaf 0x5964bdb) (.leaf 0xa2da8ac4254c5a))) (.fork (.fork (.fork
      (.leaf 0x56e4919) (.leaf 0xde223808b9)) (.leaf 0xae52b8aae02b7642a4c72)) (.fork
      (.leaf 0x8b64f09) (.leaf 0xf0f3aace873450bad2b5c8dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb3cecef) (.leaf 0x1ab240f8e8137b4d563460c042fe8a4828d4914)) (.leaf 0xb3eece7))
      (.fork (.leaf 0x1a7b3744d63) (.leaf 0x2a1c42d8e81376cd1f31fc9d726388b8))) (.fork (.fork
      (.leaf 0x14a32b2ca67) (.leaf 0x9482518944)) (.fork (.leaf 0x25ab424d07f)
      (.leaf 0x3ba4ba6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x312cc47)
      (.leaf 0xe912ef4ba6)) (.leaf 0x59fd661)) (.fork (.leaf 0x40fcc05) (.leaf 0x96aa442371498a)))
      (.fork (.fork (.fork (.leaf 0x3c0c8d7) (.leaf 0x6fd9bd8)) (.leaf 0x9cc27269c727123c94ae8))
      (.fork (.leaf 0x572ceaf) (.leaf 0x1a9264a8f522c78b1a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x86d61af) (.leaf 0xe803464b9d29248b8)) (.leaf 0xa84e8af)) (.fork (.leaf 0x48dcdff)
      (.leaf 0x37d0ddb275c98a))) (.fork (.fork (.leaf 0x3d5cb1f)
      (.leaf 0xee83b78edc2b08aa82a90aa2256893c)) (.fork (.leaf 0x1a4b41d5033)
      (.leaf 0xaee2b408be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x46ed1b5)
      (.leaf 0xf5c3830df837b0ba62cec9c626e48e0235c8b8)) (.leaf 0x8bf62d9)) (.fork
      (.leaf 0x1ba930e4c03) (.leaf
      (words [0xad2ba0aca293c9ab, 0x8dc431c4c653150b, 0xc08e873788ddb371, 0x38c7a2d841a8f203,
      0x2b7])))) (.fork (.fork (.leaf 0x21a526f4959) (.leaf 0x1b8b)) (.fork (.leaf 0xae34f6b)
      (.leaf 0xf0430e0c3430c8acc)))) (.fork (.fork (.fork (.fork (.leaf 0x2e40a5)
      (.leaf 0x3dc8e81383c9d2)) (.leaf 0x57615ce57115ba3aa0a71)) (.fork (.leaf 0x9734de7)
      (.leaf 0x35b0d68347cbac2e8ca3124548c9))) (.fork (.fork (.leaf 0x6a5cb21)
      (.leaf 0x6881a1e6871a1a)) (.fork (.leaf 0x4e7523b) (.leaf 0xefb257c8d6))))))

/-- A part of `db6_5`. -/
def db6_5_36 : Bank ℕ :=
  .fork db6_5_34 db6_5_35

/-- A part of `db6_5`. -/
def db6_5_37 : Bank ℕ :=
  .fork db6_5_33 db6_5_36

/-- A part of `db6_5`. -/
def db6_5_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x17a442a503b))
      (.leaf 0x18f547a5193)) (.fork (.leaf 0x1ee32cccab1) (.leaf 0x96ea5b896d25b2))) (.fork (.fork
      (.fork (.leaf 0x1b9503840c1) (.leaf 0x4270f763dd0f703d58f543a04e0e31e0c6427589b826d08e0))
      (.leaf 0x1c0c6a9193c5f50b33)) (.fork (.leaf 0x28a537b4dc5) (.leaf 0x3dd0f6a3d7ce813834a4f))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e953a3) (.leaf 0x3464b9c2ceca4928ac8b8))
      (.leaf 0x8c9e309)) (.fork (.leaf 0x2045) (.leaf 0x22e8429cddb370cd1f2b34a49))) (.fork (.fork
      (.leaf 0x97949cb) (.leaf 0x2153)) (.fork (.leaf 0x11a540f4ff9) (.leaf
      (words [0x1424488dd230c8bf, 0x4ad72924a2b24d89, 0x43cc462fb0ba62e7, 0x43c68f063a1cd1f3,
      0x7805df106c40f8f2, 0xa1a5463b18da5e51, 0x6f31bc06ed9bac6e])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35acd69) (.leaf 0x1d6c2c9caa5)) (.leaf 0x5e3d789)) (.fork
      (.leaf 0x121731fcbbd) (.leaf 0x8bba2e43c24aca))) (.fork (.fork (.fork (.leaf 0x272c8e7)
      (.leaf 0x5e94c032e9cb9c28ac8c2)) (.leaf 0x490123648b12223fccbba)) (.fork (.leaf 0x638cf0d)
      (.leaf 0x40a0d59301cbe22e8ca4928ac920)))) (.fork (.fork (.fork (.fork
      (.leaf 0x25ce97325ca97225c6) (.leaf 0xb362b84a2b50a04260e8137e0de3370c990))
      (.leaf 0xa2fe8ad)) (.fork (.leaf 0x5964def)
      (.leaf 0x2a2e9cfa71e9c725d691b90a03da8f60376cba3275c9ac26a898b23808c3))) (.fork (.fork
      (.leaf 0x467ca55) (.leaf 0xe0e37c0ba2)) (.fork (.leaf 0x702d03d)
      (.leaf 0x119e40f10383fe4a57239c8dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bbcae9) (.leaf 0xded2c84a34)) (.leaf 0x18e952c5461)) (.fork (.leaf 0x2f64b9d)
      (.leaf 0x6a4992a3d48b1b))) (.fork (.fork (.fork (.leaf 0xb2526f48b9)
      (.leaf 0x106e41a8e0c3808e013464c543140c4030e49c8)) (.leaf 0x271a96ca44a8b88dd1)) (.fork
      (.leaf 0x3aace8d) (.leaf 0xe872e98b9d28c48d7230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a5c6969a586959a54) (.leaf 0xff63fc8eae3a30e80343cbde2ef0a5c28d08b9))
      (.leaf 0x2b9197c65bf)) (.fork (.leaf 0xb3dcc7f) (.leaf 0x9c9908c3c98f223a1cdf4376c9d7)))
      (.fork (.fork (.leaf 0xbc52974a2b) (.leaf 0x28ab)) (.fork (.leaf 0x5965013)
      (.leaf 0x10794040ff23ab0ea83a60e8b3a1cc4730fcba7293ca3523848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3fd4ff3) (.leaf 0xb3dcf74)) (.leaf 0x6f2dbb7)) (.fork
      (.leaf 0x5f04be9) (.leaf 0x3dd8e0e2cf89d6))) (.fork (.fork (.leaf 0x17e7275c915)
      (.leaf 0x10a63758c6e2678131)) (.fork (.leaf 0x25d93d5cf1b)
      (.leaf 0x1bb65df90783100ad52b40ace2924a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x41ec0ff)
      (.leaf 0x25d43460ba62e74b392bb8aec2b60a2a27408b9)) (.leaf 0x15e051e131046a093f)) (.fork
      (.leaf 0x364cd75) (.leaf 0x976cdf8))) (.fork (.fork (.leaf 0x167b2ceca73)
      (.leaf 0x467119a4661196)) (.fork (.leaf 0x4275093) (.leaf 0x3720dc63708d182e70990))))))

/-- A part of `db6_5`. -/
def db6_5_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bd) (.leaf 0x17a4427d01d))
      (.leaf 0x577d30f)) (.fork (.leaf 0x96f4ae3) (.leaf 0x164e48589ad))) (.fork (.fork (.fork
      (.leaf 0x25b7049c109) (.leaf 0x9d427489b626d08c3)) (.leaf 0x2ba0ade2b50aca28ec8b8)) (.fork
      (.leaf 0x2b8b380cddb) (.leaf 0x17df40f4e872938a3b28c48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ddd775) (.leaf 0x3fd8ff23a00d0f2f60bbc2ee8ba629208c2)) (.leaf 0x2b8191ee455))
      (.fork (.leaf 0x25cf31fcc49) (.leaf 0x2300429cddb370c9d7))) (.fork (.fork
      (.leaf 0x2a192704999) (.leaf 0x1bf1)) (.fork (.leaf 0x1457408500b)
      (.leaf 0x3a1cd1f3438ad624c891423748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a64e97) (.leaf 0x3a00d18)) (.leaf 0x63ed8dd)) (.fork (.leaf 0x5784bdf)
      (.leaf 0x8c5a30c41b4c32))) (.fork (.fork (.fork (.leaf 0x527c95d)
      (.leaf 0x167059991cc47191c247011ae46a10082f44bba27289bf)) (.leaf 0xa3128baa2c28a6424cc5e))
      (.fork (.leaf 0x20353d54ef1) (.leaf 0x1bc16ec1ba83124c393018c00)))) (.fork (.fork (.fork
      (.fork (.leaf 0xae0eb7d) (.leaf 0x10313588c543140c352fe4ba628a8928)) (.leaf 0xae5eb83))
      (.fork (.leaf 0x1a1d35d4d61) (.leaf 0x9192462915cc7f31bcc40))) (.fork (.fork
      (.leaf 0x13ab2ceca5f) (.leaf 0x3734999)) (.fork (.leaf 0x245542a5075) (.leaf 0x75e1d6d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x300cc01) (.leaf 0x1d6c3d74ef9))
      (.leaf 0x588560d)) (.fork (.leaf 0x3dc4ba7) (.leaf 0x5e1977c352c912))) (.fork (.fork (.fork
      (.leaf 0x383c9d5) (.leaf 0xf763dc8f70)) (.leaf 0x22f68bb22e28b60f07)) (.fork
      (.leaf 0x14a93c24ea1)
      (.leaf 0x41d50713c58e8d3a1cd1f30d4c002fdcbe22e8ca732964a4f28d4a3124a88c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7bbdeeb) (.leaf 0x3830b9d2924a2a)) (.leaf 0x2cf59d46737)) (.fork
      (.leaf 0x4604d4d) (.leaf 0x9d24df7376cdc5275c98a))) (.fork (.fork (.leaf 0x3b7caa7)
      (.leaf 0xb3e2c80a30)) (.fork (.leaf 0x192142c5025) (.leaf 0x4000bda2f00bbc2eb4ba228c48c3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x42d90b442c90b0) (.leaf 0xf713d4ceef))
      (.leaf 0x9ca62f1)) (.fork (.leaf 0x1a6b316cbf7)
      (.leaf 0xa8aaa0c8b610b7343cc7e31c8c5e2e70acc26ac8dc))) (.fork (.fork (.leaf 0x1d852754941)
      (.leaf 0x18b1)) (.fork (.leaf 0xa86cf61) (.leaf
      (words [0x32239c8d723248bf, 0x4ad52b30a4928ac9, 0x560d1f3104ba72b8, 0x63c90f103c18e873,
      0x1a4]))))) (.fork (.fork (.fork (.fork (.leaf 0x15d90304099)
      (.leaf 0x2cf6ae42b8ca8a2a18a30a8bea2dd09f3a04e0331a0c662ce89d6))
      (.leaf 0x103c40c90284078a49)) (.fork (.leaf 0x91c4def) (.leaf 0x4228f272eb4aea))) (.fork
      (.fork (.leaf 0x691cacf) (.leaf 0x5f717da5f617d6)) (.fork (.leaf 0x4bcd193)
      (.leaf 0x405ce802f68a72))))))

/-- A part of `db6_5`. -/
def db6_5_40 : Bank ℕ :=
  .fork db6_5_38 db6_5_39

/-- A part of `db6_5`. -/
def db6_5_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x257895c2568958) (.leaf 0x1902316cbf7))
      (.leaf 0x485d205)) (.fork (.leaf 0x8bdcacd) (.leaf 0x2f78bc02e888c3))) (.fork (.fork (.fork
      (.leaf 0x2009046c0e1) (.leaf 0xb3d90953ddcf563a04e0e27589d3)) (.leaf 0x15fe57d15ea5780bdd))
      (.fork (.leaf 0x2a1337dcdcd) (.leaf 0x3a28e873450ba628a88c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15c056f95bc56e95b8) (.leaf 0x3d54e0e2e9cb9d)) (.leaf 0x9d5e489)) (.fork
      (.leaf 0x2443316cc3d) (.leaf 0x9754f1937b0b1c))) (.fork (.fork (.leaf 0x28a726dc991)
      (.leaf 0x1bd3)) (.fork (.leaf 0x404cfff)
      (.leaf 0xea93a84e973a2ce87347cd0e30d4ba72b5893224508b8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x37b4deb) (.leaf 0xd18343cb9c28d0a2a23088b8)) (.leaf 0x6ec58e1)) (.fork
      (.leaf 0x14713004bcf) (.leaf 0x123e4880ff7))) (.fork (.fork (.fork (.leaf 0x4c34937)
      (.leaf 0xba7)) (.leaf 0x1c167031c026fe103d)) (.fork (.leaf 0x6ed4f0d)
      (.leaf 0x40ecd1f3018936)))) (.fork (.fork (.fork (.fork (.leaf 0xa29e8a5)
      (.leaf 0x5f697c65f00d4e3460d0f2cf0b1e29249d624548e123588c3)) (.leaf 0xa88ea13)) (.fork
      (.leaf 0x17e3383cd51) (.leaf 0x3d80ddb31489d727209bc262c8e1))) (.fork (.fork
      (.leaf 0x123f2cfca53) (.leaf 0x8c8a31e41b0f733a1cdfe3460d0f3148aea2b308dc)) (.fork
      (.leaf 0x420506d) (.leaf
      (words [0x732984a562948a4f, 0x8ff43aa0bf02ef0a, 0xe103140690163fd, 0x4464118e46191804,
      0x57511a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f04bbb)
      (.leaf 0xf753834d0e)) (.leaf 0x178958855bd)) (.fork (.leaf 0x37acb9d)
      (.leaf 0x63498b44098bef))) (.fork (.fork (.fork (.leaf 0xc6f267c8c3) (.leaf 0xf6b))
      (.leaf 0x31e0c6e3190c5a2e9ca2a)) (.fork (.leaf 0x4bf4e95)
      (.leaf 0x585d5be56e12ea3c38d503528d1f3450ba32b40acc24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6f05bbf) (.leaf 0x3460ba62e74a2a23588b8)) (.leaf 0x28b39d26717)) (.fork
      (.leaf 0x3fccd19) (.leaf 0x9d2a7483c8cdf4376c9d7))) (.fork (.fork (.leaf 0xd752aa4a3b)
      (.leaf 0x1509)) (.fork (.leaf 0x17a7427d01d)
      (.leaf 0x1bae6ea107541c503c40c8f183c58d1f30d4ba72e8cade28ac8c9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x40f503b) (.leaf 0xd182e98b9d28a88c3)) (.leaf 0x918e2f7)) (.fork
      (.leaf 0x19053174bef) (.leaf 0x2b7aade0f733d58e0c3808ddb34649b5))) (.fork (.fork
      (.leaf 0x1b8f251c933) (.leaf 0xae)) (.fork (.leaf 0x274f3d9cf21)
      (.leaf 0x177f51594544619180406d00a3c34e8b30fcad7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13290384087) (.leaf 0x3a04a49)) (.leaf 0x59694f24e2922237a89b5)) (.fork
      (.leaf 0x8b64dc5) (.leaf 0x9d5a31e3838e0c3808df837d8d19343cae12b5c8dc))) (.fork (.fork
      (.leaf 0x6334abb) (.leaf 0x527949c5269498)) (.fork (.leaf 0xa88d0a1) (.leaf 0x3c6cd0e))))))

/-- A part of `db6_5`. -/
def db6_5_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71)
      (.leaf 0x24723830e023464c5230d4b9c)) (.leaf 0x21b14e75331)) (.fork (.leaf 0xa2fcb3d)
      (.leaf 0x147651b14625160a69))) (.fork (.fork (.fork (.leaf 0x2cdb050c139)
      (.leaf 0xf723a04c78)) (.leaf 0x5e417865df17723544912)) (.fork (.leaf 0xff53a44e87)
      (.leaf 0x14703004bc52e74937)))) (.fork (.fork (.fork (.fork (.leaf 0x18f463c98f063b98ec)
      (.leaf 0x1eca37fcded2e98b9d28a88c2)) (.leaf 0x96f65ab)) (.fork (.leaf 0xa284c5d)
      (.leaf 0xae48ddb370c9d7))) (.fork (.fork (.leaf 0x2cdd26e49af) (.leaf 0x1a91)) (.fork
      (.leaf 0x15bd4085017) (.leaf 0x1a6263b562142050313aa0d623550c352e9cb1a29d0a4f24a091c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c44f0d) (.leaf 0x3460c523140c3630d0c322e98a2a))
      (.leaf 0x68e5a2f)) (.fork (.leaf 0x177130e4be5) (.leaf 0x3ff0e942f10a5c))) (.fork (.fork
      (.leaf 0x59d49cb) (.leaf 0x3478d142e88a3a)) (.fork (.leaf 0x230f3d7cf05)
      (.leaf 0x69298e23a1cd1f3158c342b88ae02b60a4928d491423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b6c0ff) (.leaf 0x10b1422103b4094de43780d6d355cd182fbc8e0))
      (.leaf 0x2f60bce2f10bba2e708c9)) (.fork (.leaf 0x6ebcd6f) (.leaf 0x3ddcf67382c9d7272c8dd)))
      (.fork (.fork (.leaf 0x15132ceca69) (.leaf 0xbf02fb8bec)) (.fork (.leaf 0x978d083)
      (.leaf 0x380cd18)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x319cc65)
      (.leaf 0xd932b1ca34)) (.leaf 0x6915775)) (.fork (.leaf 0x2f14bbb) (.leaf 0x9d1a30e37d49be)))
      (.fork (.fork (.fork (.leaf 0xf7527548dd) (.leaf 0xa4828d4a2a))
      (.leaf 0xb3bab86a87a8b63da4b2e)) (.fork (.leaf 0x58dceaf)
      (.leaf 0xe87347cbf72e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x8c66317)
      (.leaf 0x37889af23808c2)) (.leaf 0xadee8b1)) (.fork (.leaf 0x4e4cdf9)
      (.leaf 0x2b76a3127418b60e80382cde2376cd182e9c9d7262c8e0))) (.fork (.fork
      (.leaf 0x101329dca4f) (.leaf 0xff43fc8bbf)) (.fork (.leaf 0x6a8d033)
      (.leaf 0x10072f78bc82e888c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x122848992244889220) (.leaf 0x380cb9d23848c2)) (.leaf 0x8bfe2eb)) (.fork
      (.leaf 0x1bc53124c07) (.leaf 0xae54e09376c9d7))) (.fork (.fork (.leaf 0x8c049b7)
      (.leaf 0xef5)) (.fork (.leaf 0xb3f4f77) (.leaf 0xe87347cad5292493224508b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x30c0af) (.leaf 0x3dc8b3f28d09d2)) (.leaf 0x1ba869018d85dc0acf)) (.fork
      (.leaf 0x9c44dc3) (.leaf 0xdff2e749d427048e1))) (.fork (.fork (.leaf 0x6f0cae3)
      (.leaf 0x6f11bc26f01bbe)) (.fork (.leaf 0x52951d5) (.leaf 0x1ecb2ce4ab7))))))

/-- A part of `db6_5`. -/
def db6_5_43 : Bank ℕ :=
  .fork db6_5_41 db6_5_42

/-- A part of `db6_5`. -/
def db6_5_44 : Bank ℕ :=
  .fork db6_5_40 db6_5_43

/-- A part of `db6_5`. -/
def db6_5_45 : Bank ℕ :=
  .fork db6_5_37 db6_5_44

/-- A part of `db6_5`. -/
def db6_5_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x257894023848c2))
      (.leaf 0x179547d5189)) (.fork (.leaf 0x1d872cecaa9) (.leaf 0x91224469112442))) (.fork (.fork
      (.fork (.leaf 0x1a77049c0b9) (.leaf 0x109c4250f743dccf563a04dee31709d626e49b626d08e1))
      (.leaf 0x6fe9a9264a97c23d48b1d)) (.fork (.leaf 0x9d5ce0f)
      (.leaf 0x3d80e813808dfe37e0dee37b0dea3464d1527509ca)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4cf533b) (.leaf 0xe002e749c023848c2)) (.leaf 0x8c3e301)) (.fork (.leaf 0x7aacc67)
      (.leaf 0x429ce87376cd1f2eb48dc))) (.fork (.fork (.leaf 0x96f499f) (.leaf 0x107b)) (.fork
      (.leaf 0x119940c4ff5) (.leaf
      (words [0x3224508dd230c8bf, 0x8b9d2b5ca4928ac9, 0x450c4030e4c022e9, 0xe5dc0f703a1cd1f3,
      0x6f31a485e5178])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x355cd55)
      (.leaf 0x1eca59755ef)) (.leaf 0x5e35779)) (.fork (.leaf 0x11df30fcbbd) (.leaf 0x6f99bdc)))
      (.fork (.fork (.fork (.leaf 0x10a7267c8e1) (.leaf 0x3788d0e2e9cb9c28d48c2))
      (.leaf 0x3838e0437e8df03464ba2)) (.fork (.leaf 0x5f7cf73)
      (.leaf 0x10293a00d1f2fd8ba72e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x25b096ba5ac96aa5a8) (.leaf 0xe813788d0f26308d7)) (.leaf 0xa2de8a1)) (.fork
      (.leaf 0x575cd6b) (.leaf 0x97c25dc97490814050df53150c4030d8b9d))) (.fork (.fork
      (.leaf 0x29a4a55) (.leaf
      (words [0x4e28a895c235c8bf, 0x8ba62e70a5f2954a, 0x454bdc2f20bbe2ee, 0x4cc13123fc8ea13,
      0x15e]))) (.fork (.leaf 0x1be7429d039) (.leaf 0x356491e)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b68ad82b58ad4) (.leaf 0x3654b9c)) (.leaf 0x59954fd)) (.fork
      (.leaf 0x2cc4b1d) (.leaf 0x1a5463b0ae3))) (.fork (.fork (.fork (.leaf 0xac7256c8bf)
      (.leaf 0x10a94230dd931c4c342e98b9c28a89a0)) (.leaf 0x271096a24408b60dc7)) (.fork
      (.leaf 0x42ace87) (.leaf 0x3c20e873454bad2e74a31235c8c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a3468c9a3068b9a2c) (.leaf 0x3ff0bc42978a5c)) (.leaf 0x2b8397865bd)) (.fork
      (.leaf 0xb364c7d) (.leaf 0x28ad9d2a7489c98df4376c9d7))) (.fork (.fork (.leaf 0x271c9bd)
      (.leaf 0x1a9f)) (.fork (.leaf 0x161541d5011)
      (.leaf 0x107f4078ea83a28e873528d1f3450c503124c392e98ba32b5091423748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3dacf69) (.leaf 0x19023718dc2355cd182e7091f))
      (.leaf 0x1d797045b85)) (.fork (.leaf 0x1797314cbe9) (.leaf 0x4298dd631b899e))) (.fork (.fork
      (.leaf 0x17c526d4915) (.leaf 0x10703c20c382b400f3)) (.fork (.leaf 0x247d3da4f11)
      (.leaf 0x6388e87347cd0e2e9cba329248b8)))) (.fork (.fork (.fork (.fork (.leaf 0x3c4c0ff)
      (.leaf 0xe813460ba628d48b8)) (.leaf 0x57614704c211a035a0933)) (.fork (.leaf 0x1c0f37fcd69)
      (.leaf 0x25d491b0def))) (.fork (.fork (.leaf 0x5924a73) (.leaf 0x10284099024)) (.fork
      (.leaf 0x9d2508f) (.leaf 0xb3e2c80a2b))))))

/-- A part of `db6_5`. -/
def db6_5_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2) (.leaf 0x17a542a501d))
      (.leaf 0x57052f1)) (.fork (.leaf 0x247d2cbcad7) (.leaf 0x58591de))) (.fork (.fork (.fork
      (.leaf 0x245904c40ff) (.leaf 0x10973da8f5c3a04ba627549d226d08d6)) (.leaf 0x86c20487b81d78))
      (.fork (.leaf 0x2b7b37d4ddb) (.leaf 0x15be56e10212fa4bdc2f68bd82eb4a31)))) (.fork (.fork
      (.fork (.fork (.leaf 0x166a59a16665991662) (.leaf 0x3464b3b26d48b8)) (.leaf 0x919e455))
      (.fork (.leaf 0x25bd31c4c47) (.leaf 0x4254f66370cc5a2c949d427009b6263898c))) (.fork (.fork
      (.leaf 0x2a1126e4997) (.leaf 0x271b)) (.fork (.leaf 0x4e65001)
      (.leaf 0x422d0753fd0f213ab8eaa3a30c352f60b9c293ca3528ac8e123248bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a34e8b) (.leaf 0x59d966448b0e0e3830df83464b9d)) (.leaf 0x63458c7))
      (.fork (.leaf 0x15c72fbcbdb) (.leaf 0x7039c0440e4c00))) (.fork (.fork (.fork
      (.leaf 0x515c919) (.leaf 0x108f3438a48)) (.leaf 0x25ee97925da9741083)) (.fork
      (.leaf 0x3bbcee5) (.leaf 0x1bcc69918fc5e5108f3a1cc52)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa8b6a29) (.leaf 0xded2c94b1e2c709c126e48b8)) (.leaf 0xae16b77)) (.fork
      (.leaf 0x19133744d59) (.leaf 0x42c8f243c18ef83b68ddb347cc7f2e749d726ac98e))) (.fork (.fork
      (.leaf 0x4dd4a5d) (.leaf 0x42dcde231e88e7)) (.fork (.leaf 0x8c9d06f) (.leaf 0x69b1903))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fbcbed) (.leaf 0x40a4a48))
      (.leaf 0x57f55e9)) (.fork (.leaf 0xf213144ba7) (.leaf 0x3c98f08343c8dc))) (.fork (.fork
      (.fork (.leaf 0x379c9ad) (.leaf 0x42d90a7)) (.leaf 0x6fd9bec6f89bd8)) (.fork
      (.leaf 0x516ce9f) (.leaf 0x6ac19483dc0b3c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d867611d827601d7e) (.leaf 0xe0b3460b9d2924a2a275c9b5)) (.leaf 0x2b799ce6729))
      (.fork (.leaf 0x10ab376cd1f) (.leaf 0x96aa442370898a))) (.fork (.fork (.leaf 0x3a3ca57)
      (.leaf 0x9ae267c8dd)) (.fork (.leaf 0x18e541d5025) (.leaf 0x3a1cd1f23748c2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4265095) (.leaf 0x3b84d0e24f893a23588b8)) (.leaf 0x97c631f))
      (.fork (.leaf 0x1a553124bfb) (.leaf 0x2ce6adcea2b3824ddb275c98e))) (.fork (.fork
      (.leaf 0x1d6926e493d) (.leaf 0x15cd)) (.fork (.leaf 0xa314f75)
      (.leaf 0xf243c80f103c24e87347cc402e74aee2b78acc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14e704e4091) (.leaf 0xf733d70e812e98b212c709d7)) (.leaf 0x35a0d5e3550d4a3438a35))
      (.fork (.leaf 0x911cdc9) (.leaf 0x27213c88f20))) (.fork (.fork (.leaf 0x653cb3d)
      (.leaf 0x59f967c59e9676)) (.fork (.leaf 0xb3a50b7) (.leaf 0xeff256c8d6))))))

/-- A part of `db6_5`. -/
def db6_5_48 : Bank ℕ :=
  .fork db6_5_46 db6_5_47

/-- A part of `db6_5`. -/
def db6_5_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc933) (.leaf 0x69c5902))
      (.leaf 0x247b48cd1df)) (.fork (.leaf 0x2bacacd) (.leaf 0xae0ab80adf2b7a))) (.fork (.fork
      (.fork (.leaf 0x1e9704440d7) (.leaf 0x10964254f723a04c78275c8c2))
      (.leaf 0x4cc93284c793143ff8bc5)) (.fork (.leaf 0x28c53834dc9)
      (.leaf 0x40e8d6a3010c0230008c9)))) (.fork (.fork (.fork (.fork (.leaf 0x14f853d94f453c94f0)
      (.leaf 0xf673828e0037f8d943464ba62cec8b8)) (.leaf 0x9ce6471)) (.fork (.leaf 0x8c4cc39)
      (.leaf 0x10a73a1cddb370cc342eb48dc))) (.fork (.fork (.leaf 0x28a126e498d) (.leaf 0x215d))
      (.fork (.leaf 0x4884ff9) (.leaf 0x40f10323018c022e9cba328ac914))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x376cdd7) (.leaf 0x41b906c41a8e8030d0a48)) (.leaf 0x6a4d92b)) (.fork
      (.leaf 0x135b314cbc7) (.leaf 0x2cf4ae32a24a2f0f67))) (.fork (.fork (.fork (.leaf 0x48fc9d1)
      (.leaf 0x3d60ba728ac8c2)) (.leaf 0x652994064d992c409cbee)) (.fork (.leaf 0x6e04edd)
      (.leaf 0x3a00d58347cc072fd8ba62e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d26745) (.leaf 0x190c3744d59)) (.leaf 0xb3fea2f)) (.fork (.leaf 0x17a53734d4b)
      (.leaf 0x25e759bd22c311c9cb))) (.fork (.fork (.leaf 0x12212c74a53) (.leaf 0x380c9c7)) (.fork
      (.leaf 0x80750a7) (.leaf 0x40e101a3fd4ea23a60a56293ca3528c48b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cfcb3b) (.leaf 0xdc53184b9c)) (.leaf 0x545d505)) (.fork
      (.leaf 0xdc93174ba3) (.leaf 0x13244c68bc9))) (.fork (.fork (.fork (.leaf 0x30cc8c3)
      (.leaf 0x3a04b9d)) (.leaf 0x275697ba4868c78e0d)) (.fork (.leaf 0x12293d54e91)
      (.leaf 0x4024d4a347cd143140c392eb4ba329cca3124508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bb06eb9bac6ea9ba8) (.leaf 0x378cd0e26888d7)) (.leaf 0x9cde719)) (.fork
      (.leaf 0xf5d37d4d0f) (.leaf 0x972247291922e4429d08e41f906a3dc8f263c10e8737e4df4376c9d7)))
      (.fork (.fork (.leaf 0x2ce4a2b) (.leaf 0x157)) (.fork (.leaf 0x178d4205021)
      (.leaf 0x3fe4e8c2ef0a4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40a5025)
      (.leaf 0x3dc8f6a3a00e0b37b0b3a29248b8)) (.leaf 0x869603d)) (.fork (.leaf 0x18f3312cbf1)
      (.leaf 0x27269c70f243c80ae8))) (.fork (.fork (.leaf 0x1a7f267c927) (.leaf 0x100d)) (.fork
      (.leaf 0x27393d4cf27) (.leaf 0x63bd6175738f172b5ca74)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1241058407b) (.leaf 0xe813460a48)) (.leaf 0x58c94ca4d891fa3708991)) (.fork
      (.leaf 0x219f37bcd97) (.leaf
      (words [0xcc29249c023708bf, 0xb3a2bb0aea2b38a, 0x80cdf8343cc4a2cf, 0x68c78f5f3a1ce0a3,
      0x275])))) (.fork (.fork (.leaf 0x5f74b33) (.leaf 0x4e693984e51392)) (.fork (.leaf 0xa83d0a1)
      (.leaf 0xdf92ca4a34))))))

/-- A part of `db6_5`. -/
def db6_5_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2988a602978a5c) (.leaf 0xb2927048b8))
      (.leaf 0x4ccd315)) (.fork (.leaf 0x275f2cfcaeb) (.leaf 0x465918c3a28a55))) (.fork (.fork
      (.fork (.leaf 0x2a17053c127) (.leaf 0xe813830c782e989d4)) (.leaf 0x58b96245869610)) (.fork
      (.leaf 0x37d4deb) (.leaf 0x57495d056f95b840c90113530be92f7c914)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18b862d98b462c98b0) (.leaf 0x9d626e08c3)) (.leaf 0x9c465ad)) (.fork
      (.leaf 0x9d44c53) (.leaf 0xae5ab90a2f8f75))) (.fork (.fork (.leaf 0x2b85272c9a1)
      (.leaf 0x145)) (.fork (.leaf 0x543500b) (.leaf
      (words [0x2b24a48e123748bf, 0xcb9c2b30a4f28d4a, 0xa1cd60311cbbb2e9, 0x93c40f063c10ea83,
      0x186460108141d4f1, 0x6ed95be56e1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bfcefd)
      (.leaf 0x40c4bf82fb4ba72c68a48)) (.leaf 0x6f1da63)) (.fork (.leaf 0x300cbe5)
      (.leaf 0x2b96ae32b82ade10a9))) (.fork (.fork (.fork (.leaf 0x581495f) (.leaf 0x9d2))
      (.leaf 0x2cf6b3b2ce2b3610b5)) (.fork (.leaf 0x23013d64f05)
      (.leaf 0x1bb65df8ea83a28e873450bad2b5c8dd)))) (.fork (.fork (.fork (.fork (.leaf 0x266c127)
      (.leaf 0x423108841c50273554bef292091e)) (.leaf 0xa7229a0a5e29508b9)) (.fork
      (.leaf 0x1a9b37d4d61) (.leaf 0x42d8de7376cd1f275c98e))) (.fork (.fork (.leaf 0x14f92c84a69)
      (.leaf 0xab02ab8aac)) (.fork (.leaf 0x25bd429d083) (.leaf 0xf0930d4ba6)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3180c5e3170c5a) (.leaf 0xbdf29cca2a)) (.leaf 0x63bd787))
      (.fork (.leaf 0x423cc55) (.leaf 0x25b29128dd1))) (.fork (.fork (.fork (.leaf 0xf5726dc8dd)
      (.leaf 0x3c20f043438ba6)) (.leaf 0xb3a2b80a8628b03d74b28)) (.fork (.leaf 0x16153c34ea9)
      (.leaf 0x1028301cc042fdcbe42924a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x8bc62ef)
      (.leaf 0x2cfab3dab84a8728c4a2f90ab3dc8f663d60f563a04ba6)) (.leaf 0xa8b68bf)) (.fork
      (.leaf 0x4c64d79) (.leaf 0x274b3c98e87376c9d7271c8d7))) (.fork (.fork (.leaf 0xff3294ca49)
      (.leaf 0x13304c48f693d7cefc3b78e013454a5f2938a2b271c95c24f893c235c8bf)) (.fork
      (.leaf 0x1a65423d033) (.leaf 0x3b74aa7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x47a51e7) (.leaf 0x3d9cf5f3d54efc3b78e0c3804d192e709b9256093a))
      (.leaf 0x28b18c3e2d9)) (.fork (.leaf 0x1bb530f4c01) (.leaf 0xe09376c9d7235c8b9))) (.fork
      (.fork (.leaf 0x8b6498f) (.leaf 0x18cf)) (.fork (.leaf 0xb3a4f61) (.leaf
      (words [0x4928eca2b27408bf, 0xbec2f88ba62cf0a, 0xa1ce0c3820d55300, 0xe40f10394078f703,
      0x25f08c397c]))))) (.fork (.fork (.fork (.fork (.leaf 0x178504240a3)
      (.leaf 0xa2bd0943a04c5c26e099826388d7)) (.leaf 0x1b8a68898ba5d48ab1)) (.fork
      (.leaf 0x978cdf9) (.leaf 0x10143800df52e749c9))) (.fork (.fork (.leaf 0x6ea4acb)
      (.leaf 0x1a846a09a7e)) (.fork (.leaf 0x519519b) (.leaf 0x1ecb59755f9))))))

/-- A part of `db6_5`. -/
def db6_5_51 : Bank ℕ :=
  .fork db6_5_49 db6_5_50

/-- A part of `db6_5`. -/
def db6_5_52 : Bank ℕ :=
  .fork db6_5_48 db6_5_51

/-- A part of `db6_5`. -/
def db6_5_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23708d6) (.leaf 0x17a5319cc03))
      (.leaf 0x1bb1475d1a5)) (.fork (.leaf 0x20432ca4abb) (.leaf 0x9c8a7209c7a71c))) (.fork (.fork
      (.fork (.leaf 0x1bfb050c0c1) (.leaf 0xae4ea2927589d42688995))
      (.leaf 0x2578954252894023988c9)) (.fork (.leaf 0x28ad37d4dc3)
      (.leaf 0xf703d80e813454bac293c9d2272c8dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1462518145e517145a) (.leaf 0x1d6d2cc4b252aa0aa6)) (.leaf 0x976e473)) (.fork
      (.leaf 0x22e13184c35)
      (.leaf 0x231e429d0963dc8e87382cddb3730dc4347cc462ce8aea2b30a3423708b8))) (.fork (.fork
      (.leaf 0x9cbc9ab) (.leaf 0x1bc9)) (.fork (.leaf 0x471cff9) (.leaf 0x3a1cd1f29248b8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3630d8a3620d86) (.leaf 0x1d6c271c93b))
      (.leaf 0x5f757c9)) (.fork (.leaf 0x48fcbc1) (.leaf 0x25bc96c8f1b))) (.fork (.fork (.fork
      (.leaf 0x467c931) (.leaf 0x3438ba72e70a2b)) (.leaf 0x13a64e713924e21001)) (.fork
      (.leaf 0x64f4f67) (.leaf
      (words [0xa32b54a4928d48b8, 0xc063000bfa2f98b, 0x588d583148c4730e, 0x41e102e4074e873,
      0x1a545e0977]))))) (.fork (.fork (.fork (.fork (.leaf 0x25f697d25f297c25ee)
      (.leaf 0x10973720990)) (.leaf 0xae16a25)) (.fork (.leaf 0x3584d4d)
      (.leaf 0x9d3a71f91fa3228c7a3188c38e01376cdc730e0ba3272c998))) (.fork (.fork
      (.leaf 0x11cd2b1ca57) (.leaf 0x405ce872f68a72)) (.fork (.leaf 0x707d03d)
      (.leaf 0x4669198464118e46191803fd0e8a3a04bbc29d8a70293ca3124dc8e7235c8b9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c7cb1d) (.leaf 0x25748c2)) (.leaf 0x1ecd53cd483))
      (.fork (.leaf 0xd632fecba3) (.leaf 0x1aa464f0b33))) (.fork (.fork (.fork (.leaf 0x2efc8c9)
      (.leaf 0x3ddcf6b3a04dfe3148c3830d0b3b27489ca)) (.leaf 0x273897424688c00def)) (.fork
      (.leaf 0x11b53b94e8b) (.leaf 0x42310824024c5030e4bd12eb4a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x69c5a6d) (.leaf 0xe0337b4d192e74a34)) (.leaf 0x97965e3)) (.fork (.leaf 0xee535f4d0f)
      (.leaf 0x9d7e5bf3c9ce0a376c9d7))) (.fork (.fork (.leaf 0x2feca31) (.leaf 0x150f)) (.fork
      (.leaf 0x409501b) (.leaf 0x4040eaf3a1cbda2f60a4f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x403100a4021006) (.leaf 0x17b5)) (.leaf 0x7055c01)) (.fork (.leaf 0x18db30ccbed)
      (.leaf 0x380c9c8))) (.fork (.fork (.leaf 0x63e491d) (.leaf 0xf763838b3e2758161)) (.fork
      (.leaf 0x9c44f21) (.leaf 0x4220e87347cc402ba8ad52924a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x118b02bc07b) (.leaf 0x3bf0ede3a04b312b10a4828ac9c923848b9))
      (.leaf 0x57f14944cb11c43630951)) (.fork (.leaf 0x1d87382cd79)
      (.leaf 0xf6a3d98e0c37e0d192b84ad7))) (.fork (.fork (.leaf 0x5ddcacf)
      (.leaf 0x48292084819204)) (.fork (.leaf 0xa285099) (.leaf 0x423907034648e1))))))

/-- A part of `db6_5`. -/
def db6_5_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d1) (.leaf 0x101d24648e0))
      (.leaf 0x59dd3a9)) (.fork (.leaf 0x25f12ce4adf) (.leaf 0x59c123838009c7))) (.fork (.fork
      (.fork (.leaf 0x271b049c111) (.leaf 0x425ce8131e08e1)) (.leaf 0x3c80f163c30f02343c8d6))
      (.fork (.leaf 0x2ce137c4de3) (.leaf 0x103e40e8c073000b9d28c48e123248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e35787) (.leaf 0x2cc4ac3271c9bf25708b8)) (.leaf 0x2b919226457))
      (.fork (.leaf 0x27173184c55) (.leaf 0xf743da8f693a1cdf037b0ddb370cd1930e4c342e709d7))) (.fork
      (.fork (.leaf 0x2a292744995) (.leaf 0x130)) (.fork (.leaf 0x147340ed009)
      (.leaf 0x53f106d3a2cc5330c8bdb2f38bc52f04bba299c8e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ab4eab) (.leaf 0xf083c10e803438ba6)) (.leaf 0x63e58ef)) (.fork
      (.leaf 0x161730fcbdb) (.leaf 0x97ca5d44204c48))) (.fork (.fork (.fork (.leaf 0x540c9c1)
      (.leaf 0x166f48e0e00)) (.leaf 0xa8aaa20a85aa0c427cc66)) (.fork (.leaf 0x21b13da4efb)
      (.leaf 0xf263c90f03343c8dd)))) (.fork (.fork (.fork (.fork (.leaf 0x2ce0b37acdcb36acd8)
      (.leaf 0x1c0e6ea108f40f903c40e0df535b8c002e70936)) (.leaf 0xb3decd9)) (.fork
      (.leaf 0x6944d63) (.leaf 0xf773d9cea23a60e0b275c9cb))) (.fork (.fork (.leaf 0x51b4a6b)
      (.leaf 0x2ceb3a00dc8347cd0f2c94ae82920a31)) (.fork (.leaf 0x91bd079) (.leaf 0x8699d6d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30e4c33) (.leaf 0x101329dca48))
      (.leaf 0x275159c562b)) (.fork (.leaf 0x405cbdd) (.leaf 0x6989a44357c928))) (.fork (.fork
      (.fork (.leaf 0xedb24ec8d7) (.leaf 0x8681d68)) (.leaf 0x972a5c096da5ac3c64ae0)) (.fork
      (.leaf 0x14f33d4ce9f) (.leaf 0x3a1cd1f28d4a31230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x815e053) (.leaf 0x42650164050e803768d19343cbba2e9898c)) (.leaf 0x9d7e739)) (.fork
      (.leaf 0x47e4dc5) (.leaf 0x2b7aa2f8f733d80e86383cddb275c994264098e))) (.fork (.fork
      (.leaf 0x3c1cacf) (.leaf 0x3b78edc3b68d7635c8d1528ec93c)) (.fork (.leaf 0x68b502f)
      (.leaf 0xff5347cc5430d8bbe2e748c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x463d18d)
      (.leaf 0x1ed42cf0b322c78ac62b10aba2924a2b)) (.leaf 0x9d6e323)) (.fork (.leaf 0x6a4cbf7)
      (.leaf 0x9c9a71c3c90ae8))) (.fork (.fork (.leaf 0x203326cc94f) (.leaf 0xeeb)) (.fork
      (.leaf 0xade4f57) (.leaf 0x6eb9bac6ea106d40f0f1a347cc3930d0c062b30936)))) (.fork (.fork
      (.fork (.fork (.leaf 0x163b049c099) (.leaf 0x28ac3dd0f6a3d58e812cb89d7))
      (.leaf 0x468119646311823a28a59)) (.fork (.leaf 0x923ce0d) (.leaf 0x3a18ddb373c98f))) (.fork
      (.fork (.leaf 0x6954ae1) (.leaf 0x63d18f263b98ec)) (.fork (.leaf 0x4d3d1e7)
      (.leaf 0x1d6c4e7d313))))))

/-- A part of `db6_5`. -/
def db6_5_55 : Bank ℕ :=
  .fork db6_5_53 db6_5_54

/-- A part of `db6_5`. -/
def db6_5_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264498f) (.leaf 0x190342cd027))
      (.leaf 0x48dd22d)) (.fork (.leaf 0x23252cfcacf) (.leaf 0x571918e355891d))) (.fork (.fork
      (.fork (.leaf 0x219b050c0e9) (.leaf 0x41bcc32)) (.leaf 0x1a3668b1a226860bfb)) (.fork
      (.leaf 0x2a1d37fcdcf) (.leaf 0xa76299c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15e857995e457895e0) (.leaf 0x1a3864fcf673804d932b10a34)) (.leaf 0x28ad91ce445))
      (.fork (.leaf 0x245531bcc41) (.leaf 0x28bea2b109c42590944248dc331c89d7263898c))) (.fork
      (.fork (.leaf 0x28bd2724991) (.leaf 0x125)) (.fork (.leaf 0x12fd40c4ffd) (.leaf
      (words [0x3528ac8e123248bf, 0xbba2e70ae1293ca, 0xa2ce8730d4bf92f6, 0xf3c90eaf3a84e973,
      0x108b41d502])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37e4df5)
      (.leaf 0xe0b2ce8a4828d08b8)) (.leaf 0x6f1d8f9)) (.fork (.leaf 0x5274bd3)
      (.leaf 0x150453e900b))) (.fork (.fork (.fork (.leaf 0x1343) (.leaf 0xa2a))
      (.leaf 0x8c823168c3230241b4c32)) (.fork (.leaf 0x703cf67)
      (.leaf 0x6f11ba85e5178e5e0177e5dd977035acd5930f4c393018bf02f8c930)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa2f68b7) (.leaf 0x409cde52fbc91d)) (.leaf 0xa8b6a1d)) (.fork
      (.leaf 0x18d3364cd57) (.leaf
      (words [0xdb347cba3275c98b, 0x106a3da8f6037c4d, 0x28108c422106e41b, 0x9d063228c310aa4,
      0x28a])))) (.fork (.fork (.leaf 0x4be4a61) (.leaf 0x8bc50a93c10c34)) (.fork
      (.leaf 0x22e94285071) (.leaf 0x4004bc5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f50bd22f40bce) (.leaf 0x9ae26408b9)) (.leaf 0x18e358555c7)) (.fork
      (.leaf 0xea92f64ba7) (.leaf 0x21487440c37))) (.fork (.fork (.fork (.leaf 0x3544917)
      (.leaf 0xf5d2e9cb9c24dc93023808c2)) (.leaf 0x3798ddc3748dc8343ca3a)) (.fork
      (.leaf 0x13413c24e97) (.leaf
      (words [0xa328c491523208bf, 0x8bda2f00bbc2eb4b, 0x528d1f3140c322f7, 0x23a38e8a3a1cd563,
      0x30a41b501c3aa0ea, 0x8978a5e0177651c9, 0x69]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x6fb5be7) (.leaf 0x3788d182924a3423088b9)) (.leaf 0x28c59d76719)) (.fork
      (.leaf 0x1033358cd1f) (.leaf 0x8bda2ee38289d726308dd))) (.fork (.fork (.leaf 0x2b3ca3b)
      (.leaf 0x2315)) (.fork (.leaf 0x5f45021) (.leaf 0x123a48e123048b900129cca4f28e88b9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x41c506f)
      (.leaf 0xdf43464d0f2e70b3b26d08e023588b8)) (.leaf 0x91f631b)) (.fork (.leaf 0x64f4bed)
      (.leaf 0xa3163258b722d8))) (.fork (.fork (.leaf 0x6f1c937) (.leaf 0x15c3)) (.fork
      (.leaf 0x27573dccf27) (.leaf 0x3a1cd1f3100aec2ba8ae22b54ace2924a2b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x13a10564087) (.leaf 0xb3bd0ab3d80f5c3d60f543a04e0231ecb242c808d7))
      (.leaf 0x59c15084e8123838009c9)) (.fork (.leaf 0x8bf4de7)
      (.leaf 0x25f2922631e3ddce8737b0d18343cc402c70ade2b50a3b23708b8))) (.fork (.fork
      (.leaf 0x63acad9) (.leaf 0x543150a5419504)) (.fork (.leaf 0xaded0a9) (.leaf 0x24d48b8))))))

/-- A part of `db6_5`. -/
def db6_5_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa5) (.leaf 0x26b48d6))
      (.leaf 0x4e0536b)) (.fork (.leaf 0xadd4b1d) (.leaf 0x1a2262e8ab1))) (.fork (.fork (.fork
      (.leaf 0x584157) (.leaf 0x28c53dccf563a04e09275899023588b9)) (.leaf 0x6991a5a6941a46357c92a))
      (.fork (.leaf 0x10133abce87) (.leaf 0x69812f53c80f083c08ea13a1cd152eb48dc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6425905) (.leaf 0x4000bc02e98b9d28a88c3)) (.leaf 0x28c597d65af))
      (.fork (.leaf 0xa2fcc61) (.leaf 0xe0a376cdc331489d7))) (.fork (.fork (.leaf 0x2cef271c9a9)
      (.leaf 0x28a3)) (.fork (.leaf 0x15d140c5013) (.leaf 0x40c4bf82fb4ba72c68a4f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c94f23) (.leaf 0x3fd0bc12e98a2a)) (.leaf 0x6975a49))
      (.fork (.leaf 0x177d30f4be3) (.leaf 0x40e8d6a3008932))) (.fork (.fork (.leaf 0x24a4915)
      (.leaf 0x10063a78bce2998091)) (.fork (.leaf 0x231f3dccf09)
      (.leaf 0x6999a62423d03a40c10293578c063000bf62924a2b24d093223848c9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x310c0ff) (.leaf 0x40ed01e355cd4c3460d0e2e98acc2924a3528a88b8))
      (.leaf 0x10124020ffe3fd08e1)) (.fork (.leaf 0x6f34d6d) (.leaf 0x37bc9b5))) (.fork (.fork
      (.leaf 0x5774a77) (.leaf 0xd8035f8d7c)) (.fork (.leaf 0x271d4275089) (.leaf 0x4284e80))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f4c79) (.leaf 0x80e5eca))
      (.leaf 0x699d797)) (.fork (.leaf 0x11932fbcbc1) (.leaf 0x97c2488382c9d0))) (.fork (.fork
      (.fork (.leaf 0x102124548e7) (.leaf 0xe0c37e09b5)) (.leaf 0xb3f2b94a8b28c43dccb3c)) (.fork
      (.leaf 0x5d54ee5) (.leaf 0x6eed789585d5d62b5ca7429c0919)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2452914244e913244a) (.leaf 0xe813788d0f235c8b9)) (.leaf 0xae568bf)) (.fork
      (.leaf 0x51ccd6b) (.leaf 0x3718dc2347cba3264098c))) (.fork (.fork (.leaf 0x106b2b2ca49)
      (.leaf 0x13334058ff23ba0e8b2f64bbd2b10ac02ae8ab02a98aa229dca67297ca57)) (.fork
      (.leaf 0x1bad41b503b) (.leaf 0xd7435c893f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4bbd2eb) (.leaf 0xef23628d19343cb3b27248e123588b8)) (.leaf 0x2b798c262f1)) (.fork
      (.leaf 0x1bd93174c07) (.leaf 0xa2c28a642dd0953da4e803460b3c2ca0b1e275c98c26288e0))) (.fork
      (.fork (.leaf 0x912c995) (.leaf 0x1b95)) (.fork (.leaf 0x3dc4f67)
      (.leaf 0xf723a1ce0c3454ba228ac8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x18f704440af)
      (.leaf 0x3dd0f723d80f563a04dee2ce89d627189b4)) (.leaf 0x6ef9a5663b97863c58ae1)) (.fork
      (.leaf 0x9cb4ddb) (.leaf 0x4e5523248c0b9d272c8c9))) (.fork (.fork (.leaf 0x1bef)
      (.leaf 0x1d687599d64)) (.fork (.leaf 0x577d1a7) (.leaf 0x1d6d272493d))))))

/-- A part of `db6_5`. -/
def db6_5_58 : Bank ℕ :=
  .fork db6_5_56 db6_5_57

/-- A part of `db6_5`. -/
def db6_5_59 : Bank ℕ :=
  .fork db6_5_55 db6_5_58

/-- A part of `db6_5`. -/
def db6_5_60 : Bank ℕ :=
  .fork db6_5_52 db6_5_59

/-- A part of `db6_5`. -/
def db6_5_61 : Bank ℕ :=
  .fork db6_5_45 db6_5_60

/-- A part of `db6_5`. -/
def db6_5_62 : Bank ℕ :=
  .fork db6_5_30 db6_5_61

/-- A part of `db6_5`. -/
def db6_5_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x1d6d37dcd93))
      (.leaf 0x59c5239)) (.fork (.leaf 0x2b0caa5) (.leaf 0x21a0867a19c))) (.fork (.fork (.fork
      (.leaf 0x194705840af) (.leaf 0x42510933dc8e8137b8c783190c5e3170b3a26d08e0))
      (.leaf 0x6f21a6063e17903c80aeb)) (.fork (.leaf 0x9ce4df1) (.leaf 0x3a38e8a3a1cbc12eb4a31))))
      (.fork (.fork (.fork (.fork (.leaf 0x13184c593144c49310) (.leaf 0x4ea8e803464bc82cec9d5))
      (.leaf 0x2ce18c162ff)) (.fork (.leaf 0x6fe4c05) (.leaf 0xb3f2cf642d90b242c0e0f3788c7a)))
      (.fork (.fork (.leaf 0x91b49b5) (.leaf 0x18d9)) (.fork (.leaf 0x1187407cff7)
      (.leaf 0x5e24f08347cd0f301cba62e74ad52924a2b24cc8bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3454d0f) (.leaf 0x1d6c3804d93)) (.leaf 0x6ec5779)) (.fork (.leaf 0x46a4bbd)
      (.leaf 0x3798dc83454a3a))) (.fork (.fork (.fork (.leaf 0x24ec8e1)
      (.leaf 0x2f98be22e7091923808c2)) (.leaf 0x27589cc27089b823848c8)) (.fork (.leaf 0x5dc4f09)
      (.leaf 0x40a4e80347cc3d3010bf62e9cba32924a3528ac914230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x91be46d) (.leaf 0x3dccf563a04ba62cc8a49275c9c8)) (.leaf 0xb3768a5)) (.fork
      (.leaf 0x53d4ded) (.leaf 0x9d2a71e91222d83dc8f583c20e803788ddb275c98b23808d7))) (.fork (.fork
      (.leaf 0x10892ba4a49) (.leaf
      (words [0x2b26d093e235c8bf, 0x8b1c2aa4aa42924a, 0x600d7635d0d152c7, 0x93a1cdee3650d8a3,
      0x3123bf0ef23b78e9, 0x4cc93304c61]))) (.fork (.leaf 0x1bbb41dd03f)
      (.leaf 0xee53a04c042f98abb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b18ac42b08ac0) (.leaf 0xf6b272c8d6)) (.leaf 0x4ea5393)) (.fork (.leaf 0xae5cb3f)
      (.leaf 0x69098da3c08acd))) (.fork (.fork (.fork (.leaf 0x29d48bf)
      (.leaf 0xa314f733d58e813710b9c27588d6)) (.leaf 0x6f39bc46ee9bb035a4936)) (.fork
      (.leaf 0x106d3c24e87) (.leaf 0xffe3a1cd1f3008be82f3cbc72e74a722960a4e28c4915235c8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x193064b992c64a9928)
      (.leaf 0x53f14fa53e501440490103aa8e903a00bda2f00b3c2cc8a6628d08b9)) (.leaf 0x2a2b97c65b3))
      (.fork (.leaf 0xa874c65) (.leaf 0xa2b6729382cdf4376c9d7))) (.fork (.fork
      (.leaf 0x2cfb274c9ab) (.leaf 0x9c3)) (.fork (.leaf 0x15d740ed017)
      (.leaf 0x106d40f1032347cd143124c392e9cba328ac914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d5cf55) (.leaf 0xba72924a2a)) (.leaf 0x6985a4b)) (.fork (.leaf 0x178d3124be9)
      (.leaf 0x3bf8d962b1895e))) (.fork (.fork (.leaf 0x5dfc915) (.leaf 0x102e3578bf624980b9))
      (.fork (.leaf 0x9144f11) (.leaf 0x6ef8d59347cc3c2e9cba32b88a4928d4a2b23088b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x360c0d7) (.leaf 0x10313588d182fe4ba62e70acc28a8928))
      (.leaf 0x56f94564bb91863538915)) (.fork (.leaf 0x1bdd3734d69)
      (.leaf 0x382cde2376c9d726388b8))) (.fork (.fork (.leaf 0x16112b3ca75) (.leaf 0xe983a58e94))
      (.fork (.leaf 0x272f42c508b) (.leaf 0x3dd4e80))))))

/-- A part of `db6_5`. -/
def db6_5_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268499f) (.leaf 0x1902263491f))
      (.leaf 0x5265331)) (.fork (.leaf 0x912cad5) (.leaf 0x51c130835a0933))) (.fork (.fork (.fork
      (.leaf 0x22e3049c0f3) (.leaf 0x10973d98e813830ba6274c8e1)) (.leaf 0x21527fa9e827468c41))
      (.fork (.leaf 0x3784dd7) (.leaf 0x24c8914235c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x585d615) (.leaf 0xd743464b9c2cecac42a9c8b8)) (.leaf 0x9156451)) (.fork
      (.leaf 0x91ccc41) (.leaf 0x108c422106e41a8e873148c342ba8acc))) (.fork (.fork
      (.leaf 0x28c5275c98f) (.leaf 0x1203)) (.fork (.leaf 0x4c4cffd)
      (.leaf 0xeaf3a2ce87347cd0e3018ad5293ca2b24508e123748bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3838e0c3828e08) (.leaf 0x3be8ac728d08b8)) (.leaf 0x6ff592d)) (.fork
      (.leaf 0x14bd312cbd3) (.leaf 0x5f597cc406cbe2))) (.fork (.fork (.fork (.leaf 0x4e4c9bd)
      (.leaf 0x8c3)) (.leaf 0x922a48091da46c41dcc3e)) (.fork (.leaf 0x3bfcee1)
      (.leaf 0x63a98e85e0177e35acc4730fcbf62f98be42f88ba628ac930)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa836a0b) (.leaf 0x35bcd18343cb9c28d48d6)) (.leaf 0xb39eb7b)) (.fork
      (.leaf 0x63a4d59) (.leaf 0xa309014382cdf5378cdc63708d1f27509b8264498c))) (.fork (.fork
      (.leaf 0x13192aa4a5f) (.leaf 0x3824b3929208b8)) (.fork (.leaf 0x22ff42dd06d)
      (.leaf 0xe9928d48bf)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdb)
      (.leaf 0x10a13744d18)) (.leaf 0x1a4d58555cf)) (.fork (.leaf 0x3ba4bad)
      (.leaf 0x201c7ad0c73))) (.fork (.fork (.fork (.leaf 0x35dc941)
      (.leaf 0x2cfc70197cd3dc0e0c3734d0e2ca0a34270098d244c8d6)) (.leaf 0x42d90ac42890983a1ca4e))
      (.fork (.leaf 0x13953d74e95) (.leaf 0xe872e98a31230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c147049c107039c0c) (.leaf 0x28af910cdf92c9cae82b28a34)) (.leaf 0x9cbe723)) (.fork
      (.leaf 0x41e4d1f) (.leaf 0xb37acd8adca73891fe46b42c909c3da8f563c88f183c40f0e37b0ddb2c68994)))
      (.fork (.fork (.leaf 0xdeb2c6ca35) (.leaf 0x2b89)) (.fork (.leaf 0x5f95021)
      (.leaf 0x3a1cd1f2f68ba7293ca2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x423908c4229088) (.leaf 0xe803800d192cc4a5529209c9)) (.leaf 0x96f62ef)) (.fork
      (.leaf 0x1a4b30fcbf7) (.leaf 0xadce46f429cf733a00ddb29209d7))) (.fork (.fork
      (.leaf 0x1c0b26fc937) (.leaf 0x15d9)) (.fork (.leaf 0xa29cf57)
      (.leaf 0x1a57479d18c3c5ca56)))) (.fork (.fork (.fork (.fork (.leaf 0x146f0304091)
      (.leaf 0xa2d90933dace8131e0c5a)) (.leaf 0x167654393a648f89d5)) (.fork (.leaf 0x8c24def)
      (.leaf 0x28c4a2fa8ac97ce5bd42a90924204e8737b0dc4311c9a1))) (.fork (.fork (.leaf 0x63f4aef)
      (.leaf 0x57a15e657915e0)) (.fork (.leaf 0xae350ab) (.leaf 0xd9435d8d193438a4928ac8b8))))))

/-- A part of `db6_5`. -/
def db6_5_65 : Bank ℕ :=
  .fork db6_5_63 db6_5_64

/-- A part of `db6_5`. -/
def db6_5_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464913) (.leaf 0x17a44275039))
      (.leaf 0x473d1b1)) (.fork (.leaf 0x219f2c84ac5) (.leaf 0x9d7a75c9d6a756))) (.fork (.fork
      (.fork (.leaf 0x3ac0cd) (.leaf 0xe813830b9d23808c2)) (.leaf 0x3658d8c3608d783478b9d)) (.fork
      (.leaf 0x28bb380cdc9) (.leaf 0xe873464a3a28c48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148a52214865211482) (.leaf 0x1d6d3830e003464ba62cec8b8)) (.leaf 0x9c66449)) (.fork
      (.leaf 0x22e931a4c39) (.leaf 0x25da429cf703c9ce0b376cdcf3464c533100c3630d09d7))) (.fork
      (.fork (.leaf 0x9d149bd) (.leaf 0xc4d)) (.fork (.leaf 0x11e741fcff3)
      (.leaf 0x25f09220e0c38209d0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3714dc3)
      (.leaf 0xd6e3540d0f)) (.leaf 0x5f7d7d1)) (.fork (.leaf 0x130f301cbc7)
      (.leaf 0xadcaa0a3d4cb1a))) (.fork (.fork (.fork (.leaf 0x11ef) (.leaf 0xf543438b9d23808c2))
      (.leaf 0x59e166e599165a404cbd8)) (.fork (.leaf 0x6924f09)
      (.leaf 0x6ee9a6269298e257715d6469119e40ccd59347cc462b50a35244c8bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x9c7e71d) (.leaf 0x379cd182e709aa)) (.leaf 0xb376a0d)) (.fork
      (.leaf 0x5dc4d51) (.leaf 0x108b347cc523140c3430c88e6))) (.fork (.fork (.leaf 0x11e92b84a55)
      (.leaf 0xa8a4f773dacb3b275c9c7)) (.fork (.leaf 0x74e5099)
      (.leaf 0x103b405cea22964a4f28d4a31)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca4b27) (.leaf 0x2feca2a)) (.leaf 0x230d53ed4a5)) (.fork (.leaf 0x3604ba3)
      (.leaf 0x257894023988c9))) (.fork (.fork (.fork (.leaf 0xbe924548c9)
      (.leaf 0x247c3464c392e708c3)) (.leaf 0x9d2a5e291ea31237dc9c2)) (.fork (.leaf 0x11e73c5ce8b)
      (.leaf
      (words [0x3124508e0230c8bf, 0x8bc02ef0bad29a4a, 0xa00d4a3450bde2f6, 0x23fe0f263c20ea03,
      0x1a44679190463901, 0x14524bc9]))))) (.fork (.fork (.fork (.fork (.leaf 0x1a986a59a946a49a90)
      (.leaf 0x3da0b33)) (.leaf 0x9c86711)) (.fork (.leaf 0x3c6cd15)
      (.leaf 0xb3aab94a86a8c2a2f90a93dd0f603d78f563d50e8137dcc7231808d7))) (.fork (.fork
      (.leaf 0xc332b2ca2b) (.leaf 0x1d81)) (.fork (.leaf 0x177141c501d)
      (.leaf 0x108e3a1cd1e3454ba7293ca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x405d013) (.leaf 0x1bed)) (.leaf 0x7b7dd77)) (.fork (.leaf 0x18e330f4bef)
      (.leaf 0x3a00d182bb0ae82920a31))) (.fork (.fork (.leaf 0x194b274c91f) (.leaf 0xbcb)) (.fork
      (.leaf 0x9c84f27) (.leaf 0x3c9ce872eb4aea)))) (.fork (.fork (.fork (.fork
      (.leaf 0x11c903a407b) (.leaf 0x102f3a04c042f98ac32aa4a2b)) (.leaf 0x58014984cc11c8364095f))
      (.fork (.leaf 0x1eeb382cd7f) (.leaf 0x27568c7a30042090783c18e0e37bcd19343caea2b308dc)))
      (.fork (.fork (.leaf 0x5e34ae3) (.leaf 0x4bc12ee4bb12ea)) (.fork (.leaf 0xa2f5097)
      (.leaf 0x3564a34))))))

/-- A part of `db6_5`. -/
def db6_5_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28e8a34) (.leaf 0xc0724cc8c2))
      (.leaf 0x18e14cf52fb)) (.fork (.leaf 0x9c8caef) (.leaf 0x54413a838209d7))) (.fork (.fork
      (.fork (.leaf 0x27590584111) (.leaf 0x10973dc8f713a04c78)) (.leaf 0x108a420107641b0d19))
      (.fork (.leaf 0x2cef37fcde1) (.leaf 0xbdb2f008c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ead7a5) (.leaf 0x1512526548c4c613164028f533820dea3460ba62e70b392a94a6026d48c3))
      (.leaf 0x91f6471)) (.fork (.leaf 0x272131a4c57) (.leaf 0xf743da8df037b0ddb370cc342e709d7)))
      (.fork (.fork (.leaf 0x2b7526d49a1) (.leaf 0x14e1)) (.fork (.leaf 0x14a541b5009)
      (.leaf 0x41fd0773c3cc3d2e70ad72950a4f28d4a2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b84edf) (.leaf 0xe803140c322f04ba628a88c3)) (.leaf 0x6525933)) (.fork
      (.leaf 0x162f314cbdf) (.leaf 0x9d3a744423cc50))) (.fork (.fork (.fork (.leaf 0x56e4913)
      (.leaf 0xaa3)) (.leaf 0xae5ab8cae0ab78429cc74)) (.fork (.leaf 0x3c9cf09)
      (.leaf 0xe8735b0d623560d4e347cd0f2e9cba32bb0ae22b60ace2924a2b230c8bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2cf4b3cacf0b3bacec) (.leaf 0x1c0e5f5903f4078f683a04df53564d182cc4a35))
      (.leaf 0xb3bece5)) (.fork (.leaf 0x1a6d3714d61) (.leaf 0x22f742d8ddb347c9d7265498e))) (.fork
      (.fork (.leaf 0x148f2adca67) (.leaf 0x920247891c)) (.fork (.leaf 0x9235079)
      (.leaf 0xf77382cd0e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3104c3f)
      (.leaf 0xee124f48d6)) (.leaf 0x59dd659)) (.fork (.leaf 0x40f4c05) (.leaf 0x6ef9bb435bc930)))
      (.fork (.fork (.fork (.leaf 0xefb257c8dd) (.leaf 0x4274dcd)) (.leaf 0x9cda72c9c8a7183c8caee))
      (.fork (.leaf 0x56e4eab) (.leaf 0xc072fdcbe52924a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x21b486ca1b086ba1ac) (.leaf 0xf543830d193438b9d23808c2)) (.leaf 0x9d5e751)) (.fork
      (.leaf 0x4884df1) (.leaf 0x9ca4df4376c9d7))) (.fork (.fork (.leaf 0x3c94aef)
      (.leaf 0x57813123bf0ef23b78e873454b3c2c74aa9297ca552924a2b235c8bf)) (.fork
      (.leaf 0x1a4b41dd02f) (.leaf 0xd1f3140bbe2eb4ba228c48c3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x11a646911a2468119e) (.leaf 0x1bfe5f18f5537f8df12cc49c626e48e0235c8b8))
      (.leaf 0x8bc62dd)) (.fork (.leaf 0x6e7cc03) (.leaf 0xae1ab84380cddb))) (.fork (.fork
      (.leaf 0x21a126e495b) (.leaf 0x18bf)) (.fork (.leaf 0xae14f69)
      (.leaf 0xf1a3a1cd1f314cba62e74ad52924a2b24c891423208bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16790584099) (.leaf 0x10b240290003a04e0e3830c783190ba626a88e0))
      (.leaf 0x51d946c51894583a90a69)) (.fork (.leaf 0x9714ddb) (.leaf 0x4254c5f))) (.fork (.fork
      (.leaf 0x1a73) (.leaf 0x651194264f993c)) (.fork (.leaf 0x4e5522d)
      (.leaf 0x2b18aa82924a2b))))))

/-- A part of `db6_5`. -/
def db6_5_68 : Bank ℕ :=
  .fork db6_5_66 db6_5_67

/-- A part of `db6_5`. -/
def db6_5_69 : Bank ℕ :=
  .fork db6_5_65 db6_5_68

/-- A part of `db6_5`. -/
def db6_5_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x6fb57a4))
      (.leaf 0x18ed47a518d)) (.fork (.leaf 0x1ed92ca4ab1) (.leaf 0x923a48c922a488))) (.fork (.fork
      (.fork (.leaf 0x1b83032c0c1) (.leaf 0x42510933dcce8131e0c5c27588e1))
      (.leaf 0x7041aa865017d83da0b31)) (.fork (.leaf 0x28a137c4dc3)
      (.leaf 0xe813808dfe37e0dee37a8d1934549ca23848dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x139a4e613964e51392) (.leaf 0x3ba0edc2b08aa82a90aa2256893c)) (.leaf 0x8c9e301))
      (.fork (.leaf 0x8074c6f) (.leaf 0xae5a489429cf273a04e0b376cdc3347cbad2ce88e7))) (.fork (.fork
      (.leaf 0x976c9c1) (.leaf 0x1bb3)) (.fork (.leaf 0x119f40ecff9) (.leaf
      (words [0x3224508dd230c8bf, 0x4ad72b40a4928ac9, 0x47cd143118ba62e7, 0xe3dc0f243c68e873,
      0xa5463b17945e3907, 0x6f31])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x358cd61)
      (.leaf 0x1d6c37dcd75)) (.leaf 0x5e4d77f)) (.fork (.leaf 0x11fd3184bc1)
      (.leaf 0x8bba2e43c14aca))) (.fork (.fork (.fork (.leaf 0x26dc8e7)
      (.leaf 0xba72e70aec28a88e1)) (.leaf 0x3dd8f6c3d88f583a04bac)) (.fork (.leaf 0x6374f05)
      (.leaf 0x1028301cbf02f98be22924a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x96ee5b9)
      (.leaf 0xa3128b2a2c28aca298dc43460c5e264098c)) (.leaf 0xa31e8a9)) (.fork (.leaf 0x593cde3)
      (.leaf 0x271e9c72711))) (.fork (.fork (.leaf 0x4644a59) (.leaf 0xeaa3a1cbde2f68a72)) (.fork
      (.leaf 0x6ffd03f) (.leaf 0x119f3a58a5f239c8dc23248b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2bb8aec2ba8ae8) (.leaf 0x3718dc23460b9c264098c)) (.leaf 0x51c545b)) (.fork
      (.leaf 0xd0f2e9cb9d) (.leaf 0x6fa17b0))) (.fork (.fork (.fork (.leaf 0xb1d26e48bf)
      (.leaf 0xf763a04ba627588d6)) (.leaf 0x9c825b891422e8373c998)) (.fork (.leaf 0x3a54e8b)
      (.leaf 0xf263c208dc)))) (.fork (.fork (.fork (.fork (.leaf 0x694da4d) (.leaf 0x15104ea0e08))
      (.leaf 0x2b9597c65bd)) (.fork (.leaf 0xb3dcc7b) (.leaf 0x9d7e7293c98f223a1cdf4376c9d7)))
      (.fork (.fork (.leaf 0xbbf295ca31) (.leaf 0x25df)) (.fork (.leaf 0x16354265017)
      (.leaf 0x14ac41e500b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ddcf75)
      (.leaf 0xb3dcb38)) (.leaf 0x6efdbb5)) (.fork (.leaf 0x5f04be5) (.leaf 0x3d98dfe2cb89c6)))
      (.fork (.fork (.leaf 0x17d92724915) (.leaf 0x10983720c60264011b)) (.fork
      (.leaf 0x25d53d54f19) (.leaf 0xd4a347cd142eb0ba328ac91423248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x40ac0af) (.leaf 0x9cfa7388c1a3003d64e012cc4a4828d0a2a27208b9))
      (.leaf 0x578947a4c491aa35c893d)) (.fork (.leaf 0x35f4d73)
      (.leaf 0x2b7d9d727569d2a74891ce3128c4106e3dcce87376ca4928c498f))) (.fork (.fork
      (.leaf 0x16712cc4a73) (.leaf 0x46211864611180)) (.fork (.leaf 0x9d5d08f)
      (.leaf 0x371cd0e))))))

/-- A part of `db6_5`. -/
def db6_5_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc) (.leaf 0x17a4265c915))
      (.leaf 0x5755305)) (.fork (.leaf 0x96ccadf) (.leaf 0x53293623708991))) (.fork (.fork (.fork
      (.leaf 0x444107) (.leaf 0x10973dc8f6b3d78f563a04e0b37acb1a)) (.leaf 0xaec2b88ad82b38a35))
      (.fork (.leaf 0x2b8537fcdd9) (.leaf 0x3be8a4e28eca3124f48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x175a5d617565d51752) (.leaf 0xd192cecaa929248b8)) (.leaf 0x2b7391ae457)) (.fork
      (.leaf 0x25c931e4c47) (.leaf 0x4eb13aa4e7cf773d9ce98))) (.fork (.fork (.leaf 0x2a1326f4999)
      (.leaf 0x1651)) (.fork (.leaf 0x1453406d007) (.leaf
      (words [0x3528ac8e123748bf, 0xcb9c2b58acc293ca, 0xab8ea83a28e87311, 0x53c64f103c18f043,
      0x107])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a5ce95) (.leaf 0x167734649b7))
      (.leaf 0x63b58db)) (.fork (.leaf 0x15db301cbdf) (.leaf 0x814a034))) (.fork (.fork (.fork
      (.leaf 0x527495d) (.leaf 0x1d6d48e51c247011ae46a0df7)) (.leaf 0xa3028b6a2b28a2424cc5a))
      (.fork (.leaf 0x3be4eef) (.leaf 0x6f15bb540f103a3c88f1a3a1cd1f343cc5230f0acc)))) (.fork
      (.fork (.fork (.fork (.leaf 0xade6b75) (.leaf 0xe813460b3e2920a35274c932249c8b8))
      (.leaf 0xae56b7b)) (.fork (.leaf 0x193d37fcd59) (.leaf
      (words [0x603140c322e8c98a, 0xcdd03708d1f31b8c, 0xbd90b24250e81376, 0xc972a464918a2fc8,
      0x9cd272e9c425c])))) (.fork (.fork (.leaf 0x139f2cbca5d) (.leaf 0x3824ddb31c09d7)) (.fork
      (.leaf 0x24454255077) (.leaf 0x6fa17a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fecbf9) (.leaf 0x2cf4a48)) (.leaf 0x21a7599d603)) (.fork (.leaf 0x31f4bad)
      (.leaf 0x53094a4))) (.fork (.fork (.fork (.leaf 0x38349d5) (.leaf 0x3830e0237e0dee))
      (.leaf 0x8bfa2f48baa2e03c0cad0)) (.fork (.leaf 0x14a33c0ce9f)
      (.leaf 0x107f3a34e87347cba729cca5928d4a3124a88c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7badee9) (.leaf 0x3a04df02e74a49)) (.leaf 0x2cdd9d06737)) (.fork (.leaf 0x380cd1f)
      (.leaf 0xdc6370898f))) (.fork (.fork (.leaf 0x3ab4a77)
      (.leaf 0xb386a2a42dd0b24280f54373cb1c26b08e7)) (.fork (.leaf 0x18fd423d029)
      (.leaf 0xe87347cbbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x42a50a7)
      (.leaf 0x3460ba728d48e123088b8)) (.leaf 0x9c662d9)) (.fork (.leaf 0x1a65315cbfb)
      (.leaf 0x2a2b3824ddb275c9b5))) (.fork (.fork (.leaf 0x1d87275c93d) (.leaf 0x15e3)) (.fork
      (.leaf 0xa84cf5f) (.leaf 0x6f055c4463103e301cc022b84ad524dc932239c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15c302bc099) (.leaf 0xa8a2a1d)) (.leaf 0x40e102e409101a3a00a49))
      (.fork (.leaf 0x91bcdef) (.leaf 0x3a18ddb373cc57263c8c2))) (.fork (.fork (.leaf 0x68f4ac7)
      (.leaf 0x5f217c65f117c0)) (.fork (.leaf 0xb3dd0b7) (.leaf 0xeaf2f6cba6))))))

/-- A part of `db6_5`. -/
def db6_5_72 : Bank ℕ :=
  .fork db6_5_70 db6_5_71

/-- A part of `db6_5`. -/
def db6_5_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944) (.leaf 0x25ab6955903))
      (.leaf 0x275148e51f3)) (.fork (.leaf 0x8bacad1) (.leaf 0xb3facfcb3eacf6))) (.fork (.fork
      (.fork (.leaf 0x1fe103cc0e1) (.leaf 0xf743dc8e81382c9d6)) (.leaf 0x58015f657b15e24040bd9))
      (.fork (.leaf 0x2a1137c4dcf) (.leaf 0x3a1cd142ef4bad29c88d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x545d511) (.leaf 0x75b4edf2cc4b25)) (.leaf 0x9d4e47d)) (.fork (.leaf 0x311cc3d)
      (.leaf 0x2a2aa8a272697c245291423248ba8f24373caec2ba8ae8275c998))) (.fork (.fork
      (.leaf 0x28a126d4991) (.leaf 0x1633)) (.fork (.leaf 0x4914ff9)
      (.leaf 0x3aa4ea13a5ce8b3a1cd1f3438ba72b58ad5293ca2b24c891423848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x379cde5) (.leaf 0x3dd0f6a3d80f5c3a04e0a29209d2)) (.leaf 0x6ea58e1))
      (.fork (.leaf 0x14532f8cbcf) (.leaf 0x27589b823848c8))) (.fork (.fork (.fork
      (.leaf 0x4bcc91f) (.leaf 0x2e9ca2b)) (.leaf 0x7061c0e7011bfa40e4c00)) (.fork
      (.leaf 0x6ea4f05) (.leaf 0xe80347cba62e8c93224508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x275e9d7275a9d62756) (.leaf 0x103d3a04d6e343ca4928d08c3)) (.leaf 0xa8aea0d)) (.fork
      (.leaf 0x17d737fcd4b) (.leaf 0x11df41fd0773fe0ff6))) (.fork (.fork (.leaf 0x12392cc4a55)
      (.leaf 0x23228c790713dccf063c08e87)) (.fork (.leaf 0x863d0b3) (.leaf
      (words [0x942ef0a732984a31, 0x901a4058ff73aa0e, 0xf103840c9028407, 0x8464118e46191804,
      0x5ca469119e466919, 0x5751]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f00bbe2ef0bba) (.leaf 0xf0530e4ba6)) (.leaf 0x177f585d5bd)) (.fork
      (.leaf 0xde331fcba3) (.leaf 0x17665d20be7))) (.fork (.fork (.fork (.leaf 0xc6526548c3)
      (.leaf 0xf57)) (.leaf 0x26a099e265098a23748b8)) (.fork (.leaf 0x4bace95) (.leaf
      (words [0xd6297c914230c8bf, 0x4bf02f98be42e8ca, 0x528d1f3450c5330e, 0x57215c63c60e963,
      0x61557715d657495d, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x6ee5bb7)
      (.leaf 0xf773dc8d0e2ce88d6)) (.leaf 0x28b39d16711)) (.fork (.leaf 0xf753834d15)
      (.leaf 0x274a9d20f23382cdf4376c9d7))) (.fork (.fork (.leaf 0x358ca3b) (.leaf 0x1235)) (.fork
      (.leaf 0x17a14255021) (.leaf
      (words [0x54293ca3523848b9, 0xbba2e70aee2980a, 0xa60e8c2f68bd82f1, 0x941d4ffc3fd0f193,
      0x162f4d6d1e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40ed039)
      (.leaf 0x7058e0f35bcd182e708e0)) (.leaf 0x91562f1)) (.fork (.leaf 0x18fd315cbf1)
      (.leaf 0xb39aa2b3824de2376cdc82ccca2a275c98e))) (.fork (.fork (.leaf 0x1ab12744927)
      (.leaf 0x15bb)) (.fork (.leaf 0x27493d84f27) (.leaf 0x16213124c3f2e748c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1311032c087) (.leaf 0xe812924a2a)) (.leaf 0x59414e84e0121837809af))
      (.fork (.leaf 0x21bf382cd97) (.leaf 0xe0c380cddb346498f))) (.fork (.fork (.leaf 0x630cab1)
      (.leaf 0x51d947451c9470)) (.fork (.leaf 0xa87509d) (.leaf 0x10b326bc8e0))))))

/-- A part of `db6_5`. -/
def db6_5_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0x10953724d18))
      (.leaf 0x21a14e35337)) (.fork (.leaf 0xa2dcb2f) (.leaf 0x12fc4bc8a61))) (.fork (.fork (.fork
      (.leaf 0x2b890564131) (.leaf 0x3dcce8131e09d6)) (.leaf 0x5e5178a5e017763534916)) (.fork
      (.leaf 0x3824dff) (.leaf 0x40e90203ff4e87347cc022fa0bcf2f1ca722960a4e28c4915235c8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x18ea63a18e663918e2)
      (.leaf 0x7b28dff37b4ba62e74a2a251c8c2)) (.leaf 0x9d465e5)) (.fork (.leaf 0x31ecc5d) (.leaf
      (words [0x573148b3a29249d7, 0x8f063820dc3343cc, 0x25106e41b0f743da, 0xa8c8a30e8bb90964,
      0x8bea2e28ae97c25d, 0x2cf6add2b72a30a])))) (.fork (.fork (.leaf 0x2cdf26e49ad)
      (.leaf 0x17c3)) (.fork (.leaf 0x15bf4085015) (.leaf 0x3aa4e87347cd0e30d4ba723748b8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c48f103c38f0c) (.leaf 0x3648d743464b9c))
      (.leaf 0x1d696a65a1d)) (.fork (.leaf 0x177130d4be3) (.leaf 0x3fd0e8c2ef0a54))) (.fork (.fork
      (.fork (.leaf 0x59ac9c1) (.leaf 0x0)) (.leaf 0x2eb0ba228c08c8)) (.fork (.leaf 0x23053d64f09)
      (.leaf 0x6f19bbf6eb9ba85dd97703c60e80347cd142e98ba32b848bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2acc0d7) (.leaf 0x25cc972a4649189bf742c508840ecd6d34608e0))
      (.leaf 0xbdc2f48bc82ef88c3)) (.fork (.leaf 0x6ec4d6d)
      (.leaf 0xa2810b737c4dec3788dc83450c602e8c991239c8b8))) (.fork (.fork (.leaf 0x15072cbca67)
      (.leaf 0xbc82f18bc4)) (.fork (.leaf 0x976d081) (.leaf 0x37bcd18)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3184c5f) (.leaf 0xd792a94a34)) (.leaf 0x68b575f)) (.fork
      (.leaf 0x42d4c7f) (.leaf 0x27388c00def))) (.fork (.fork (.fork (.leaf 0xf7127448d7)
      (.leaf 0xd9235d0b9c)) (.leaf 0xb3cab8aa88a8ba3d9cb32)) (.fork (.leaf 0x162d3c94eaf)
      (.leaf 0x3a1cd1f3010bf72e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c4630d) (.leaf
      (words [0xb4264098c235c8b9, 0x8ba62c78b1c27189, 0x7b0dcc3720dc431e, 0xe42a90a04258e813,
      0x2a0]))) (.leaf 0xade68a9)) (.fork (.leaf 0x4e34ded)
      (.leaf 0xa2fa74b3d7ce87382cddb275c98e239c8d7))) (.fork (.fork (.leaf 0x1007299ca49)
      (.leaf 0x11c53fd0ff22f4cbbe)) (.fork (.leaf 0x1a8b42cd031) (.leaf 0x41c4f0430d0a4f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x12144849210483920c)
      (.leaf 0xf553bc8ee03628d75343ca34274495c2560948)) (.leaf 0x28c78c8e2e1)) (.fork
      (.leaf 0x1bc13124c03) (.leaf 0x2cdeb362a2aa29a8a03d98c7b2cf0b282c80b1e28d08b8))) (.fork
      (.fork (.leaf 0x8bdc9af) (.leaf 0xabd)) (.fork (.leaf 0xb3dcf77) (.leaf
      (words [0x3424c8914239c8dd, 0x8c022eb4ae12b549, 0x47cd14315cc4a301, 0xe3c38ea83a28e873,
      0x6eb978]))))) (.fork (.fork (.fork (.fork (.leaf 0x17d505640a3)
      (.leaf 0xb3d2cea3dc4f6b3a04e023724b9d26bc99f265c8e1)) (.leaf 0x6ea9a4263697723c08acd)) (.fork
      (.leaf 0x97d4e0f) (.leaf 0xdf52e749cb))) (.fork (.fork (.leaf 0x6ee4ad9)
      (.leaf 0x6ec1bae6eb1ba8)) (.fork (.leaf 0x52351c5) (.leaf 0x86edecb))))))

/-- A part of `db6_5`. -/
def db6_5_75 : Bank ℕ :=
  .fork db6_5_73 db6_5_74

/-- A part of `db6_5`. -/
def db6_5_76 : Bank ℕ :=
  .fork db6_5_72 db6_5_75

/-- A part of `db6_5`. -/
def db6_5_77 : Bank ℕ :=
  .fork db6_5_69 db6_5_76

/-- A part of `db6_5`. -/
def db6_5_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0x1eca26d4947))
      (.leaf 0x178947a5185)) (.fork (.leaf 0x1d6f2c9caa5) (.leaf 0x8c7231a8c62316))) (.fork (.fork
      (.fork (.leaf 0x1a5904240b9) (.leaf 0x3dd0f563d50e8137b8dec27509d226e49b626d08e1))
      (.leaf 0x6fd9a8e64997be)) (.fork (.leaf 0x9d5ce09) (.leaf 0x38349d3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4ccd331) (.leaf 0x3800bdb23848c2)) (.leaf 0x2cfd8c962ff)) (.fork
      (.leaf 0x1d61) (.leaf 0x3dc8e0f28ec9d2))) (.fork (.fork (.leaf 0x96cc995) (.leaf 0xc43))
      (.fork (.leaf 0x1193409cff9) (.leaf
      (words [0x3b28ac9d023748bf, 0x4be22e98ad72924a, 0xe4c063008bec2f9, 0x83578d553450c403,
      0x1e3dc0e873830e0, 0x397765dc103e40e9, 0x1bcc69217945e])))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3544d4f) (.leaf 0x7b45eca)) (.leaf 0x705d7df)) (.fork (.leaf 0x11d930d4bc1)
      (.leaf 0x6489904))) (.fork (.fork (.fork (.leaf 0x109d26548e1)
      (.leaf 0x10a931ccc032e9cb9c28d48c2)) (.leaf 0xe0a3800df637b0d19)) (.fork (.leaf 0x5f34f5d)
      (.leaf 0x3560a3524548bf)))) (.fork (.fork (.fork (.fork (.leaf 0x923e489)
      (.leaf 0xe813788d0f26f099626308d7)) (.leaf 0xb3fe8c7)) (.fork (.leaf 0x5714d55)
      (.leaf 0xa83272342a90a04258f27382cddb275c9b526b09aa26408c3))) (.fork (.fork (.leaf 0x2cf4a4f)
      (.leaf 0xd0e2e70a4e28d08bf)) (.fork (.leaf 0x1bdd4275039) (.leaf 0x3dccb3d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b44acd) (.leaf 0x3604b9c)) (.leaf 0x587d4b7))
      (.fork (.leaf 0xb3dcb3f) (.leaf 0x6f017883c60ae1))) (.fork (.fork (.fork (.leaf 0xab7253c8b9)
      (.leaf 0x3a04e0e3820ba627589b6)) (.leaf 0x9c4a5aa910a2da371498a)) (.fork (.leaf 0x425ce87)
      (.leaf 0x3ff4bc9)))) (.fork (.fork (.fork (.fork (.leaf 0x653594b)
      (.leaf 0x10384048ff83438bdf2f68bbd2e9ca3428a88e0235c8c2)) (.leaf 0x2b7d976e5bd)) (.fork
      (.leaf 0xae44c6f) (.leaf 0x275c9d22729976a31e429d08c41e0f093a1cddb3464c46))) (.fork (.fork
      (.leaf 0x274c9b5) (.leaf 0x17cb)) (.fork (.leaf 0x160f41c5015)
      (.leaf 0x4238e87347cd0f293ca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3da4f67) (.leaf 0x3a04a562920a3528a88b9)) (.leaf 0x6aada9b)) (.fork
      (.leaf 0x178f314cbe9) (.leaf 0x4260dc83180990))) (.fork (.fork (.leaf 0x17b12684915)
      (.leaf 0xefe3658ac625780e9)) (.fork (.leaf 0x247d3da4f0d)
      (.leaf 0xe873560d1f3438ba72e8cad829248b8)))) (.fork (.fork (.fork (.fork (.leaf 0x3bac0d7)
      (.leaf 0x3a04d182e98acc28d48b8)) (.leaf 0x57414684c011983580929)) (.fork
      (.leaf 0x1bfd37c4d6f) (.leaf 0xddb275c98e))) (.fork (.fork (.leaf 0x58c4a73)
      (.leaf 0x10003ff8ffc)) (.fork (.leaf 0x9d2508d) (.leaf 0x27589b823808c3))))))

/-- A part of `db6_5`. -/
def db6_5_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ab) (.leaf 0x5ed57a4))
      (.leaf 0x54453a9)) (.fork (.leaf 0x247d2cc4ad5) (.leaf 0x15fe471895d))) (.fork (.fork (.fork
      (.leaf 0x2441046c0ff) (.leaf 0x10973d9ce813830e0231e0ba626dc8e1)) (.leaf 0x86820387b41d68))
      (.fork (.leaf 0x2b7d37d4dd7) (.leaf 0x56f95b84bb92ec406d0002fa4bdc2f68bd82eb4a31)))) (.fork
      (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf 0x3464b9c2cec8b8))
      (.leaf 0x918e455)) (.fork (.leaf 0x25b331a4c47) (.leaf 0x2300429cdea376cdc32e8c9d7))) (.fork
      (.fork (.leaf 0x2a0b26cc995) (.leaf 0x244f)) (.fork (.leaf 0x4e45001)
      (.leaf 0x3fd0eaa3a30c4730fcbbb293ca3a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a1ce81) (.leaf 0xae590a63a00def37b0ddb)) (.leaf 0x63458bb)) (.fork
      (.leaf 0x15bd2fa4bdf) (.leaf 0x1ab66ab1aa26a61031))) (.fork (.fork (.fork (.leaf 0x4eb49d7)
      (.leaf 0xd77)) (.leaf 0x97d25ea97825d64204c4a)) (.fork (.leaf 0x1d873ddcedd) (.leaf
      (words [0x4924a892924508dd, 0x8be52bbcadf2b5ca, 0x124c3d30e4c342fd, 0x4357cd4d343cc533,
      0x8241b103c3c30f0, 0xd1bae63797924635, 0x1bc06e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a2ea8b2a2aa8a2a26) (.leaf 0x371cd18343ca35249c91f)) (.leaf 0xadeeb79)) (.fork
      (.leaf 0x19053714d57) (.leaf 0x10b642c8de2376cc7b31a09d7))) (.fork (.fork (.leaf 0x4d8ca5d)
      (.leaf 0x3a1ce09376cc7f31c09d7)) (.fork (.leaf 0x8c6d071) (.leaf 0x6481902)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be7) (.leaf 0x1eca3d54ee7))
      (.leaf 0x1bc558855df)) (.fork (.leaf 0xf17311cba7) (.leaf 0x3158c382e748c8))) (.fork (.fork
      (.fork (.leaf 0x37949ad) (.leaf 0xe0837f8df437a8b9c)) (.leaf 0x6a29a8069d9a6c)) (.fork
      (.leaf 0x3aa4e9f) (.leaf 0x18e952b1461)))) (.fork (.fork (.fork (.fork (.leaf 0x75f5d77)
      (.leaf 0x42590944248d18317098c)) (.leaf 0x9cbe729)) (.fork (.leaf 0x10a13744d1f)
      (.leaf 0x97c648e9232472423908c3c58ade))) (.fork (.fork (.leaf 0xe0b2cfca3b)
      (.leaf 0x3720a4828a89ae26b09a226608d7)) (.fork (.leaf 0x18e141c5027)
      (.leaf 0x101f2fa0be2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4265093)
      (.leaf 0x3dace813808d192cc4b252c84a5828d49d123848b8)) (.leaf 0x976e30d)) (.fork
      (.leaf 0x1a55311cbf9) (.leaf 0x3c24e8730d0acc))) (.fork (.fork (.leaf 0x256c93d)
      (.leaf 0x1301)) (.fork (.leaf 0xa2fcf73) (.leaf 0x3a1cd1f2e9caea29248b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14d7049c091)
      (.leaf 0xb3eacf6b3d2cf2a892a223ddcf673a04e033708b3a2c70998)) (.leaf 0x3018bfc2fc8be82eb0a2b))
      (.fork (.leaf 0x8c94e0f) (.leaf 0x42d90b431f4c6028d08b8))) (.fork (.fork (.leaf 0x6514b33)
      (.leaf 0x59a96685999664)) (.fork (.leaf 0xb3a50b5) (.leaf 0x10163fe0d19))))))

/-- A part of `db6_5`. -/
def db6_5_80 : Bank ℕ :=
  .fork db6_5_78 db6_5_79

/-- A part of `db6_5`. -/
def db6_5_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931) (.leaf 0x190331e4bf7))
      (.leaf 0x47cd1df)) (.fork (.leaf 0x2b54acb) (.leaf 0xa8baa2ca8aaa28))) (.fork (.fork (.fork
      (.leaf 0x3ac0d7) (.leaf 0x42590953dc8e8131e09d726b88c2)) (.leaf 0x47211be46d11aa3fc8bbd))
      (.fork (.leaf 0x28bf382cdc9) (.leaf 0xd4d347cb9c28a891624508c2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14da53614d653514d2) (.leaf 0x219e75b4f673bf0e0837f8df73650d192cecac429208b8))
      (.leaf 0x9cde467)) (.fork (.leaf 0x8c04c39) (.leaf 0x429ce87376cc5330d0bad28ec8dc))) (.fork
      (.fork (.leaf 0x26bc991) (.leaf 0x1bbd)) (.fork (.leaf 0x121542a4ff9)
      (.leaf 0x420503840c8d1f311cc062eb0ba32b8ca2b24d8914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3744dcd) (.leaf 0x41b0f092e98acc)) (.leaf 0x696d8ed)) (.fork (.leaf 0x1353312cbc9)
      (.leaf 0x2b7aa848f61))) (.fork (.fork (.fork (.leaf 0x48ec9cb) (.leaf 0x3d60ba723848c2))
      (.leaf 0x5f817d65f317c24084be2)) (.fork (.leaf 0x6a94f67)
      (.leaf 0xe803560d1f30f4c072fd8ba62e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9cf6739) (.leaf 0x3a04d6f343c8e0)) (.leaf 0xb3dea2f)) (.fork (.leaf 0x5e3cd51)
      (.leaf 0x2cd842a90a0422d06e41a8f6a3d80df1376cdc2347cc342e8cb3a26408b8))) (.fork (.fork
      (.leaf 0x485ca55) (.leaf 0x2b96ae4ab9042a4f743dc0dec31c09a1)) (.fork (.leaf 0x7fd507f)
      (.leaf 0x40f103840bd02840490073fe0ff63a60d1f2eeca582958a3528c48b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cfcb39) (.leaf 0x27563a00d192e70aec2ba0a4828a88e1))
      (.leaf 0x54454fb)) (.fork (.leaf 0xdc53184ba3) (.leaf 0x4cc93143ff8bc5))) (.fork (.fork
      (.fork (.leaf 0x254c8c9) (.leaf 0x3a048d6)) (.leaf 0x9d625f09222320382c9d0)) (.fork
      (.leaf 0x485ce91) (.leaf 0x3fd4d1f3140c322f00bbc2eb4ba328c48c8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1b886e19b846e09b80) (.leaf 0x371099123808c2)) (.leaf 0x9cbe717)) (.fork
      (.leaf 0xf5737bcd15) (.leaf 0x8c3106d27289b826d88c3))) (.fork (.fork (.leaf 0x31e4a2b)
      (.leaf 0x2b8f)) (.fork (.leaf 0x178741fd01b) (.leaf 0x3a1cd1e3454ba7293ca2b23848bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x40a90284099024) (.leaf 0x21b5))
      (.leaf 0x86edeeb)) (.fork (.leaf 0x18ed311cbf1)
      (.leaf 0x9d590b242610953da4e8037f8ddb3714c7e3170ba32cf0b282c789aa26388d7))) (.fork (.fork
      (.leaf 0x1a6d2634929) (.leaf 0xbd5)) (.fork (.leaf 0x27413d64f23)
      (.leaf 0x63e0f243c80f193c18f023a1cd57347cc402fb0b9d2b8491e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x122b053c07b) (.leaf 0xb3bace442d0c78)) (.leaf 0x58c94ca4d891fa370898d)) (.fork
      (.leaf 0x21a137c4d93) (.leaf 0x27563d9ce87380cded376cb3b2c80a4926c898f))) (.fork (.fork
      (.leaf 0x5f1cb21) (.leaf 0x13544d4934e)) (.fork (.leaf 0x429d09d) (.leaf 0xe0f2ceca34))))))

/-- A part of `db6_5`. -/
def db6_5_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a55) (.leaf 0xf7527548d6))
      (.leaf 0x1a634d7d305)) (.fork (.leaf 0x27512cc4aeb) (.leaf 0x40f90203a18a4f))) (.fork (.fork
      (.fork (.leaf 0x4ec127) (.leaf 0x3a04e0c31e0ba627589d4)) (.leaf 0x53094b852b94a4)) (.fork
      (.leaf 0x2cfd3834de7) (.leaf 0x41b906c41a8e8730d0a4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17dc5f697d85f597d4) (.leaf 0x3dccf5c3a04ba6275c9c8)) (.leaf 0x922e47d)) (.fork
      (.leaf 0x9d1cc53) (.leaf 0xf743da8ddb370cc342e709d7))) (.fork (.fork (.leaf 0x2b87271c99f)
      (.leaf 0x25c1)) (.fork (.leaf 0x540d00b) (.leaf
      (words [0x2b24a48e123748bf, 0x8acc29c8a4f28d4a, 0xa1cd60311cb9c2b5, 0x3c18f043aa0e8a3,
      0x18646010753c64f1, 0x6ed95be56e1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3becef9)
      (.leaf 0x40f10323018c022e9cb9c28ac914)) (.leaf 0x6f05a55)) (.fork (.leaf 0x2fb4be3)
      (.leaf 0x2b96ae32b82ade10a7))) (.fork (.fork (.fork (.leaf 0x575c937) (.leaf 0x3dc89d2))
      (.leaf 0xb3f2cf2b3a2cde42ccc7c)) (.fork (.leaf 0x8bf4f09)
      (.leaf 0x3a1cd6c3588d583538d1f343cc5030d0c322eb4ba32bb0ae22b60a4928ac8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x252c0d7) (.leaf 0x108f41b906a409cd573150c502fbcba628a891e))
      (.leaf 0xb3decf5)) (.fork (.leaf 0x1a9b37dcd5f) (.leaf 0xf243c18ddb26548b9))) (.fork (.fork
      (.leaf 0x5374a67) (.leaf 0xa602978a5c)) (.fork (.leaf 0x25bf429d07f) (.leaf 0x31f4ba6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x315cc53) (.leaf 0x485120e3fd0e913a30ba6))
      (.leaf 0x639577d)) (.fork (.leaf 0x4234c55) (.leaf 0x9c7a2e6373c996))) (.fork (.fork (.fork
      (.leaf 0xf5326cc8d7) (.leaf 0xf272e98aea)) (.leaf 0xb36ab72a82a8a23d64b1a)) (.fork
      (.leaf 0x16113c24eab) (.leaf 0x1ba86928f223c20e803560d152e98a352458914)))) (.fork (.fork
      (.fork (.fork (.leaf 0x8bae2e9) (.leaf 0x42d10a64258e813790dda343cc7a268c99026288d7))
      (.leaf 0xa87e8b7)) (.fork (.leaf 0x4c2cd6b) (.leaf 0x3d7ce813788ddb275c9ca262c8d7))) (.fork
      (.fork (.leaf 0x3dd4b3f) (.leaf 0xf693d7cedd)) (.fork (.leaf 0x1a63422d031)
      (.leaf 0x1b805d20ee03a04bad2a98a2b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x478d1dd)
      (.leaf 0xb3b274c8d7230c8b8)) (.leaf 0x28a98c162e1)) (.fork (.leaf 0x1bad30e4c07)
      (.leaf 0xe09376c9d726b88e1235c8b9))) (.fork (.fork (.leaf 0x21bf274c95f) (.leaf 0x1601))
      (.fork (.leaf 0xb37cf59)
      (.leaf 0x25f08c39c166fe103c3dc0e873830e08357cbed2f9ca4928eca2b27408bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x177303cc0a3) (.leaf 0xf743dc8f563a04c783190b1c275c9b4))
      (.leaf 0x1b8068618b05d20aa7)) (.fork (.leaf 0x976cdf7) (.leaf 0xe0237b4bd82ee8ba226d88e1)))
      (.fork (.fork (.leaf 0x6e4cab1) (.leaf 0x6999a646989a60)) (.fork (.leaf 0x516d191)
      (.leaf 0x1ecb48951c1))))))

/-- A part of `db6_5`. -/
def db6_5_83 : Bank ℕ :=
  .fork db6_5_81 db6_5_82

/-- A part of `db6_5`. -/
def db6_5_84 : Bank ℕ :=
  .fork db6_5_80 db6_5_83

/-- A part of `db6_5`. -/
def db6_5_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c2) (.leaf 0x6f8d7a4))
      (.leaf 0x1a55479d19d)) (.fork (.leaf 0x20332c6cab7) (.leaf 0x97da5f497ca5f0))) (.fork (.fork
      (.fork (.leaf 0x1bd3046c0c1) (.leaf 0x10984254f733a04c7827588e0))
      (.leaf 0x95a254094624f08c3)) (.fork (.leaf 0x28a737bcdc9) (.leaf 0xdf92f78b9d272c8c9))))
      (.fork (.fork (.fork (.fork (.leaf 0x5155453) (.leaf 0x382ce003464ba62e74b3b2aa48b8))
      (.leaf 0x96f6455)) (.fork (.leaf 0x314cc35) (.leaf 0x2cdc42a90a04258e8137b0b1c27188d7)))
      (.fork (.fork (.leaf 0x9c74995) (.leaf 0x18f7)) (.fork (.leaf 0x4714ff9)
      (.leaf 0x6ed1a425e217745dc106c3c90f1a3c18f043c08d6c3560d51343cbad2b5c8bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35e4d77) (.leaf 0x75f5d6c)) (.leaf 0x5f4d7c1)) (.fork
      (.leaf 0x48fcbbd) (.leaf 0x972a5ac3c64ae0))) (.fork (.fork (.fork (.leaf 0x464c921)
      (.leaf 0x17a540ecc022e9ca2b)) (.leaf 0x4ea93a04e5938c3ffcbc6)) (.fork (.leaf 0x64b4f55)
      (.leaf 0x108240a0e8035b8d623560c343018c002fd8be92e8ca4928d4a2b230c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x25ec97aa5e8979a5e4) (.leaf 0xddb28d08b9)) (.leaf 0xae16a1d)) (.fork
      (.leaf 0x59dce0f) (.leaf 0x3d80ddb275c98e262c8e0))) (.fork (.fork (.leaf 0x11af2aa4a57)
      (.leaf 0x485120e3fd0e913a30bad)) (.fork (.leaf 0x705d03b)
      (.leaf 0x118040fd02f40750113a28e812ef0a7629c0a3124dc8e7235c8b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c7cb1b) (.leaf 0x25248c2)) (.leaf 0x1d77541d47b)) (.fork
      (.leaf 0xd592fc4ba3) (.leaf 0x1a9a64c8b29))) (.fork (.fork (.fork (.leaf 0xb3f274c8bf)
      (.leaf 0xe8130c89d626d88d6)) (.leaf 0x9cea5d291aa30237ac9b2)) (.fork (.leaf 0x4674e91)
      (.leaf 0x42310823ffcc5030e4bc72eb4a31)))) (.fork (.fork (.fork (.fork (.leaf 0x69b5a6b)
      (.leaf 0x165d404cffd3fd0eaf3464bdb2f38bbc274c8b9)) (.leaf 0x97965db)) (.fork
      (.leaf 0xedd35e4d15) (.leaf 0x28ac9d1672e3c98f223a04df4376c9d7))) (.fork (.fork
      (.leaf 0x2f9ca31) (.leaf 0x1241)) (.fork (.leaf 0x59dd017) (.leaf 0x134441e5001))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x4004ffd) (.leaf 0xb3decee)) (.leaf 0x2b756ff5be9))
      (.fork (.leaf 0x2fdcbed) (.leaf 0x2b784250e09376cb3a2c849d7))) (.fork (.fork
      (.leaf 0x638c91d) (.leaf 0xf6637f8b2e2718159)) (.fork (.leaf 0x25f73ddcf19)
      (.leaf 0x10783c88c402ba8ad52924a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x26c07d)
      (.leaf 0x3bf0ee13b78e812cecac42920a2b23848b9)) (.leaf 0x57e14904ca11c0362094f)) (.fork
      (.leaf 0x1d793804d75) (.leaf 0xe87383ce0c37e0d192b84ad72924a3b28ac8bf))) (.fork (.fork
      (.leaf 0x5dc4acd) (.leaf 0x11f647d11f2)) (.fork (.leaf 0xa29d097) (.leaf 0x108f2baca48))))))

/-- A part of `db6_5`. -/
def db6_5_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27589d427489d0) (.leaf 0x102124548e0))
      (.leaf 0x5995393)) (.fork (.leaf 0x25e52cbcae1) (.leaf 0x166a540939a48c89bf))) (.fork (.fork
      (.fork (.leaf 0x25ef0584109) (.leaf 0x10973dd0f723a04e0d)) (.leaf 0x3140c4630f0c322e8c8c2))
      (.fork (.leaf 0x2cd937c4de3) (.leaf 0xd1f2e748e1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e25787) (.leaf 0x3ddcf693bece012cc49d7)) (.leaf 0x2b959226455)) (.fork
      (.leaf 0x97c4c47) (.leaf 0x10b63a1cd0f31c8c5e30e4c342e70b3e2cf0b3a2c80a3423708b8))) (.fork
      (.fork (.leaf 0x2a23272c999) (.leaf 0x2731)) (.fork (.leaf 0x146540bd009)
      (.leaf 0x3a1cd1f30d4ba72e8cae0293ca2b24c8914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3aacea9) (.leaf 0x3544d182e70914)) (.leaf 0x63fd8eb)) (.fork (.leaf 0x161130d4bdf)
      (.leaf 0x247c91c9079))) (.fork (.fork (.fork (.leaf 0x53ec9bd)
      (.leaf 0x1d6c599d5fa57e15e65780e01)) (.leaf 0xa8aaa20a85aa0c4274c66)) (.fork
      (.leaf 0x21a73d7cefb) (.leaf 0x3c84f03343c8dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae56b91) (.leaf 0xe0227548d6230c8b8)) (.leaf 0xb3c6cdd)) (.fork (.leaf 0x692cd5f)
      (.leaf
      (words [0x722cf0b3a2cc88dd, 0x8e8137b0c7d31e0c, 0x250f6a3d80f5c3d5, 0x4adda8b242d90b24,
      0x2b8])))) (.fork (.fork (.leaf 0x518ca6b) (.leaf 0x108c4220e872bb0ae8293ca31)) (.fork
      (.leaf 0x246142c5075) (.leaf 0x8149eca)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30e0c3630d0c32) (.leaf 0x10173aace80)) (.leaf 0x2741597d62d)) (.fork
      (.leaf 0x4054bdd) (.leaf 0x63e98dc355c91e))) (.fork (.fork (.fork (.leaf 0x244c8d7)
      (.leaf 0xd7835d8d74)) (.leaf 0x245e915244a9100f11)) (.fork (.leaf 0x538cea3)
      (.leaf 0x108f3a1cd1f28d4a31230c8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x814e051)
      (.leaf 0x1014383cd192e74b1e29249b423848b8)) (.leaf 0x9d3e739)) (.fork (.leaf 0x46fcd87)
      (.leaf
      (words [0xdb3148ade275c98e, 0xf563c9cf223c58d, 0x20907541b8f733d8, 0x28c223008bd90964,
      0x5d497265b596b632, 0x2b84adea71c975a])))) (.fork (.fork (.leaf 0x3bf4ac7) (.leaf
      (words [0x562950a4927489b8, 0x8b9c2cfcb1d2960a, 0xfd0f603a30d0e2f3, 0x857f95e04e70ffe3,
      0x59d965]))) (.fork (.leaf 0x686d02f) (.leaf 0x10002f00bbc2eb4ba228c48c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x118846191844609180) (.leaf 0xf5c3a04dec2e98b3b2c68a4926e48b8))
      (.leaf 0x9d1e30f)) (.fork (.leaf 0x1a8931e4bf7) (.leaf 0xe09376cc67275c9b4))) (.fork (.fork
      (.leaf 0x1ee92744945) (.leaf 0xab3)) (.fork (.leaf 0xaddcf57)
      (.leaf 0xd6e347cd0f301cba62e74a4928ac914)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16290444099) (.leaf 0x2a2942590933a04c7831689d6)) (.leaf 0x469119a46411863a38a55))
      (.fork (.leaf 0x9234e0d) (.leaf 0xe86376cdcf263c8c9))) (.fork (.fork (.leaf 0x694cad9)
      (.leaf 0x63818de63718da)) (.fork (.leaf 0x4ccd1c7) (.leaf 0xbbd2964a2a))))))

/-- A part of `db6_5`. -/
def db6_5_87 : Bank ℕ :=
  .fork db6_5_85 db6_5_86

/-- A part of `db6_5`. -/
def db6_5_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x263c98d) (.leaf 0x190331ecbef))
      (.leaf 0x490d225)) (.fork (.leaf 0x23192cc4acd) (.leaf 0x15b84600917))) (.fork (.fork (.fork
      (.leaf 0x217b049c0e9) (.leaf 0xe81383cb3b)) (.leaf 0x18ce63118ba62c0bf1)) (.fork
      (.leaf 0x2a1d3804dcd) (.leaf 0x3a04d192e98a3528a88e123088bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57455cf) (.leaf 0x3800d192cec8b8)) (.leaf 0x28a991b6449)) (.fork
      (.leaf 0x245731bcc3d) (.leaf 0xb3e2ce8a4f28d08b8))) (.fork (.fork (.leaf 0x28b7271c98b)
      (.leaf 0x25a9)) (.fork (.leaf 0x12f940a5001) (.leaf
      (words [0x3528ac8e123248bf, 0xbba2e70ae1293ca, 0xa2ce8730d4bf92f6, 0xf3c84eaf3a84e973,
      0x108b41d502])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37e8df837d8df4)
      (.leaf 0xf543834b9d28d09ca)) (.leaf 0x6f158ed)) (.fork (.leaf 0x524cbd3)
      (.leaf 0x54494f44024bd0))) (.fork (.fork (.fork (.leaf 0x4cd495f) (.leaf 0x28a88c2))
      (.leaf 0x86e21ae869219a)) (.fork (.leaf 0x6fe4f59)
      (.leaf 0x3a00d59347cc5330e4c062fe8bf62e98ba32924a3528ac8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa2e68b7) (.leaf 0x3828e0227488d6230c8b8)) (.leaf 0xa8bea1b)) (.fork
      (.leaf 0x18bd35f4d55) (.leaf 0x275a9d5a7448c5a30c41b4f5f371cd1f31488e6))) (.fork (.fork
      (.leaf 0x29cca5f) (.leaf 0x42a4e873824ddb31c09d7)) (.fork (.leaf 0x22e5427506b)
      (.leaf 0x51cd2f140f90123fd0e86293c8e1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f24bc5) (.leaf 0xb3e2ce8a4828d08b8)) (.leaf 0x18dd58455cb)) (.fork
      (.leaf 0xe992f24bad) (.leaf 0x1b9e6e00c05))) (.fork (.fork (.fork (.leaf 0x27448c3)
      (.leaf 0xd73)) (.leaf 0xde23760dce3710d0f)) (.fork (.leaf 0x133b3c0ce95)
      (.leaf 0x35bcd1f2e8c932)))) (.fork (.fork (.fork (.fork (.leaf 0x6f8dbdf)
      (.leaf 0xde33708d18292498a23808c2)) (.leaf 0x28c59d7e717)) (.fork (.leaf 0x10293564d1f)
      (.leaf 0x274a9d227273c88e0a376caec2b609d7))) (.fork (.fork (.leaf 0xd952b14a3b)
      (.leaf 0x1ee1)) (.fork (.leaf 0x5f05021) (.leaf 0x3a1cd1f311cba7293ca2b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x41bd06d)
      (.leaf 0x4e30f743dccf563830e083800dee37a8d0f2c94a4828d49d423848b8)) (.leaf 0x91d630d)) (.fork
      (.leaf 0x64acbed) (.leaf 0x28c59c525b1923232438249d4))) (.fork (.fork (.leaf 0x6f14937)
      (.leaf 0x12f7)) (.fork (.leaf 0x275f3ddcf23) (.leaf 0x18e558855ce4204f193c34c49)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1389050c087) (.leaf 0xc7831b8c643168a2a))
      (.leaf 0x59c15084e8123838009c7)) (.fork (.leaf 0x8bdcde1) (.leaf 0x3c9ce873148aea))) (.fork
      (.fork (.leaf 0x638cad7) (.leaf 0x53e14f653d14f2)) (.fork (.leaf 0xade50ab)
      (.leaf 0x24848b8))))))

/-- A part of `db6_5`. -/
def db6_5_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa3) (.leaf 0x26648d6))
      (.leaf 0x27514e75359)) (.fork (.leaf 0xa8acb3b) (.leaf 0x1b805d20aa7))) (.fork (.fork (.fork
      (.leaf 0x58c145) (.leaf 0x3dccf563a049d627548d6)) (.leaf 0x18f663b18e26360d59)) (.fork
      (.leaf 0x100b3a8ce87) (.leaf 0x3c20f023a84e873454bad29a48dc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6415903) (.leaf 0x37b4b9d23848c2)) (.leaf 0x28af976e5ab)) (.fork (.leaf 0xa2fcc5d)
      (.leaf 0x9c9908e423108a3c98f243c80dcc3190c56))) (.fork (.fork (.leaf 0x2ce927049af)
      (.leaf 0x25d1)) (.fork (.leaf 0x15cb409d017) (.leaf 0xe87347cd0e30d4ba723748b8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3c98f243c88f20)
      (.leaf 0x10783c68f103c18b9c2ba8ae828d08c3)) (.leaf 0x692da49)) (.fork (.leaf 0x177530e4be9)
      (.leaf 0x4090d542fb091c))) (.fork (.fork (.leaf 0x59fc9d5) (.leaf 0xff83a40bc0296007b))
      (.fork (.leaf 0x23233dccf05)
      (.leaf 0x6f198fe5e3908f35b4d623540d1f3144c393000bf62f88ba32924a3528ac8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2fcc0af) (.leaf 0x422103b4094d573460d0e2f94ba62b30a3528a899824a48e0))
      (.leaf 0x3ab8ea43a68e9034508dd)) (.fork (.leaf 0x6f0cd6f)
      (.leaf 0x1093382cddb3478c7b2ce88b8))) (.fork (.fork (.leaf 0x575ca73) (.leaf 0xd583558d54))
      (.fork (.leaf 0x2719426508b) (.leaf 0xf5537c4d0e)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31f8c7c31e8c78) (.leaf 0x1eca274c951)) (.leaf 0x698578f)) (.fork
      (.leaf 0x118d2fb4bbb) (.leaf 0x25e491f0e03))) (.fork (.fork (.fork (.leaf 0x101b244c8e1)
      (.leaf 0xae42a283dd8f7038389d6)) (.leaf 0xb3e2b90a8a28c03dccb38)) (.fork (.leaf 0x5d24edd)
      (.leaf 0x42090293a00d583540c5330f4c042f94bac2e8ca4928d4a2b24508bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x911e443) (.leaf 0x371c98a)) (.leaf 0xae468bf)) (.fork (.leaf 0x5164d51)
      (.leaf 0xa2fa7153d7cf583c9ce803788ddb275c8e0))) (.fork (.fork (.leaf 0x2a8ca49) (.leaf
      (words [0x4e28c48d7230c8bf, 0x8bce2f1cb9c29dca, 0xba0ede3a78e87343, 0x23ff8ff43bf0ef23,
      0x15fe578131]))) (.fork (.leaf 0x1ba941ad03b) (.leaf 0x5d797544068be6))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12f04bb92ec4ba92e8)
      (.leaf 0x1d6d3d9cf5f3d54ef23628d0f2cec9c9256093a23588b8)) (.leaf 0x2b798c062ef)) (.fork
      (.leaf 0x1bcf314cc07) (.leaf 0x10a73dcce8737f8ddb370cd1831949d726288dc))) (.fork (.fork
      (.leaf 0x911498d) (.leaf 0x18c9)) (.fork (.leaf 0x3d9cf5d) (.leaf
      (words [0xd524c8930239c8bf, 0x8d1f3008ba62b84a, 0x60108a3a1cd58353, 0x25e397885df95b84,
      0x1bae698179]))))) (.fork (.fork (.fork (.fork (.leaf 0x18e703fc0af)
      (.leaf 0xf723dacf603d58e8137b8b3a2c849d6)) (.leaf 0x1bb269298e25de8ad9)) (.fork
      (.leaf 0x9c8cdd1) (.leaf 0xf543834b9d28ec9ca))) (.fork (.fork (.leaf 0x6f34aef)
      (.leaf 0x7079c1c7069c16)) (.fork (.leaf 0x5705189) (.leaf 0x1d6d2cc4aa5))))))

/-- A part of `db6_5`. -/
def db6_5_90 : Bank ℕ :=
  .fork db6_5_88 db6_5_89

/-- A part of `db6_5`. -/
def db6_5_91 : Bank ℕ :=
  .fork db6_5_87 db6_5_90

/-- A part of `db6_5`. -/
def db6_5_92 : Bank ℕ :=
  .fork db6_5_84 db6_5_91

/-- A part of `db6_5`. -/
def db6_5_93 : Bank ℕ :=
  .fork db6_5_77 db6_5_92

/-- A part of `db6_5`. -/
def db6_5_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x1d6d541d499))
      (.leaf 0x468d185)) (.fork (.leaf 0x1d692c84aa5) (.leaf 0x8bd22f28bc22ee))) (.fork (.fork
      (.fork (.leaf 0x1a3103840b9) (.leaf 0xade90943dccf613824dda3170b3826f49a2))
      (.leaf 0x6f61a7064217a0)) (.fork (.leaf 0x9d24df9) (.leaf 0xe0d3454b9d28ec9ca)))) (.fork
      (.fork (.fork (.fork (.leaf 0x13224c8131e4c7131a) (.leaf 0x37d49d427288e1))
      (.leaf 0x2cf78c962fb)) (.fork (.leaf 0x705cc03) (.leaf 0x10a741fcddb31bcc46))) (.fork (.fork
      (.leaf 0x91f49cb) (.leaf 0x1fe1)) (.fork (.leaf 0x11894074ff9)
      (.leaf 0xf053a1cd1f2eb4b9d2ba88c8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3534d4b)
      (.leaf 0x1eca3dc4ee5)) (.leaf 0x6f3d797)) (.fork (.leaf 0x471cbbd) (.leaf 0x13744da8e99)))
      (.fork (.fork (.fork (.leaf 0x1093262c8e1) (.leaf 0xde23438ba72e70a3423808c2))
      (.leaf 0xb3c2cc8b282c78a49)) (.fork (.leaf 0x5e3cf25) (.leaf
      (words [0xe82b78a3524648bf, 0x8d503538d4a347cb, 0x7901c35b8d6c35a, 0x45e395d646790294,
      0x6ee9bb0695179]))))) (.fork (.fork (.fork (.fork (.leaf 0x9216483)
      (.leaf 0x2b7a42a4f743d58e813740dc3343cc7026fc9ae265498c235c8b8)) (.leaf 0xb39e8af)) (.fork
      (.leaf 0x5414e03) (.leaf 0x272396f50aa42810963c9cddb275c9b526b09aa26408c3))) (.fork (.fork
      (.leaf 0x42c4a49) (.leaf 0x15fe4cc095d)) (.fork (.leaf 0x1bc7423d03b)
      (.leaf 0x2ab4a2b25188b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b1cac5)
      (.leaf 0x2b84ade90b73dd0f563a04d0f31a08e0)) (.leaf 0x573d467)) (.fork (.leaf 0xb394b25)
      (.leaf 0x6ed977e3c38ad7))) (.fork (.fork (.fork (.leaf 0x24d48bf)
      (.leaf 0x3dccf563a04dc427588d6)) (.leaf 0x1bc66ef1bb26ea0d6d)) (.fork (.leaf 0x107f3c5ce81)
      (.leaf 0xe872924a2a23088b8)))) (.fork (.fork (.fork (.fork (.leaf 0x6515943)
      (.leaf 0xe812920a3528a88b9)) (.leaf 0x97365bd)) (.fork (.leaf 0xadccc6f)
      (.leaf 0xa85272642a90963c98f233c10e8637dcdf4376cb2426e08dc))) (.fork (.fork
      (.leaf 0x2cfd27549af) (.leaf 0x122b)) (.fork (.leaf 0x57bd013)
      (.leaf 0x6f09bc06971a5a420503c40e902f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d7cf5d) (.leaf 0x75b0b1c2c68ac72aecaa52920a2b)) (.leaf 0x6985a57)) (.fork
      (.leaf 0x1797315cbe5) (.leaf 0x41f8f163118ade))) (.fork (.fork (.leaf 0x5e3c915)
      (.leaf 0xee035e0aa825000cb)) (.fork (.leaf 0x24713d64f0f)
      (.leaf 0x1a48691107140c102e3578bf6)))) (.fork (.fork (.fork (.fork (.leaf 0x37ec14f)
      (.leaf 0x25cc9729a5c6969a48691990342dcdc63578d182fd8ba628d4a2a2628929))
      (.leaf 0x57214604be1190356091d)) (.fork (.leaf 0x1bf7379cd6b)
      (.leaf 0x9d5a7108b610b73788ddb3464c7a2e8ca3526288b9))) (.fork (.fork (.leaf 0x16212b84a73)
      (.leaf 0xf103c38f0c)) (.fork (.leaf 0x273342dd08f) (.leaf 0x109926348e0))))))

/-- A part of `db6_5`. -/
def db6_5_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26ac9a9) (.leaf 0x2b935f8d7a5))
      (.leaf 0x53ed39b)) (.fork (.leaf 0x246d2c74ad7) (.leaf 0x57b91b635f8945))) (.fork (.fork
      (.fork (.leaf 0x230b053c0f3) (.leaf 0x10973d70e813838e0c3808c7c31e0b9d272c9bf26f08e1))
      (.leaf 0x217a8049eaa7508c69)) (.fork (.leaf 0x2b7737bcddb) (.leaf
      (words [0x4928c493324a48c9, 0x4bda2f60bba2eb4a, 0xa00d683580c012fe, 0xc40e902e40710003,
      0x56f95b84bb92e]))))) (.fork (.fork (.fork (.fork (.leaf 0x589561f)
      (.leaf 0x35d0d192e70b3b2b108b8)) (.leaf 0x2a1191b6453)) (.fork (.leaf 0x3144c47)
      (.leaf 0x273c8c00dec37a8c562e98ba328a89b8))) (.fork (.fork (.leaf 0x28c52754991)
      (.leaf 0x1a77)) (.fork (.leaf 0x133d41b4fff)
      (.leaf 0xeaf3a2ce87347cd0e2b54a4f28ac93224508e123748bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3834e0b) (.leaf 0x40e8d6a3010c0230008c2)) (.leaf 0x706d94b)) (.fork
      (.leaf 0x5414bcf) (.leaf 0x652992c409cbee))) (.fork (.fork (.fork (.leaf 0x4e749c9)
      (.leaf 0xff6343cbd82ee8a48)) (.leaf 0x97ca5e8977a5d441fcc48)) (.fork (.leaf 0x1d693d54ee1)
      (.leaf 0x1bae69198de5dd906c3c10c34)))) (.fork (.fork (.fork (.fork (.leaf 0xa86ea19)
      (.leaf 0x3744d592660915)) (.leaf 0xb3deb93)) (.fork (.leaf 0x63ccd59)
      (.leaf 0x10b63798ddb347c9d726388e7))) (.fork (.fork (.leaf 0x133b2b2ca5d)
      (.leaf 0x2b90ae12b75429cf7337f8ddb31e09d7)) (.fork (.leaf 0x8c0506d)
      (.leaf 0x571918e3558920)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f9cbe3)
      (.leaf 0x3c1cd0e)) (.leaf 0x1aa559c55cf)) (.fork (.leaf 0xf0530e4bad) (.leaf 0x86c1d78)))
      (.fork (.fork (.fork (.leaf 0x371c991) (.leaf 0x10984251092)) (.leaf 0x164e591163a58c0ead))
      (.fork (.leaf 0x139d3d9ce97) (.leaf 0x108241dd00a3fd4c5430d8bbe2e748c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x75bdd6d) (.leaf 0x37e4b9d2924a2a)) (.leaf 0x2a0d9d06723)) (.fork
      (.leaf 0x10953724d1f) (.leaf 0x274a9d20df4376c9d7))) (.fork (.fork (.leaf 0xdf52c94a35)
      (.leaf 0x24728c38df9)) (.fork (.leaf 0x62ed025) (.leaf 0xe87347ca4f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x423d08b) (.leaf 0x3d60e803464d0e29209d623588b8)) (.leaf 0x973e2f7))
      (.fork (.leaf 0x1a4b30fcbfb) (.leaf 0x2a2b8c7a2e4427d08c3dcce873464d0f3148aea23848dc)))
      (.fork (.fork (.leaf 0x1c152724937) (.leaf 0xbfd)) (.fork (.leaf 0xa2ccf61)
      (.leaf 0x1a4a423cf243c80f1a3c18f023a1cd6b3584c412fd8aea24c0928)))) (.fork (.fork (.fork
      (.fork (.leaf 0x149703a4091) (.leaf 0x2b90a8a0e0d2ce89d6)) (.leaf 0x24d892c248891823708bf))
      (.fork (.leaf 0x8c74e03) (.leaf 0xa2da8a6a28246d42990964248ddb30f498f))) (.fork (.fork
      (.leaf 0x64bcb21) (.leaf 0x162e58b162a)) (.fork (.leaf 0xb37d0b5) (.leaf 0xf763d60ba7))))))

/-- A part of `db6_5`. -/
def db6_5_96 : Bank ℕ :=
  .fork db6_5_94 db6_5_95

/-- A part of `db6_5`. -/
def db6_5_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d) (.leaf 0x190231ecbf9))
      (.leaf 0x203548951c1)) (.fork (.leaf 0x21b12cc4ac3) (.leaf 0xa31a8c4a30a8be))) (.fork (.fork
      (.fork (.leaf 0x1d43049c0cb) (.leaf 0x42c8de226bc8c2)) (.leaf 0xefc3bc8ee83b78ba7)) (.fork
      (.leaf 0x28bf383cdc5) (.leaf 0x460103a4074ff93a88bd22e9ca4f28d4a3124c88bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14b252c14ae52b14aa) (.leaf 0x21a16a59a9468ecdeb364cd62))
      (.leaf 0x9c9e455)) (.fork (.leaf 0x22fb31ecc35)
      (.leaf 0xa8aa5bd91ca31e8b610a73a1cdf6376cdcf3148ba72cf8b3a2ba8acc28d08dc))) (.fork (.fork
      (.leaf 0x9d5c9d7) (.leaf 0x14b9)) (.fork (.leaf 0x11f7422cff9)
      (.leaf 0x47a508b42050753aa4e973a30c5030d4bd82f48bc82b84a4f28d4a2b23848bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3724dc5) (.leaf 0x9c98ddb23588b9)) (.leaf 0x68b58c5)) (.fork
      (.leaf 0x4c94bc7) (.leaf 0xb39a8ae3d74b26))) (.fork (.fork (.fork (.leaf 0x48849b5)
      (.leaf 0xba728a88e1)) (.leaf 0x59e166e599165a405cbd8)) (.fork (.leaf 0x698cf23)
      (.leaf 0x3a1cd1f2e9cba32924a35230c8b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x272c9caa7289c9a724) (.leaf 0x3828b3a27509d227408d6)) (.leaf 0xb3cea1d)) (.fork
      (.leaf 0x5e2cd51) (.leaf 0x428108a422106a3dc8f6a37c0ddb3148c34275c98b23988c2))) (.fork (.fork
      (.leaf 0x47e4a55) (.leaf 0xb3d2ce6a2e0f693d98dfe31ec9d426d89ae26b48e1)) (.fork
      (.leaf 0x7aad09d) (.leaf 0x40bd0173fd8ea23a60a56293ca3528c48b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cccb31) (.leaf 0x2aeca2a)) (.leaf 0x53a54d3)) (.fork
      (.leaf 0x3104ba3) (.leaf 0x3658d783478ba3))) (.fork (.fork (.fork (.leaf 0xc0324dc8c9)
      (.leaf 0x3a04c3630c8ba62b38aca)) (.leaf 0x9d4a5ea920a31a38049ca)) (.fork (.leaf 0x47e4e91)
      (.leaf 0x10813fd4c472f00bbc)))) (.fork (.fork (.fork (.fork (.leaf 0x6ab5aab)
      (.leaf 0xf6137dcde33740dc626f48d7)) (.leaf 0x9cbe711)) (.fork (.leaf 0x376cd15)
      (.leaf 0xa2b27489c98f733c8cdf4376c9d7))) (.fork (.fork (.leaf 0xc472b7ca2b) (.leaf 0x25ef))
      (.fork (.leaf 0x177941b5021) (.leaf 0x423cf0f3a1cd1e3124bda2f60b9c293ca2b23848bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x408501b) (.leaf 0x1eef)) (.leaf 0x28af75bdd3d)) (.fork
      (.leaf 0x18eb3104bf1) (.leaf 0xa8a90943824ddb275c9ac))) (.fork (.fork (.leaf 0x692c927)
      (.leaf 0x98)) (.fork (.leaf 0x9cbcf27) (.leaf 0x3a1cd1f2e8ca4923588b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1203049c07b) (.leaf 0xf6b27209c6)) (.leaf 0x58814b84d411e8)) (.fork
      (.leaf 0x204b380cd8b) (.leaf 0x3d70e0e3830e0a3808d19343cae12b5ca4928ec8dc))) (.fork (.fork
      (.leaf 0x5e54aed) (.leaf 0x4c613164c51312)) (.fork (.leaf 0xa315097) (.leaf 0x2b64a34))))))

/-- A part of `db6_5`. -/
def db6_5_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2960a562950a52) (.leaf 0x26dc8e0))
      (.leaf 0x18f34d552f9)) (.fork (.leaf 0x273d2c74aeb) (.leaf 0x3018be82eb0a31))) (.fork (.fork
      (.fork (.leaf 0x28a3050c11b) (.leaf 0x3a04e0d2e988e0)) (.leaf 0x423908441e9070347c8e6))
      (.fork (.leaf 0x2cfb382cde3) (.leaf 0x3a1ca4928a891423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ed57b1) (.leaf 0x3ba0b392a94a4928d0a2a26d4948235c8b8)) (.leaf 0x9216473)) (.fork
      (.leaf 0x272f31fcc53) (.leaf 0x2b82a3110993da8e8737b4ddb370cc342e709d7))) (.fork (.fork
      (.leaf 0x2b7b26f49a1) (.leaf 0x1d4d)) (.fork (.leaf 0x14c5423d00b) (.leaf
      (words [0x692974a4f28d4926, 0xade2b58ace2b30a, 0x578c352e9cb1a2b8, 0xc63818da42050273,
      0x18e])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bd0ef23bc0eee)
      (.leaf 0x3fe4e8c2ef0a48)) (.leaf 0x6ea5a49)) (.fork (.leaf 0x599cbdb)
      (.leaf 0xa2da8ac4264c5a))) (.fork (.fork (.fork (.leaf 0x572c921) (.leaf 0x8b9))
      (.leaf 0x2b8eae12b7aadc10ab)) (.fork (.leaf 0x8ba4f07)
      (.leaf 0x1bc05e20ea83a28e873450bad2b848dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2cfeb3f2cfab3e2cf6) (.leaf 0x3460d0e2e9ca4828d48b8)) (.leaf 0xb3deceb)) (.fork
      (.leaf 0x1a85376cd63) (.leaf 0x9a8267899426288b8))) (.fork (.fork (.leaf 0x14ad2b54a67)
      (.leaf 0x9982658994)) (.fork (.leaf 0x25b14265081) (.leaf 0x3bf4ba6)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50) (.leaf 0xff53a44e80)) (.leaf 0x59fd66b))
      (.fork (.leaf 0x41bcc39) (.leaf 0x96aa442371c98a))) (.fork (.fork (.fork (.leaf 0x263c8dd)
      (.leaf 0x6f617a0)) (.leaf 0xb36ab72a82a8a23d4cb1a)) (.fork (.leaf 0x5754eaf)
      (.leaf 0x423cf083a1cc5230e0ba62bb0ade28d48b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x21be86f21ba86e21b6) (.leaf 0xd192e74a49)) (.leaf 0xa8568ad)) (.fork
      (.leaf 0x48fce0d) (.leaf 0x2cd937b09b4))) (.fork (.fork (.leaf 0x3d64b1f) (.leaf
      (words [0x2b274895c24f08bf, 0x8ac72aa0a5f2924a, 0x454bc72cf0b3a2c7, 0x73650d8a3600d763,
      0xffe3ba0ede3a64e8, 0x21ba4c48]))) (.fork (.leaf 0x1a5741fd02f) (.leaf 0x107541c0d1f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x47151bf) (.leaf 0x3838df037b8dec34649d3))
      (.leaf 0x8bee2dd)) (.fork (.leaf 0x1bb130e4c03) (.leaf 0x3d54e09376c9d7))) (.fork (.fork
      (.leaf 0x21af271c959) (.leaf 0xe8)) (.fork (.leaf 0xae54f77) (.leaf 0x3550bee2fb091c))))
      (.fork (.fork (.fork (.fork (.leaf 0x174b032c0a3) (.leaf 0x1094424ce8131e0c643178c5c275c9b5))
      (.leaf 0x57695d057195bc3aa8a73)) (.fork (.leaf 0x975cdef)
      (.leaf 0xd6c35a0d4e3528d1f2f88bac2e8ca3123248bf))) (.fork (.fork (.leaf 0x6a8cb29)
      (.leaf 0x68f9a3c68e9a38)) (.fork (.leaf 0x4e7d237) (.leaf 0xd752aa4a34))))))

/-- A part of `db6_5`. -/
def db6_5_99 : Bank ℕ :=
  .fork db6_5_97 db6_5_98

/-- A part of `db6_5`. -/
def db6_5_100 : Bank ℕ :=
  .fork db6_5_96 db6_5_99

/-- A part of `db6_5`. -/
def db6_5_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x560156) (.leaf 0x17a43764d6b))
      (.leaf 0x1a494765199)) (.fork (.leaf 0x1ee92ce4aad) (.leaf 0x973a5cc972a5c8))) (.fork (.fork
      (.fork (.leaf 0x1bab03cc0c1) (.leaf 0x3dccf563a04ded27589d4))
      (.leaf 0x7061ab065217e03dc0b3b)) (.fork (.leaf 0x28a137c4dc7) (.leaf 0x167734789b7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4ead3a9) (.leaf 0x3800d192ceca4928ac8b8)) (.leaf 0x8c8e30f))
      (.fork (.leaf 0x21ad) (.leaf 0x106d2b30a4f28d0a2a))) (.fork (.fork (.leaf 0x97dc9d7)
      (.leaf 0x110)) (.fork (.leaf 0x46a4ff5)
      (.leaf 0x6f01bac6ea1a4c5df0f0c3aa0e8a35bcd623538d4a2b5c8bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35bcd6b) (.leaf 0x75cdd6c)) (.leaf 0x2a2b5f8d7a7)) (.fork (.leaf 0x4884bbd)
      (.leaf 0x918a4443c3cad6))) (.fork (.fork (.fork (.leaf 0x4604913)
      (.leaf 0x5e910a92e9cb9c28ac8c2)) (.leaf 0x123e48d122a4880ff7)) (.fork (.leaf 0x63b4f17)
      (.leaf
      (words [0xe62924a3528ac8bf, 0xc063010c002fd8b, 0x560c4930f4c3930d, 0xe42090284078d623,
      0x6f1978]))))) (.fork (.fork (.fork (.fork (.leaf 0x25d8975a5d4974a5d0)
      (.leaf 0x4280e813718d0f26f08d7)) (.leaf 0xa31e8b3)) (.fork (.leaf 0x5994df5)
      (.leaf 0x42310823148c5030e4c342eb4a31))) (.fork (.fork (.leaf 0x469ca57)
      (.leaf 0x4daca7228d48bf)) (.fork (.leaf 0x704d03d) (.leaf 0x119f2958a52)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2bbcaeb) (.leaf 0x2f248c2)) (.leaf 0x18f9530545d))
      (.fork (.leaf 0xd4d2fa4ba3) (.leaf 0x1bf85f00b1f))) (.fork (.fork (.fork (.leaf 0xb2f271c8b9)
      (.leaf 0x4234c50)) (.leaf 0x272496f24548bb0ddb)) (.fork (.leaf 0x4604e8d)
      (.leaf 0x3ab0ea83a1cbdf2eb4a31)))) (.fork (.fork (.fork (.fork (.leaf 0x6975a57)
      (.leaf 0x167a59d966654192364028ff83fd8dfe34649c9257093e)) (.leaf 0x2cf797ce5c9)) (.fork
      (.leaf 0x3a2cd0f) (.leaf 0x274a9d227293c9cf223a1cdf4376c9d7))) (.fork (.fork
      (.leaf 0xbcf299ca2b) (.leaf 0x2b7f)) (.fork (.leaf 0x597d017)
      (.leaf 0x108b41e4f193a1cd1e30d4ba7293ca3528ac8e123748bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3fe4ff5) (.leaf 0xb3dea2a)) (.leaf 0x24676fddbb7)) (.fork (.leaf 0x5f64be5)
      (.leaf 0x2b7aade2b743dccf5637e4ddb))) (.fork (.fork (.leaf 0x249c91d)
      (.leaf 0x10b63798c7e26b8139)) (.fork (.leaf 0x25e53dacf17)
      (.leaf 0x1bc05e210823c58f0c3a1cd0f3128bad2bb8aec2b88a4928ac8dd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x428c127) (.leaf 0xe813460a34)) (.leaf 0x57b94864c791b635f8945)) (.fork
      (.leaf 0x1d6937c4d75) (.leaf 0x2b8537f89c6))) (.fork (.fork (.leaf 0x5d64ab1)
      (.leaf 0x46c11ae46b11a8)) (.fork (.leaf 0x42cd095) (.leaf 0x9a8265098c26288d6))))))

/-- A part of `db6_5`. -/
def db6_5_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27309ca27209c6) (.leaf 0x103f24cc8e0))
      (.leaf 0x580d333)) (.fork (.leaf 0x25d92c84ae1) (.leaf 0x53c938a37a89b5))) (.fork (.fork
      (.fork (.leaf 0x25c704e4109) (.leaf 0x10973a04e0c31e0ba627508e1))
      (.leaf 0x3140c4630f0c322e748c2)) (.fork (.leaf 0x2b913824dd7)
      (.leaf 0x409cd562fbcbde2f60bad2e88a3124748c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5dfd77d) (.leaf 0xe812e98a2b)) (.leaf 0x2b91922e455)) (.fork (.leaf 0x976cc47)
      (.leaf 0x23014298ddb30d89d7))) (.fork (.fork (.leaf 0x2a1d272c995) (.leaf 0x2027)) (.fork
      (.leaf 0x146140a500b)
      (.leaf 0x42310783fd0eaa3aa4e873830e023454c352e9cb9c293ca3528ac8e123748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a84e9f) (.leaf 0x3c9ce802e98aea)) (.leaf 0x63b58eb)) (.fork
      (.leaf 0x57ecbdf) (.leaf 0x8c5a30c41c4c32))) (.fork (.fork (.fork (.leaf 0x14b5)
      (.leaf 0xbdb2f60a48)) (.leaf 0xa3028b6a2b28a24254c5a)) (.fork (.leaf 0x20533dccef1)
      (.leaf 0x1bae5e1d7835df9039407901c3c10d6b347cd0f3118c342bb0ad724d0930)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2b8cae2ab88ae1ab84) (.leaf 0x3a04d182cf8a4828d493224a08b8))
      (.leaf 0xae56b85)) (.fork (.leaf 0x1a3b364cd61) (.leaf 0xde73788ddb347cc7f31bcba3))) (.fork
      (.fork (.leaf 0x29c4a67) (.leaf 0x10b63dcce09376c9d7)) (.fork (.leaf 0x2457429d075)
      (.leaf 0x7ba1eca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x301cc01)
      (.leaf 0xd632fecb9c)) (.leaf 0x58ad617)) (.fork (.leaf 0x3fdcbc1) (.leaf 0x178e5dc0d4f)))
      (.fork (.fork (.fork (.leaf 0x3a3c8dd) (.leaf 0x4058ff8)) (.leaf 0x8bfa2f48baa2e03c24ad0))
      (.fork (.leaf 0x14c33c8cea1) (.leaf 0xe87347ca5928d4a31230c8bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x80e6033) (.leaf 0x42d10b04264d0f3178c5a28d08e023088b9))
      (.leaf 0x2cfb9d6e733)) (.fork (.leaf 0x465cd5f) (.leaf 0x96ae4728c9908e4230e0a376c9d7)))
      (.fork (.fork (.leaf 0x3b84aa7) (.leaf 0x3abce872f68a72)) (.fork (.leaf 0x64e5029)
      (.leaf 0x3a1cdc2347cba3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x42d50b1)
      (.leaf 0x3b80e812e98a2b)) (.leaf 0x9ce6301)) (.fork (.leaf 0x1a7931a4bfb)
      (.leaf 0x2a2aa830c66))) (.fork (.fork (.leaf 0x256c947) (.leaf 0x1b83)) (.fork
      (.leaf 0xa874f69) (.leaf 0x178956f95b84bb92ec406d0003c5cea92fa4ae1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15eb035c099) (.leaf 0x2b90a8a10933a04c7831689d6))
      (.leaf 0x40f903440a90203a18a4f)) (.fork (.leaf 0x91ccdf7) (.leaf 0x3a18ddb373cc7e315898f)))
      (.fork (.fork (.leaf 0x6924acf) (.leaf 0x62e18b662d18b2)) (.fork (.leaf 0x4bf519d)
      (.leaf 0x3ab8e90343c8d6))))))

/-- A part of `db6_5`. -/
def db6_5_103 : Bank ℕ :=
  .fork db6_5_101 db6_5_102

/-- A part of `db6_5`. -/
def db6_5_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264098e263098a) (.leaf 0x1d6d64fd8d1))
      (.leaf 0x2ce748b5217)) (.fork (.leaf 0x23052c84ad1) (.leaf 0x3ab8e9034508d7))) (.fork (.fork
      (.fork (.leaf 0x203f053c0e1) (.leaf 0x10984258e813838c78)) (.leaf 0x5da175e5d5174a4068be5))
      (.fork (.leaf 0x2a1337d4dcf) (.leaf 0x3a18d192eb4b9d2938a3124dc91f24548c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x571d5c5) (.leaf 0x5d9d0282e9cb9c28ac8c2)) (.leaf 0x9156443)) (.fork
      (.leaf 0x24493184c3f) (.leaf 0x2455429ce87376cdc33150c352eb49d7))) (.fork (.fork
      (.leaf 0x28ad26f498b) (.leaf 0x1ea1)) (.fork (.leaf 0x12ed4074fff)
      (.leaf 0x1a4b5e0978041dd02830f4bac2e8ca2b24c8914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c4deb) (.leaf 0x3dd0f6a3d7ce813834a48)) (.leaf 0x6ee58e3)) (.fork
      (.leaf 0x1477301cbd1) (.leaf 0x4ea938c3ffcbc6))) (.fork (.fork (.fork (.leaf 0x4c5c941)
      (.leaf 0xef3)) (.leaf 0x7601d7675b1d62)) (.fork (.leaf 0x6f1cf23)
      (.leaf 0xf083c10e803454ba6)))) (.fork (.fork (.fork (.fork (.leaf 0xa2be8ad)
      (.leaf 0xe812e98a4924dc91f24548c2)) (.leaf 0xa876a1b)) (.fork (.leaf 0x357cd55) (.leaf
      (words [0x3d275c9cb27209bf, 0x108241dd06a3804c, 0x96151248b1220422, 0x8979a3168c1a3005,
      0x9d6a7469cfa73])))) (.fork (.fork (.leaf 0x12452cfca57)
      (.leaf 0x9c9908c4228f733c8ce873824d0f31bcc3930d08dc)) (.fork (.leaf 0x423d071)
      (.leaf 0x103840690163fd0ea22964a56293ca3528c48b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f04bbd) (.leaf 0x10713c14e80)) (.leaf 0x179558b55c1)) (.fork
      (.leaf 0xe8b2eecba7) (.leaf 0x68e9a1c40c0bf9))) (.fork (.fork (.fork (.leaf 0xc7926a48c3)
      (.leaf 0xd18)) (.leaf 0x31f8c7431a8c602e9ca30)) (.fork (.leaf 0x13133b6ce95) (.leaf
      (words [0x5528c4914230c8bf, 0xc392eb4ba3297ca, 0xaacd573528d1f345, 0x257215be4ba91a53,
      0x57715d]))))) (.fork (.fork (.fork (.fork (.leaf 0x6f0dbc1) (.leaf 0x2e74a4828d48b8))
      (.leaf 0x28c39d6e715)) (.fork (.leaf 0x101d3544d1f) (.leaf 0x25bd3718dc22bb0ad82b388b9)))
      (.fork (.fork (.leaf 0xd7d2ab4a35) (.leaf 0x17d5)) (.fork (.leaf 0x17b142a501d)
      (.leaf 0x108141d50713fe0f193a1cc4730d4bc02ef0ba72b448c9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x40fd03d) (.leaf 0xf733460b3b23808b8)) (.leaf 0x919e2f7)) (.fork
      (.leaf 0x191331a4bf1) (.leaf 0x9d7271c9b626d08e1))) (.fork (.fork (.leaf 0x6ea4937)
      (.leaf 0xbf3)) (.fork (.leaf 0x27553dacf25)
      (.leaf 0x177f585d5ce56f95b83aa0e8730fcadf2b5ca74)))) (.fork (.fork (.fork (.fork
      (.leaf 0x134703fc087) (.leaf 0xe812cfca2b)) (.leaf 0x59694f24e2922237a89b9)) (.fork
      (.leaf 0x8b7cdc9) (.leaf 0x231f3dcce87343caea2b308dc))) (.fork (.fork (.leaf 0x6354ac7)
      (.leaf 0x14bc52e94b6)) (.fork (.leaf 0xa8b50a1) (.leaf 0x29848b8))))))

/-- A part of `db6_5`. -/
def db6_5_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca73) (.leaf 0x3a648d6))
      (.leaf 0x21bf4ead337)) (.fork (.leaf 0xa834b1d) (.leaf 0x57395c43aa0a71))) (.fork (.fork
      (.fork (.leaf 0x2ced0564139) (.leaf 0xf733d58e8137b49d6)) (.leaf 0x63f18f263a18de3554920))
      (.fork (.leaf 0xff93a34e87) (.leaf 0x1a425174f243c80f093c08e973a1cbad)))) (.fork (.fork
      (.fork (.fork (.leaf 0x63d58f3) (.leaf 0x1eca37b4ba62e74a2a25148c2)) (.leaf 0x96f65b1))
      (.fork (.leaf 0xa2bcc5d) (.leaf 0x97c4ddb370cc5731489d7))) (.fork (.fork
      (.leaf 0x2ce126d49af) (.leaf 0x1d63)) (.fork (.leaf 0x15c14075017)
      (.leaf 0x41d4f193c40f063c10eab3aa0e87311cb9c2b58acc293ca3528ac8e123748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c70f1a3c60f16) (.leaf 0x108b41c0d18)) (.leaf 0x21a16a65a3b))
      (.fork (.leaf 0x177930e4be5) (.leaf 0x4048eaa2f68a72))) (.fork (.fork (.leaf 0x59dc9d3)
      (.leaf 0x3a18d142eb08dc)) (.fork (.leaf 0x23173d9cf03)
      (.leaf 0xd1f2e9cba32924a3528ac91523248bf)))) (.fork (.fork (.fork (.fork (.leaf 0x2cac14f)
      (.leaf 0x1bf742c103b355cd183438c7c3178c072fdcbe528d4929)) (.leaf 0x3aa0e9e3a50e8a34388d7))
      (.fork (.leaf 0x6eecd6d) (.leaf 0x3ddcea23a60e0b37f89d7272c8bf))) (.fork (.fork
      (.leaf 0x56e4a77) (.leaf 0xc4030f8c3c)) (.fork (.leaf 0x97b5083) (.leaf 0x10ab376cd18))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a4c67) (.leaf 0x1d6c26f4959))
      (.leaf 0x692d77d)) (.fork (.leaf 0x2f6cbbd) (.leaf 0x9d1a30e37dc9be))) (.fork (.fork (.fork
      (.leaf 0x3fdc8e7) (.leaf 0xe0e37c0dee37b09d3)) (.leaf 0x2cecae12a1ca2d0f6b)) (.fork
      (.leaf 0x165d3d64eaf) (.leaf 0x2b84ad728d48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x23268c923228c8231e) (.leaf 0x3790de2375c99826388d7)) (.leaf 0xae0e8b3)) (.fork
      (.leaf 0x4e74e03) (.leaf 0x9d2a3123ddcf523c24e80382cde2376c9d7262c8e0))) (.fork (.fork
      (.leaf 0x407ca4f) (.leaf 0x3fd0e8c2f04a31)) (.fork (.leaf 0x6ab5033)
      (.leaf 0x3788dc426a88e723248be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x48bd22d)
      (.leaf 0x3d9cf5f3d54efc3bc8ee83b78e0e3800dec3464b9c28d09d526e09b4)) (.leaf 0x2a1d8c5e2e7))
      (.fork (.leaf 0x1bc7315cc05) (.leaf 0x2cdeb362a2ea8a8f5437b0ddb3194ba62e70b1e275c8d7)))
      (.fork (.fork (.leaf 0x8c5c9c7) (.leaf 0x1329)) (.fork (.leaf 0x3d74f53)
      (.leaf 0x6f04d58347cc072b84ad524dc932239c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18bf035c0af) (.leaf 0xf743dc8e812ce89b826d08e0)) (.leaf 0x6ee9a5263a97823c48ad5))
      (.fork (.leaf 0x9c44dc9) (.leaf 0x701d03a35a89bf))) (.fork (.fork (.leaf 0x6f1cae9)
      (.leaf 0x1bf66fd1bf2)) (.fork (.leaf 0x53ed22d) (.leaf 0x1ecb274494f))))))

/-- A part of `db6_5`. -/
def db6_5_106 : Bank ℕ :=
  .fork db6_5_104 db6_5_105

/-- A part of `db6_5`. -/
def db6_5_107 : Bank ℕ :=
  .fork db6_5_103 db6_5_106

/-- A part of `db6_5`. -/
def db6_5_108 : Bank ℕ :=
  .fork db6_5_100 db6_5_107

/-- A part of `db6_5`. -/
def db6_5_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x2b7b701d7a5))
      (.leaf 0x468d18f)) (.fork (.leaf 0x2b0caaf) (.leaf 0x917245a915a454))) (.fork (.fork (.fork
      (.leaf 0x1a91050c0b9) (.leaf 0x37b4d0e2c809b8)) (.leaf 0x6fe9a9264a97c23d48b21)) (.fork
      (.leaf 0x3734dc3) (.leaf 0x17d837f8b312cb89ca2718933)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13544d493504d3934c) (.leaf 0x3be0e802e98b3b2aa4a4928ac8b8)) (.leaf 0x8c6e301))
      (.fork (.leaf 0x1ed3) (.leaf 0xa8aa31e429d09641b8f773c24e87376cba728d0a2a))) (.fork (.fork
      (.leaf 0x972c9ab) (.leaf 0x14af)) (.fork (.leaf 0x11a340ecff5) (.leaf
      (words [0x3224508dd230c8bf, 0x8b9d2b5ca4928ac9, 0xc18e87347cd142e9, 0xe41b0f703c90f1a3,
      0x1bcc5e5178])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3564d57) (.leaf 0x86d5d6c))
      (.leaf 0x5e5d779)) (.fork (.leaf 0x11e7311cbbb) (.leaf 0x1eb47aa8ee9))) (.fork (.fork (.fork
      (.leaf 0x10b126a48e1) (.leaf 0x3438c022e9cb9c28d48c2)) (.leaf 0x3838e0437e8df0347cba2))
      (.fork (.leaf 0x62d4edd) (.leaf 0x40a0d63347cc072fc0ba32924a2b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x96be5ab) (.leaf 0x3a04de2343c8d7)) (.leaf 0xa2f68a9)) (.fork
      (.leaf 0x57b4d7d) (.leaf 0x382cb9d2c80a30))) (.fork (.fork (.leaf 0x29dca59)
      (.leaf 0x59d95fe57810103ff8ff43ab0ea93a1cbd92f18b1c2960a4e26d08bf)) (.fork
      (.leaf 0x1bf742dd03b) (.leaf 0x15d63a1ca56293ca3528c48be)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b64ad7) (.leaf 0x3104b9c)) (.leaf 0x59ad4fb)) (.fork
      (.leaf 0x2cfcb21) (.leaf 0x69818f83c80aeb))) (.fork (.fork (.fork (.leaf 0x2ba48b9)
      (.leaf 0xf763dc8e8138389d6)) (.leaf 0x9c4a5aa910a2da372498a)) (.fork (.leaf 0x3d5ce87)
      (.leaf 0x3ab8e903a1cbad2e74a31235c8c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a486919a446909a40) (.leaf 0x12454048ffc3a78e8e3438bda2f10b3f274c8d7))
      (.leaf 0x2b9197ce5bd)) (.fork (.leaf 0xb39cc7b)
      (.leaf 0x9d7e7293c98f223c24f043a1cdf4376c9d7))) (.fork (.fork (.leaf 0x27449c7)
      (.leaf 0x1ed7)) (.fork (.leaf 0x161f41fd011)
      (.leaf 0xeae3a30d1e2f60bba2950a4f28d4a2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dccf71) (.leaf 0x10203460a4828d4a2a23848c2)) (.leaf 0x6f05bad)) (.fork
      (.leaf 0x17a7319cbe5) (.leaf 0x42d8de631f89ae))) (.fork (.fork (.leaf 0x17c526e4919)
      (.leaf 0x107e3c58c462b78109)) (.fork (.leaf 0x248b3dccf0f) (.leaf 0x3c08e873454ba62b8c91d))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d8c14f) (.leaf 0x3a04d1828d48b8))
      (.leaf 0x57714744c311a435b0933)) (.fork (.leaf 0x1c153804d6f) (.leaf 0xb3c28b83da8b30)))
      (.fork (.fork (.leaf 0x593ca77) (.leaf 0x107841d9074)) (.fork (.leaf 0x9d5508d)
      (.leaf 0x382cb9d2c80a2b))))))

/-- A part of `db6_5`. -/
def db6_5_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b3) (.leaf 0x17a52684915))
      (.leaf 0x57252f3)) (.fork (.leaf 0x24892ce4ad5) (.leaf 0x5301358))) (.fork (.fork (.fork
      (.leaf 0x2469050c0ff) (.leaf 0x10973d9ce813830c782e988e1)) (.leaf 0x86ea0527ba9d82)) (.fork
      (.leaf 0x2b8137e4ddb) (.leaf 0x3a1cd192e98a4928a891423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167459c967059b966c) (.leaf 0xeae3a40d0f)) (.leaf 0x2b7391b6455)) (.fork
      (.leaf 0x25bf31bcc47) (.leaf 0x4254f663d70df6370cc5a27509b6263898c))) (.fork (.fork
      (.leaf 0x2a1326fc995) (.leaf 0x138)) (.fork (.leaf 0x4e74ffd) (.leaf
      (words [0x2b23848dd230c8bf, 0xbba2e70a4f28d4a, 0x830e023454c3f2f6, 0x43dc0eae3aa8e8c3,
      0x10753fd0f7])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a3ce8d)
      (.leaf 0xe80343cba628a88c2)) (.leaf 0x21a164c58d3)) (.fork (.leaf 0x15cf2fdcbd9)
      (.leaf 0x1c166fe103d))) (.fork (.fork (.fork (.leaf 0x51d4937)
      (.leaf 0x75b166647091c046b91a835d49bf)) (.leaf 0x9d6274e9d1273a422cc50)) (.fork
      (.leaf 0x1ecb3d4cee5) (.leaf 0x18ef573918d41dcf0f3aa0c3f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b78addab74adcab70) (.leaf 0x109f373cc352e98b9c28a8995)) (.leaf 0xae4eb75)) (.fork
      (.leaf 0x191d376cd59) (.leaf 0x42d8ddb347cb9d275c98e))) (.fork (.fork (.leaf 0x138d2c74a5f)
      (.leaf 0x2b7d9d3a727429d08c4228c50)) (.fork (.leaf 0x8c95071) (.leaf 0x6a29902)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc4bef) (.leaf 0x40f4a48))
      (.leaf 0x1d6f599d5e5)) (.fork (.leaf 0xf27314cbad) (.leaf 0x423907034648e6))) (.fork (.fork
      (.fork (.leaf 0x37bc9b9) (.leaf 0x108e41c08e1)) (.leaf 0x1ebe7ad1eaa7a80ee9)) (.fork
      (.leaf 0x51c4e9f) (.leaf 0x3fd4e872958a52293ca31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7b45ecb) (.leaf 0x4260f553a04e0137d4df13460ba62cf8a49275c8e0235c8c2))
      (.leaf 0x2b7d9d16727)) (.fork (.leaf 0x10b3379cd1f) (.leaf 0xdc7263098a))) (.fork (.fork
      (.leaf 0x3a44a57) (.leaf 0xa762960a3a)) (.fork (.leaf 0x18ef41fd025) (.leaf 0xe87347c8c2)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x42890a0427909c) (.leaf 0x3464b3b28d48b8))
      (.leaf 0x97de327)) (.fork (.leaf 0x1a5d312cbfb) (.leaf 0x2a2b3824ddb275c98e))) (.fork (.fork
      (.leaf 0x1d6d26f493b) (.leaf 0xca)) (.fork (.leaf 0xa83cf57)
      (.leaf 0x161757395c441dcf173c3cc3f)))) (.fork (.fork (.fork (.fork (.leaf 0x14ff053c091)
      (.leaf 0xae42a2ba8a2a1f3dd8f743da8e8137e0b3e2ce8b2e2758998)) (.leaf 0xd6c3588d583538a35))
      (.fork (.leaf 0x912cdcf) (.leaf 0x42a90963a04de2267899926288b8))) (.fork (.fork
      (.leaf 0x6884aa7) (.leaf 0x5de17765dd1770)) (.fork (.leaf 0xb3dd0b1)
      (.leaf 0x3b78edc3b68d7635c8d0e28d093c))))))

/-- A part of `db6_5`. -/
def db6_5_111 : Bank ℕ :=
  .fork db6_5_109 db6_5_110

/-- A part of `db6_5`. -/
def db6_5_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0x19032634929))
      (.leaf 0x25dd48b51e7)) (.fork (.leaf 0x8b64acd) (.leaf 0xae5ab94ae4ab90))) (.fork (.fork
      (.fork (.leaf 0x1ebf04e40d7) (.leaf 0xf723a04e093140c322e989d2))
      (.leaf 0x4cd132a4c813164000bc7)) (.fork (.leaf 0x375cdcd)
      (.leaf 0x101d3fe0e813460c032f70bd22f20ba72950a4f28d4a3123848bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x150254014fe53f14fa)
      (.leaf 0x75b1a9464b0f673b78df737c0d193438b9c2cc4b252c84ac628d08e0)) (.leaf 0x9d06471)) (.fork
      (.leaf 0x8c74c39) (.leaf 0x9d5908d3838c35))) (.fork (.fork (.leaf 0x28a126d498f)
      (.leaf 0x11a)) (.fork (.leaf 0x48c4ff9)
      (.leaf 0x1bb6420503240a0d1f30d4bac2b8cad528ac93624d093224508e1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3798de43788de0) (.leaf 0x10b737888e023588c2)) (.leaf 0x6e358bb))
      (.fork (.leaf 0x4e4cbc5) (.leaf 0x2b84a870f6b))) (.fork (.fork (.fork (.leaf 0x48fc9d7)
      (.leaf 0x3d60ba7)) (.leaf 0x194664f193264a1029)) (.fork (.leaf 0x6e34ee5)
      (.leaf 0x356491d)))) (.fork (.fork (.fork (.fork (.leaf 0x9d26747)
      (.leaf 0xe0a3460d0f2e98a4928d09d223588c3)) (.leaf 0xa84ea0d)) (.fork (.leaf 0x17c137c4d4d)
      (.leaf 0xc472f64bbb))) (.fork (.fork (.leaf 0x12212c84a55)
      (.leaf 0xae4d0a93d80f563824e0337e0ddb31bc9d7)) (.fork (.leaf 0x852506d)
      (.leaf 0x15d257415be56e146c51a919c4601031407901a405cff7)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2e88b9c) (.leaf 0x2ce1a8a90b742c90a03d50dcf26b08e0))
      (.leaf 0x57455bd)) (.fork (.leaf 0xdd131a4ba3) (.leaf 0x148c5208bd3))) (.fork (.fork (.fork
      (.leaf 0xc5b262c8c3) (.leaf 0x1097)) (.leaf 0x26a099e265098a235c8b8)) (.fork
      (.leaf 0x123b3dace91) (.leaf 0x3aa8e87347cba628c4914230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bba6ee1bb66ed1bb2) (.leaf 0xf5f37dcb272bbcace2b28a4828a89be))
      (.leaf 0x28a59d06719)) (.fork (.leaf 0xf6737fcd0f) (.leaf 0x9c990a73dc8f233a1cdf4376c9d7)))
      (.fork (.fork (.leaf 0x294ca35) (.leaf 0x9cd)) (.fork (.leaf 0x1793422d01d)
      (.leaf 0x3fe4e872ef0a4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40d103240c102e)
      (.leaf 0xf7337b4d5e3560b9c2ceca4923088b8)) (.leaf 0x80f6033)) (.fork (.leaf 0x18f93144bed)
      (.leaf 0x28a93dcce873824df4376cdc83710c602b88ad8275c9c7))) (.fork (.fork
      (.leaf 0x1a8b26ac929) (.leaf 0xa2)) (.fork (.leaf 0x273d3d64f27)
      (.leaf 0x63956215738f0d2b84a74)))) (.fork (.fork (.fork (.fork (.leaf 0x12e9028c087)
      (.leaf 0x3a04d18)) (.leaf 0x1644537137448309a3)) (.fork (.leaf 0x21a737dcd93)
      (.leaf 0xe0c3828ddb346498f))) (.fork (.fork (.leaf 0x62dcaa7) (.leaf 0x4eb93ac4ea93a8))
      (.fork (.leaf 0xa84d09d) (.leaf 0x31e0c6e3190c5a2e98a2a))))))

/-- A part of `db6_5`. -/
def db6_5_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2984a5f) (.leaf 0xf6137e4d0e))
      (.leaf 0x1d774e7d313)) (.fork (.leaf 0x275f2cecaef) (.leaf 0x465918c3a28a59))) (.fork (.fork
      (.fork (.leaf 0x2a270584127) (.leaf 0xe8131e0ba6)) (.leaf 0x5e497885df9774352c914)) (.fork
      (.leaf 0x382cded) (.leaf
      (words [0xc52924a3124548bf, 0x8d0e3004be82f6cb, 0x1cff53a1cd68355, 0xa40f903a408101c4,
      0x130]))))) (.fork (.fork (.fork (.fork (.leaf 0x18cc63298c863198c4)
      (.leaf 0x1eca3ba0ded3600d0f2ce4ac42b00ab028d08b8)) (.leaf 0x9ca65bd)) (.fork
      (.leaf 0x9d5cc55) (.leaf 0xae5ab90ae110a93dacdc331c0b3a26848b8))) (.fork (.fork
      (.leaf 0x2b91274499f) (.leaf 0x1223)) (.fork (.leaf 0x15b94075011) (.leaf
      (words [0x3528ac9262478914, 0xcba72e8cad9293ca, 0x578d583538d1f314, 0x241fd02735b0d603,
      0x18e2637178])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c14f03)
      (.leaf 0x3dd0f703830e083438a4827509d023588b8)) (.leaf 0x6f75a75)) (.fork (.leaf 0x5d24be5)
      (.leaf 0xb3bace442c4c78))) (.fork (.fork (.fork (.leaf 0x1627) (.leaf 0xb20))
      (.leaf 0x23808d623088b8)) (.fork (.leaf 0x23093d64f05)
      (.leaf 0x3c88f083a1cd623538d1f343cc5230fcba62e8cae12b60ace292491423748bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x270c14f) (.leaf 0x40fce813460a4828d48b8))
      (.leaf 0x29d8a6c2988a5828e88b9)) (.fork (.leaf 0x1aa537fcd61) (.leaf 0x3724d1f2e8c98c)))
      (.fork (.fork (.leaf 0x14fd2c94a67) (.leaf 0xad82b58ad4)) (.fork (.leaf 0x25cb42cd081)
      (.leaf 0x41bcd18)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x317cc5b)
      (.leaf 0x1eca53cd483)) (.leaf 0x645d7af)) (.fork (.leaf 0x425cc61) (.leaf 0x25bc9150ddb)))
      (.fork (.fork (.fork (.leaf 0xf5d26f48d7) (.leaf 0x3abcbda2f60a48))
      (.leaf 0xb39ab7ea85a8ae3d7cb26)) (.fork (.leaf 0x161f3c5cea9)
      (.leaf 0xe87347cc042fdcbe42e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8bfe2fd) (.leaf 0xb3eab84a8728c4a2f90ab3dc8f663d60f563a04ba6)) (.leaf 0xadce8a1))
      (.fork (.leaf 0x4cdcd97) (.leaf 0xa30a8be9d78f773d48f093a1cddb30d09d7))) (.fork (.fork
      (.leaf 0xff7295ca4f) (.leaf 0x167659615fe57810103ff8ff43ab0ea93a1cbd92f1cb202960a4e28ac8bf))
      (.fork (.leaf 0x1a794285033) (.leaf 0x974a46a37b89b2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x47b51e9) (.leaf 0xb3b230c8b8)) (.leaf 0x28c58c962df)) (.fork (.leaf 0x1bbb3104c05)
      (.leaf 0x3824ddb275c991))) (.fork (.fork (.leaf 0x8b94995) (.leaf 0x1ba1)) (.fork
      (.leaf 0xb3ccf6b) (.leaf
      (words [0x4928eca2b27408bf, 0xbe22e98aeb2b54a, 0x11cc413018bf82fb, 0xc3820d5e3554c573,
      0xea83a38e8a3a1ce0, 0xc0f203c58f0f3ab0, 0x587d03e40e901e3d, 0xc45f797ce5e31786, 0x8c39b])))))
      (.fork (.fork (.fork (.fork (.leaf 0x179b046c0a3) (.leaf 0x2b7b3dd0f723a049b823848c2))
      (.leaf 0x6e81a3863417683be0ac1)) (.fork (.leaf 0x9794e01) (.leaf 0x101437fcdf62e749bf)))
      (.fork (.fork (.leaf 0x6ea4ad1) (.leaf 0x6a89aa06a71a9a)) (.fork (.leaf 0x51dd1a7)
      (.leaf 0x1eca382cd89))))))

/-- A part of `db6_5`. -/
def db6_5_114 : Bank ℕ :=
  .fork db6_5_112 db6_5_113

/-- A part of `db6_5`. -/
def db6_5_115 : Bank ℕ :=
  .fork db6_5_111 db6_5_114

/-- A part of `db6_5`. -/
def db6_5_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23988e0) (.leaf 0x17a5373cd6b))
      (.leaf 0x1bbb477d1a7)) (.fork (.leaf 0x204d2cccabb) (.leaf 0x9cda7349cca72e))) (.fork (.fork
      (.fork (.leaf 0x1c0d05640c1) (.leaf 0x42610953dcce8131e09d6)) (.leaf 0xac42ae8ab02a98a2b))
      (.fork (.leaf 0x28b137e4dc9) (.leaf 0x35b4933)))) (.fork (.fork (.fork (.fork
      (.leaf 0x147651d147251c146e) (.leaf 0xe0b3464ba62e74b3b2aa0aa629209c926cc8b8))
      (.leaf 0x9796483)) (.fork (.leaf 0x22d9316cc39)
      (.leaf 0x97c50a742810963d70efc3b78e81382cddb370cb1c275c8d7))) (.fork (.fork (.leaf 0x9cbc9af)
      (.leaf 0x1fff)) (.fork (.leaf 0x11d741c4ff7)
      (.leaf 0x11e94204eae3a30bd82ef8bba2e70ae1293ca3528ac8e1230c8bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3654d93) (.leaf 0x86add6c)) (.leaf 0x5f9d7c9)) (.fork
      (.leaf 0x2f6cbc7) (.leaf 0x9c9a71c3c8cae8))) (.fork (.fork (.fork (.leaf 0x467c937)
      (.leaf 0xd0e2e9cb9c)) (.leaf 0x544950853f94f44024bd0)) (.fork (.leaf 0x688cee5)
      (.leaf 0xe873560d1f2e9cba32924a35230c8b8)))) (.fork (.fork (.fork (.fork (.leaf 0x97d65f1)
      (.leaf 0x3150c502e98aef2920a2a)) (.leaf 0xae46a29)) (.fork (.leaf 0x35bcd51)
      (.leaf 0x9d3a5b096ba47e91224468c8a2d93804ddb3720dc4347cc352e8c9d7272c9aa))) (.fork (.fork
      (.leaf 0x11d92b3ca57) (.leaf 0xf763d60bac)) (.fork (.leaf 0x707503f) (.leaf
      (words [0x362458914239c8b9, 0x8bbc2958a52293c9, 0xed01c404cff42fe, 0x44661190463903e4,
      0x11a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1f)
      (.leaf 0xc6126348c2)) (.leaf 0x21af541d499)) (.fork (.leaf 0xd6b301cba3)
      (.leaf 0x6ac19483dc0b3b))) (.fork (.fork (.fork (.leaf 0x2f4c8c9) (.leaf 0x3a049d626d88d6))
      (.leaf 0x9d1a5de91da30e37d49be)) (.fork (.leaf 0x11cb3bece8d)
      (.leaf 0x63e18e24bd12f24634fff3fccf26355cc5030e4bef2f44bad28c491e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a846a09a8069f9a7c) (.leaf 0xded3464b9d)) (.leaf 0x97d65db)) (.fork
      (.leaf 0xefb365cd15) (.leaf 0x3c60ae3))) (.fork (.fork (.leaf 0x2a9ca31) (.leaf 0x17e1))
      (.fork (.leaf 0x40ed01d) (.leaf 0x41e4e873478c3f2f68bd82ee8b9c293ca2b23848bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x402d007) (.leaf 0x1927)) (.leaf 0x703dc05)) (.fork
      (.leaf 0x18df30dcbf1) (.leaf 0x10b23788ddb3720ba32920a2a263898a235c8b8))) (.fork (.fork
      (.leaf 0x1905263491f) (.leaf 0x7a)) (.fork (.leaf 0x9c44f27)
      (.leaf 0xe87347cba3292491423588b8)))) (.fork (.fork (.fork (.fork (.leaf 0x11a1030407b)
      (.leaf 0x3d54ede3a04b312b10a4828ac9c923848b9)) (.leaf 0x58014984cc11c83640959)) (.fork
      (.leaf 0x364cd7f) (.leaf 0x9d5a5e53d7ce87380cd0f2bb0aea2b30a4928c48dc))) (.fork (.fork
      (.leaf 0x5de4acf) (.leaf 0x48a12264891220)) (.fork (.leaf 0xa2c5097)
      (.leaf 0x3798dc8343ca35))))))

/-- A part of `db6_5`. -/
def db6_5_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d3) (.leaf 0xd6f300cb9c))
      (.leaf 0x59fd3af)) (.fork (.leaf 0x9c44aeb) (.leaf 0x15044e709cb))) (.fork (.fork (.fork
      (.leaf 0x273104e4111) (.leaf 0x425ce812e9c8e0)) (.leaf 0xf243c68f103c18d0f)) (.fork
      (.leaf 0x2ce537d4de1) (.leaf 0x118c40a4e8e3a1cbef2f7cb9d28c48e123248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e35789) (.leaf 0x75b0f772c9caa62a88a34271c9bf26d493e))
      (.leaf 0x91ce46d)) (.fork (.leaf 0x27153184c57) (.leaf
      (words [0x202c78a3423708b8, 0x8c3930d0b9c2ce8b, 0x1e0c723190c60317, 0x7383cddb3460c7a3,
      0x2d842a50993dcce8, 0x2b93ae427569c42])))) (.fork (.fork (.leaf 0x2a2f275c997) (.leaf 0xc75))
      (.fork (.leaf 0x51ed007) (.leaf 0x53f106d4050ff63c0cc5330c8bd82f38bba2e70a6723848c9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3abcead) (.leaf 0x3124c3f2e748c2))
      (.leaf 0x6485917)) (.fork (.leaf 0x16213124bdb) (.leaf 0x25e49769083))) (.fork (.fork (.fork
      (.leaf 0x54149c9) (.leaf 0x1d6d59c55fa57e15e65780df7)) (.leaf 0x2a26a872a12a8210a1)) (.fork
      (.leaf 0x21bd3ddcefd) (.leaf 0x17de5f0103b3dc0f523018c002c68a49)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2ceab3a2ce6b392ce2) (.leaf 0x178e41c5020407901a37d4d182e709c7245891423808c3))
      (.leaf 0xb3eecdd)) (.fork (.leaf 0x6954d5f) (.leaf 0x382cb3c2cbc9d7272c8bf))) (.fork (.fork
      (.leaf 0x51dca6b) (.leaf 0x27563a1cd192e8caec2ba0a4f28c48e1)) (.fork (.leaf 0x91cd075)
      (.leaf 0x86c1d6c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30e4c35)
      (.leaf 0x1d6c3da4efb)) (.leaf 0x28af5995631)) (.fork (.leaf 0x407cbe9)
      (.leaf 0x6989a443584928))) (.fork (.fork (.fork (.leaf 0xee124f48dd) (.leaf 0xd0e2e988d6))
      (.leaf 0x973a5c496ea5b03c64ae4)) (.fork (.leaf 0x14fb3d74ea1) (.leaf 0xbf72f94bac2924a2b))))
      (.fork (.fork (.fork (.fork (.leaf 0x868619f)
      (.leaf 0x1092405cff63a00d19343cbd82e98a6023808d7)) (.leaf 0x9d7e741)) (.fork
      (.leaf 0x483cdd7) (.leaf 0x9d24df4376c9d7))) (.fork (.fork (.leaf 0x3c24acf)
      (.leaf 0x3650d903454ac728ec8bf)) (.fork (.leaf 0x1a4341ad02f)
      (.leaf 0x347cc372eb4b9d28c48c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464518f)
      (.leaf 0x6ff9bf85f197c03da0dfe37c4b312cb89c626e48e0235c8b8)) (.leaf 0x8b9e2d9)) (.fork
      (.leaf 0x6a94bf7) (.leaf 0xddb26b8995235c8b9))) (.fork (.fork (.leaf 0x203d26f494f)
      (.leaf 0x131f)) (.fork (.leaf 0xadecf5f) (.leaf
      (words [0xe12b5491423748bf, 0xcd1430e4be82eb4a, 0xa1cd623538d4a347, 0x41b4f0f3aa0e8a3,
      0x1bad5dd977]))))) (.fork (.fork (.fork (.fork (.leaf 0x165104e4099)
      (.leaf 0x1096424ce8131e0c5a)) (.leaf 0x4c293004bd92ec3a58a5f)) (.fork (.leaf 0x96bcdc9)
      (.leaf 0x376c98f))) (.fork (.fork (.leaf 0x6974ae3) (.leaf 0x1912644190c)) (.fork
      (.leaf 0x4dad209) (.leaf 0x1d6c4e75331))))))

/-- A part of `db6_5`. -/
def db6_5_118 : Bank ℕ :=
  .fork db6_5_116 db6_5_117

/-- A part of `db6_5`. -/
def db6_5_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x265c995) (.leaf 0x190226a491d))
      (.leaf 0x516d2fb)) (.fork (.leaf 0x23272cecad1) (.leaf 0x145a4bc8921))) (.fork (.fork (.fork
      (.leaf 0x3f40f3) (.leaf 0x9d5908d3a04c342c848e1)) (.leaf 0x6e81b966e31b8240e0c03)) (.fork
      (.leaf 0x2a1d3804dd1) (.leaf 0x103e40e8e872ef0bad2e74a4928eca3124508e123248bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15fc57e95f857d95f4)
      (.leaf 0x10263804d75355cbef2cc4b252b10aa628d08b8)) (.leaf 0x28c3922e445)) (.fork
      (.leaf 0x246331ecc3f) (.leaf 0x10a7376cdc330d49d7))) (.fork (.fork (.leaf 0x28c3274c98d)
      (.leaf 0x99b)) (.fork (.leaf 0x12fd40bcfff) (.leaf 0x139448e923848c122e4004b322974a59)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3810e023800dfe)
      (.leaf 0x123748c92303800b9d27248c2)) (.leaf 0x6f1d8ff)) (.fork (.leaf 0x14a530d4bd1)
      (.leaf 0x59b9664404cbd8))) (.fork (.fork (.fork (.leaf 0x4dac995) (.leaf 0xc79))
      (.leaf 0x231e8c5230a8c0106f)) (.fork (.leaf 0x705cf77)
      (.leaf 0x3a1cd59347cc343018ba62e8ca4928d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x28c6a3128c2a3028be) (.leaf 0xe81343cba629249d2)) (.leaf 0xa8a6a1f)) (.fork
      (.leaf 0x637cd59) (.leaf 0xf60376c9d7263898b))) (.fork (.fork (.leaf 0x4c0ca61)
      (.leaf 0x245542a50783c88c52)) (.fork (.leaf 0x22ef429d06b)
      (.leaf 0x19053718dc2355cd1f2e8c91f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f78bdc2f68bd8) (.leaf 0x40048e0)) (.leaf 0x18ed58855c5)) (.fork
      (.leaf 0xeaf2f6cbad) (.leaf 0x1ff47a30c4b))) (.fork (.fork (.fork (.leaf 0x358c92b)
      (.leaf 0x3d60ba72e70a3424c091923808c2)) (.leaf 0x42c10a642710923a04a48)) (.fork
      (.leaf 0x135b3c8ce97) (.leaf
      (words [0xa328c491523208bf, 0x4bde2f68bc02eb4b, 0x47cc5030e4c322fe, 0xe3a28e873558d4a3,
      0x30a4070ea83a88e8, 0x178a5e0177651c9]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bf66fd1bf26fc1bee) (.leaf 0x10b242c10993710c7a2e988e0)) (.leaf 0x9c9e71d)) (.fork
      (.leaf 0x103f35acd1f) (.leaf 0x274a9d222d83828df4376c9d7))) (.fork (.fork (.leaf 0x2b8ca3b)
      (.leaf 0x25e9)) (.fork (.leaf 0x5f7d01d)
      (.leaf 0x16114cf523a48e123048b90013a60e8c2f68ad02950a4f28d48b9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x41e5075) (.leaf 0x37b4b252c849c126e48b8)) (.leaf 0x96c62e1)) (.fork
      (.leaf 0x3004bf7) (.leaf 0xadce73891c50a742310783da4f593a1ce01376c9c8))) (.fork (.fork
      (.leaf 0x1be92684933) (.leaf 0xc0)) (.fork (.leaf 0x275f3dccf27)
      (.leaf 0x1bc1477d07740f8f0f301cc022b84ad724dc932247c8e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26408f) (.leaf 0x2cef42acf743d80f583d58ef23a04e0231ecba62c90b20))
      (.leaf 0x166c541139c48d09cb)) (.fork (.leaf 0x8c04ded)
      (.leaf 0x4224e873460c342b78ad428ec8b8))) (.fork (.fork (.leaf 0x63b4ae1)
      (.leaf 0x57015be56f15b8)) (.fork (.leaf 0xae0d0ab) (.leaf 0xdec2c80b1a26e48b8))))))

/-- A part of `db6_5`. -/
def db6_5_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ac8ab02ab8aac) (.leaf 0xf77274c8d6))
      (.leaf 0x4e7538b)) (.fork (.leaf 0xadecb25) (.leaf 0x68e18d03be0ac1))) (.fork (.fork (.fork
      (.leaf 0xa4923848b9) (.leaf 0xa314f733d58e81275899023588b9)) (.leaf 0x6989a586939a443584928))
      (.fork (.leaf 0x406ce81) (.leaf 0xff53a1cd1f3438bde2e74a4928c491523248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x191c64699186459914) (.leaf 0x4000ded2e98b9d23808c3))
      (.leaf 0x96f65b3)) (.fork (.leaf 0x31ecc67) (.leaf 0x9d2a7489c40e8737d0c7f314cbad2c90a31)))
      (.fork (.fork (.leaf 0x2cf3272c9af) (.leaf 0x2b71)) (.fork (.leaf 0x15d740ed011)
      (.leaf 0xe87347cd0e2e9c8b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c9cf25)
      (.leaf 0x10072f78bc82e748c3)) (.leaf 0x6955a4b)) (.fork (.leaf 0x178330fcbe9)
      (.leaf 0x3b70d742a9093c))) (.fork (.fork (.leaf 0x24dc919) (.leaf 0x10163ab8bde29d8099))
      (.fork (.leaf 0x23273dccf09) (.leaf 0x3a1cd58347cd0e3118ba72e8cae22b84ad829248b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x31ac127) (.leaf 0x109f373cd182e98b9c2b30a2a2658995))
      (.leaf 0x405900c4008ff834788e1)) (.fork (.leaf 0x6f1cd6f)
      (.leaf 0x59d966448b0e0e3830df83464ba2))) (.fork (.fork (.leaf 0x15f32abca77)
      (.leaf 0xdd03738dcc)) (.fork (.leaf 0x2721428508f) (.leaf 0x42d4e80)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31f4c7b) (.leaf 0x1eca26cc94f)) (.leaf 0x6a6d7cd))
      (.fork (.leaf 0x11992fe4bbd) (.leaf 0x97c2488383c9d0))) (.fork (.fork (.fork
      (.leaf 0x102f249c8e1) (.leaf 0x91f0c392e708c3)) (.leaf 0xb3e2b90a8a28c03ddcb38)) (.fork
      (.leaf 0x5d9cefb) (.leaf
      (words [0xd42924a3524648bf, 0x4c392fd8ba32bb0a, 0x5b8d6a3560d4e30f, 0x575919e42090293,
      0xbc66f118e25dd977, 0x6f39]))))) (.fork (.fork (.fork (.fork (.leaf 0x245c916a458915a454)
      (.leaf 0x4284e813788d0f26508d7)) (.leaf 0xae5e8c7)) (.fork (.leaf 0x526cd93)
      (.leaf 0x10b6429ce87))) (.fork (.fork (.leaf 0x10712b34a4f)
      (.leaf 0x15e04058ffe3fd0ef23ba0ede3a78e873454bd92f1ca7729c8a49235c8b9)) (.fork
      (.leaf 0x1bad41c503f) (.leaf 0x2b04aa5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13044c093004bf92fc) (.leaf 0x4e2ce803464bc829209b7)) (.leaf 0x2b838c4e2f1)) (.fork
      (.leaf 0x1be931c4c03) (.leaf 0x10a73dccddb370cd1831949d726288dc))) (.fork (.fork
      (.leaf 0x915499f) (.leaf 0xf2)) (.fork (.leaf 0x4024ff5)
      (.leaf 0x40f102035b0d683560d543010bee2924a2b2470918)))) (.fork (.fork (.fork (.fork
      (.leaf 0x191904c40af) (.leaf 0xf743dc8e812ce89d627509d2)) (.leaf 0x6f11a5c63d178c3c70ae1))
      (.fork (.leaf 0x9cbcde7) (.leaf 0x465918c3a28a56))) (.fork (.fork (.leaf 0x6ffcb21)
      (.leaf 0x1eda7b61ed4)) (.fork (.leaf 0x58451d9) (.leaf 0x86add6d))))))

/-- A part of `db6_5`. -/
def db6_5_121 : Bank ℕ :=
  .fork db6_5_119 db6_5_120

/-- A part of `db6_5`. -/
def db6_5_122 : Bank ℕ :=
  .fork db6_5_118 db6_5_121

/-- A part of `db6_5`. -/
def db6_5_123 : Bank ℕ :=
  .fork db6_5_115 db6_5_122

/-- A part of `db6_5`. -/
def db6_5_124 : Bank ℕ :=
  .fork db6_5_108 db6_5_123

/-- A part of `db6_5`. -/
def db6_5_125 : Bank ℕ :=
  .fork db6_5_93 db6_5_124

/-- A part of `db6_5`. -/
def db6_5_126 : Bank ℕ :=
  .fork db6_5_62 db6_5_125

/-- A part of `db6_5`. -/
def db6_5_127 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x1d6d26fc95b))
      (.leaf 0x5985229)) (.fork (.leaf 0x2ae4aa5) (.leaf 0x204c812a046))) (.fork (.fork (.fork
      (.leaf 0x194105640af) (.leaf 0x1094424cf723a04dee31e0c643178c5c2ce89c926d08e0))
      (.leaf 0x6f39a6663f97963c98ae9)) (.fork (.leaf 0x9ce4ded) (.leaf 0x7049c10701903d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4c3530b) (.leaf 0x3464d0e2e9cb3b23848b8))
      (.leaf 0x2cd98c262fb)) (.fork (.leaf 0x6fe4c03)
      (.leaf 0x429cf733a1cddb370cd1f31909d726288dc))) (.fork (.fork (.leaf 0x919c9af)
      (.leaf 0x1773)) (.fork (.leaf 0x11854074ff5) (.leaf
      (words [0xeb2b84ad524748bf, 0xcf033560d57343ca, 0x6591864600f163c3, 0xe63f18de5e255c84,
      0x1bb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3450d0e) (.leaf 0xd812ac4a34))
      (.leaf 0x6eb5775)) (.fork (.leaf 0x11a3301cbc1) (.leaf 0x3798dc8343ca3a))) (.fork (.fork
      (.fork (.leaf 0x103f24cc8e7) (.leaf 0xe0c3710d0e2e9cb9c28d091823808c2))
      (.leaf 0x9d427289c026d88e1)) (.fork (.leaf 0x5dc4f07)
      (.leaf 0x1029347cc5330f4c39301cbf62f90be22e8cad42924a3524508bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x247091ba46c91aa468) (.leaf 0x2b7ba8ace813788dc4343cba62ce89d727209bc))
      (.leaf 0xb3668a9)) (.fork (.leaf 0x5374ddb)
      (.leaf 0x274a9c7a4483dc8f583c9ce803788ddb3718c34275c98b23808d7))) (.fork (.fork
      (.leaf 0x107f2b7ca49) (.leaf 0xded3624d7f)) (.fork (.leaf 0x1bb741dd03b)
      (.leaf 0x3648d743464ba3)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aecab7)
      (.leaf 0x3da8f5d3d58dec2c708d6)) (.leaf 0x4e7539b)) (.fork (.leaf 0xae4cb3b)
      (.leaf 0x69098da3c08acb))) (.fork (.fork (.fork (.leaf 0x29ac8bf)
      (.leaf 0x2a29a308f732ce89d627509ab2688995)) (.leaf 0x6f29bc06ed9bac35a4932)) (.fork
      (.leaf 0x3be4e81)
      (.leaf 0x571145840f90293a1cd613558d0e301cbef2f04b9d2924a3124548d723248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x649d923) (.leaf 0x100137b4b9d)) (.leaf 0x2a0d97665bb)) (.fork
      (.leaf 0xa84cc69) (.leaf 0xddb370c9d7))) (.fork (.fork (.leaf 0x2cf7275c9ab) (.leaf 0x14e))
      (.fork (.leaf 0x15dd40fd015) (.leaf 0x108e3a1cd68347cd142e9ca4f28d4a2b23848bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3d64f53) (.leaf 0xde226bc9aa23808c2)) (.leaf 0x6955a53))
      (.fork (.leaf 0x178d312cbe7) (.leaf 0x3be8d922b0895a))) (.fork (.fork (.leaf 0x5dc4919)
      (.leaf 0x10243550bec24700af)) (.fork (.leaf 0x912cf0d)
      (.leaf 0x6ef8e873560d1f3438c462e9cba32b88ad829248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x35940b9) (.leaf 0x103b3a04d182e98acc28d48b8)) (.leaf 0x56f14544bb11843530915))
      (.fork (.leaf 0x1bd93714d6f) (.leaf 0xae590a63a1cdef37b0ddb))) (.fork (.fork
      (.leaf 0x16112b44a73) (.leaf 0xe023800dfe)) (.fork (.leaf 0x272942a508b)
      (.leaf 0x3dace80))))))

/-- A part of `db6_5`. -/
def db6_5_128 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26909a2268099e) (.leaf 0x6425902))
      (.leaf 0x523532b)) (.fork (.leaf 0x910cad5) (.leaf 0x14644bf092b))) (.fork (.fork (.fork
      (.leaf 0x22db046c0f3) (.leaf 0xf663a04e0c3808ba6274c8e1)) (.leaf 0x21487f81e787440c37))
      (.fork (.leaf 0x2a2f383cdcf) (.leaf 0x35a0c022e74a3124cc8e123248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1610583960c5829608) (.leaf 0xd192e9cb9c2cec8b8)) (.leaf 0x915e44d)) (.fork
      (.leaf 0x91ccc3d) (.leaf 0x8b610b73a1cc4030d0c332e9caea2b308e6))) (.fork (.fork
      (.leaf 0x28c5275498f) (.leaf 0x10a3)) (.fork (.leaf 0x130f40fcfff)
      (.leaf 0x423ce873148a4f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x380ce01)
      (.leaf 0x3538d4a3460be92e70914)) (.leaf 0x6fcd923)) (.fork (.leaf 0x14bb312cbd3)
      (.leaf 0x59b9664405cbd8))) (.fork (.fork (.fork (.leaf 0x4e449b7) (.leaf 0x2e708c3))
      (.leaf 0x922247e91d246a41dcc3c)) (.fork (.leaf 0x3becedd) (.leaf
      (words [0xf62f98be42e98a2b, 0x4c57311cc3f3014b, 0xdf97765dc1081356, 0x45e3978a5e217805,
      0x1bc66ee979]))))) (.fork (.fork (.fork (.fork (.leaf 0x2a10a83aa0ca82aa08)
      (.leaf 0x376cd632688933)) (.leaf 0xb396b7d)) (.fork (.leaf 0x638cd57)
      (.leaf 0x376c9d7263898b))) (.fork (.fork (.leaf 0x13152a94a5f)
      (.leaf 0x2cfcae510b442a90993dcce81)) (.fork (.leaf 0x22fb42cd06d)
      (.leaf 0xe0c3808d152e9ca4f27509d023748bf)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f74bdb) (.leaf 0x10712b34a48)) (.leaf 0x1a4958455d1)) (.fork (.leaf 0x3b7cbad)
      (.leaf 0x20127aa8c69))) (.fork (.fork (.fork (.leaf 0x35dc93f)
      (.leaf 0x3184b9c263898a23808c2)) (.leaf 0x42d90ac42890983a04a4e)) (.fork
      (.leaf 0x138d3d54e97) (.leaf 0x4040bdd)))) (.fork (.fork (.fork (.fork (.leaf 0x701dc05)
      (.leaf 0xb372a2a42dd0a03d50dcf26b08e0)) (.leaf 0x9cbe721)) (.fork (.leaf 0x41bcd1f)
      (.leaf 0x2b7291ccf223c60f0637b0ddb3464c5230d0ad42b309b8))) (.fork (.fork (.leaf 0x3784a35)
      (.leaf 0x2a21)) (.fork (.leaf 0x5f7d021)
      (.leaf 0x108f41fd0774058ff83c20c5330f4bdf2f48bc82ef8bbc2e9caef))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x420d081) (.leaf 0xded3464d0f2ceca3527508b8)) (.leaf 0x96ee2eb)) (.fork
      (.leaf 0x1a4730e4bfb) (.leaf 0x2ce6a8ace09376cb33275c98e))) (.fork (.fork
      (.leaf 0x1c0726fc933) (.leaf 0x146f)) (.fork (.leaf 0xa284f59) (.leaf
      (words [0x3224a091f23708c9, 0x8ae22b78ad724dc9, 0x1cbf62e9cb9d2ba, 0x23a1cd61347cc403,
      0x69817883c80f0]))))) (.fork (.fork (.fork (.fork (.leaf 0x146902e4091)
      (.leaf 0xf583d58e813808ba72ce8b20)) (.leaf 0x59f15144eb124438309d3)) (.fork (.leaf 0x8c1cdf1)
      (.leaf 0x9d58f723a1ce0a376c98f))) (.fork (.fork (.leaf 0x63f4aed) (.leaf 0x57795dc57695d6))
      (.fork (.leaf 0xae2d0ab) (.leaf 0x3650d903438ac728d08b8))))))

/-- A part of `db6_5`. -/
def db6_5_129 : Bank ℕ :=
  .fork db6_5_127 db6_5_128

/-- A part of `db6_5`. -/
def db6_5_130 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913) (.leaf 0x17a43734d69))
      (.leaf 0x47151b1)) (.fork (.leaf 0x21a12c84ac3) (.leaf 0x9d527529d4274e))) (.fork (.fork
      (.fork (.leaf 0x3840cd) (.leaf 0x10964254e813838c78275c8d7)) (.leaf 0xd943628d8035d8b9d))
      (.fork (.leaf 0x28b93804dc5) (.leaf 0x3a1cd192960a5628e8a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148051f947c51e9478) (.leaf 0x7b2db8f2cecab12744947235c8b8)) (.leaf 0x9c56445))
      (.fork (.leaf 0x22e7319cc35) (.leaf 0x429cddb370cd18275c8dc))) (.fork (.fork
      (.leaf 0x9ce49b9) (.leaf 0xae5)) (.fork (.leaf 0x11df41dcff5)
      (.leaf 0x409cbf72fb8ba72c68a4f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3720dc63710dc2) (.leaf 0x40f90203a04a48)) (.leaf 0x5f8d7cf)) (.fork
      (.leaf 0x130b300cbc7) (.leaf 0x9c9a71c3c9cae8))) (.fork (.fork (.fork (.leaf 0x11d1)
      (.leaf 0xd0e2e9c8d6)) (.leaf 0x59e166e599165a4044bd8)) (.fork (.leaf 0x6914f05)
      (.leaf 0xf703d48bed2cf0b1e2c68a49)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27229c8271e9c7271a) (.leaf 0xd0f23588b9)) (.leaf 0xb366a11)) (.fork
      (.leaf 0x5de4d4f) (.leaf 0xf60376cc5230d49d7272098b23848c3))) (.fork (.fork
      (.leaf 0x11e72b7ca53) (.leaf 0x2a2ca8aaa24a8889d7271c997)) (.fork (.leaf 0x74e5095)
      (.leaf 0x103b4058ea23a60a56293ca3528c4914239c8b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ca4b25) (.leaf 0x2fc4a2a)) (.leaf 0x52b54a3)) (.fork (.leaf 0x35dcba3)
      (.leaf 0x257894023988c3))) (.fork (.fork (.fork (.leaf 0xbe524648c9) (.leaf 0xe8127588d6))
      (.leaf 0x9d225e091e231037dc9c0)) (.fork (.leaf 0x11df3c3ce8d) (.leaf
      (words [0x312458914239c8c8, 0x8bec2f44bad2e8ca, 0xc20d503528c5030c, 0xd40a501e3fccf263,
      0x4bc918]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a3da8b) (.leaf
      (words [0xce2b28a4826f48d7, 0xb202c68aec2ba0a, 0x830e0837d0b3f2c9, 0x6976a31e3ddce813,
      0x9d7275]))) (.leaf 0x9c7e711)) (.fork (.leaf 0x3c44d15)
      (.leaf 0xae127268c122e8429cf743d58f263c90f203c10e8137dcddb3158c34))) (.fork (.fork
      (.leaf 0x2b14a31) (.leaf 0x1c19)) (.fork (.leaf 0x5d9d01d)
      (.leaf 0x4238e873478d152e9ca4f28eca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x405d011) (.leaf 0x1be3)) (.leaf 0x7b55d6d)) (.fork (.leaf 0x18e330fcbed)
      (.leaf 0xb3aa8c44250e09376c9d7))) (.fork (.fork (.leaf 0x193d272c91d) (.leaf 0xa63)) (.fork
      (.leaf 0x9c8cf25) (.leaf 0xe8730d4bad2ba88dc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x11bd038407b) (.leaf 0x40f10322e9cb9c28ac93723808c2)) (.leaf 0x15fe525932e471895d))
      (.fork (.leaf 0x1ee93824d7d) (.leaf 0x37e49be))) (.fork (.fork (.leaf 0x5e2cae3)
      (.leaf 0x4919244490923e)) (.fork (.leaf 0xa2ed097) (.leaf 0x353ca34))))))

/-- A part of `db6_5`. -/
def db6_5_131 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28c4a2b) (.leaf 0xd4d2fa4b9c))
      (.leaf 0x18db4ced2f5)) (.fork (.leaf 0x9c7caeb) (.leaf 0x167648f89d5))) (.fork (.fork (.fork
      (.leaf 0x274d0564111) (.leaf 0xe813830ba62e748e0)) (.leaf 0x422107e41d106a34648e0)) (.fork
      (.leaf 0x2ceb37dcde7) (.leaf 0x15c4463102f3460bde2f04ba72924a3528c48e123248bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5e9d7a5)
      (.leaf 0x75b55144eb0e0b3804df535d8b392c70a4928d0a2a26d48b8)) (.leaf 0x91f646b)) (.fork
      (.leaf 0x271f319cc53) (.leaf 0x3dd0f6a3a1cdf037b0ddb370cc342e709d7))) (.fork (.fork
      (.leaf 0x2b7326cc99f) (.leaf 0x120d)) (.fork (.leaf 0x5265007)
      (.leaf 0x4000ff62f68bd82f10bba2e708e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b84edd) (.leaf 0x3fe4e802ef0a48)) (.leaf 0x650d933)) (.fork (.leaf 0x162d315cbdd)
      (.leaf 0x27569ce108d))) (.fork (.fork (.fork (.leaf 0x54549d7) (.leaf 0xa48))
      (.leaf 0xae52b8aae02b76429cc72)) (.fork (.leaf 0x3c8cf05) (.leaf 0x3c84f053a7ce98)))) (.fork
      (.fork (.fork (.fork (.leaf 0xb3aece5) (.leaf 0xe813564d182920a3527488e0230c8b8))
      (.leaf 0xb3fece1)) (.fork (.leaf 0x6974d63) (.leaf 0x272e8bd90b6376cd1f275c99526388b8)))
      (.fork (.fork (.leaf 0x148d2aeca67) (.leaf 0xa31d0943824ddb2cec9d7)) (.fork (.leaf 0x920d079)
      (.leaf 0x376cd0e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3104c3d)
      (.leaf 0x1d6c3d7cedd)) (.leaf 0x59d5661)) (.fork (.leaf 0x40ccbfb) (.leaf 0x1bc66ea0d6d)))
      (.fork (.fork (.fork (.leaf 0xef925648d7) (.leaf 0x27562e70aec2ba0a4828a88e1))
      (.leaf 0x9cc27269c727123c8cae8)) (.fork (.leaf 0x15173ddcea1)
      (.leaf 0x2fdcba72e8ca4928ac914)))) (.fork (.fork (.fork (.fork (.leaf 0x86ae1a7)
      (.leaf 0x3a00d19343cb9d29248b9)) (.leaf 0x9d7e74b)) (.fork (.leaf 0x4884def)
      (.leaf 0x3dc8df4376c9d7))) (.fork (.fork (.leaf 0x3c94aed)
      (.leaf 0x1d6f3d80edd2cf0b1e2ac4a49)) (.fork (.leaf 0x1a4741c5033)
      (.leaf 0x4228c543148c502eb4a31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x466d197)
      (.leaf 0x7b28e0e3830df837c0dee37b0d19)) (.leaf 0x8bbe2d9)) (.fork (.leaf 0x6e04c07)
      (.leaf 0xae12a283dccf6037f8ddb2c709b4))) (.fork (.fork (.leaf 0x2053274c951) (.leaf 0x1753))
      (.fork (.leaf 0xae14f67) (.leaf
      (words [0x32239c8dd230c8bf, 0xc062eb4ae12b549, 0x560d1f3450c3930d, 0x3c68ea83a28e873,
      0xbae6eb1ba85dd977, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x166d0564099)
      (.leaf 0x4250f6b3a04c5c271c99826388d7)) (.leaf 0x51c946851794543a80a69)) (.fork
      (.leaf 0x970cddb) (.leaf 0x423ce873148aea))) (.fork (.fork (.leaf 0x699caed)
      (.leaf 0x64e993864d1932)) (.fork (.leaf 0x4e4d233) (.leaf 0x2b18aa82924a2a))))))

/-- A part of `db6_5`. -/
def db6_5_132 : Bank ℕ :=
  .fork db6_5_130 db6_5_131

/-- A part of `db6_5`. -/
def db6_5_133 : Bank ℕ :=
  .fork db6_5_129 db6_5_132

/-- A part of `db6_5`. -/
def db6_5_134 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x6fb57a5))
      (.leaf 0x18e5477518d)) (.fork (.leaf 0x1ecb2c6caad) (.leaf 0x921248291fa47c))) (.fork (.fork
      (.fork (.leaf 0x1aaf05840b9) (.leaf 0x3dccf563438b2026d48d6)) (.leaf 0x1c026a699325f28b29))
      (.fork (.leaf 0x379cdc9) (.leaf 0xf753454bac293c9b4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e3538b) (.leaf 0xd192e70b3b2aa4a4928ac8b8)) (.leaf 0x8c96301)) (.fork
      (.leaf 0x804cc67) (.leaf 0xadda71692250a7427d09641e0f223a04ddb370cc522cf8b3a))) (.fork (.fork
      (.leaf 0x976c9bd) (.leaf 0x1a4f)) (.fork (.leaf 0x11a540fcff7)
      (.leaf 0x18ec5df0d543534c4b2fb8bec))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x358cd5f)
      (.leaf 0x1d6c37d4d91)) (.leaf 0x5e3d77d)) (.fork (.leaf 0x11f7314cbc1)
      (.leaf 0x8bba2e43c0caca))) (.fork (.fork (.fork (.leaf 0x10b726ac8e7)
      (.leaf 0xc032fc0be62e9cb9c28ac914)) (.leaf 0xf743da8f603d58e81)) (.fork (.leaf 0x634cefb)
      (.leaf 0x6f190283588d58347cc34301cbf62e8cad42924a3528ac8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x25ba96e25b696d25b2) (.leaf 0x2cd8ae110b642c90a03a04df837d0de328d0a2a26f099026308e0))
      (.leaf 0xa30e8a5)) (.fork (.leaf 0x58c4dc5) (.leaf
      (words [0xac26a898b23808c8, 0xc322c809d727209, 0xd80f2637c4ddb314, 0x491b23004280f6a3,
      0xa0ca2827389c765d, 0x2])))) (.fork (.fork (.leaf 0x461ca59)
      (.leaf 0x15e04040ffd3aa4e993a1cbd92f18b1d297ca552938a2b25708bf)) (.fork (.leaf 0x6fe503f)
      (.leaf 0x3a1ca4f28d4a2a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b8cadf)
      (.leaf 0xddb31ccb9c)) (.leaf 0x51cd455)) (.fork (.leaf 0x2ce4b2f) (.leaf 0x6f797a6))) (.fork
      (.fork (.fork (.leaf 0xb1b26cc8b9) (.leaf 0x3a04e0f2e98b1c27588d6))
      (.leaf 0x9c7a5b6913a2e6373c996)) (.fork (.leaf 0x3dd4e87) (.leaf 0x3c24e8730d8c322eb4a31))))
      (.fork (.fork (.fork (.fork (.leaf 0x6945a4d) (.leaf 0x139f4cc5313)) (.leaf 0x2b9397d65bd))
      (.fork (.leaf 0xb3d4c7f) (.leaf 0xadea7298c98f22382cdf4376c9d7))) (.fork (.fork
      (.leaf 0xbbd2964a31) (.leaf 0x2477)) (.fork (.leaf 0x162d423d015)
      (.leaf 0x3ab8ea83a28e873478bd8293ca3528ac8e123748bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ddcf73) (.leaf 0xff82f00bbd2e98a2a)) (.leaf 0x6f3dbb1)) (.fork
      (.leaf 0x17bf31ecbe9) (.leaf 0x3d70df42c909bc))) (.fork (.fork (.leaf 0x17d7271c913)
      (.leaf 0x10943710c5c263011b)) (.fork (.leaf 0x96f4f19) (.leaf 0x3a1cd1f3438ba329248b8))))
      (.fork (.fork (.fork (.fork (.leaf 0x4034091)
      (.leaf 0x23068c00f593804b312baca4828d0a2a27208b9)) (.leaf 0x578947a4c491aa35c893b)) (.fork
      (.leaf 0x1c1f382cd6f) (.leaf 0x37e49bd))) (.fork (.fork (.leaf 0x166b2c9ca77)
      (.leaf 0x10aa42a10a6)) (.fork (.leaf 0x9d7d08d) (.leaf 0x10b64260a49))))))

/-- A part of `db6_5`. -/
def db6_5_135 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b7) (.leaf 0x5ead7a4))
      (.leaf 0x574d2fd)) (.fork (.leaf 0x96acadf) (.leaf 0x163047e098f))) (.fork (.fork (.fork
      (.leaf 0x248705840ff) (.leaf 0x425cf5c3a04e0c31e0ba627508e1)) (.leaf 0xaea2b80ad62b30a35))
      (.fork (.leaf 0x2b8737fcdd7) (.leaf 0x406d00a4000d4a2f8cbd82ee8bad2e88a3124648c9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x59f567b) (.leaf 0x3464b3b23848b8)) (.leaf 0x2b7991be455))
      (.fork (.leaf 0x25bd31c4c4b) (.leaf 0x3d54b1f))) (.fork (.fork (.leaf 0x2a1326f4997)
      (.leaf 0x14e7)) (.fork (.leaf 0x4045007)
      (.leaf 0x108c41e0ea93a28e873830e023454c352e9cb9c293ca3528ac8e123748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a68e983a58e94) (.leaf 0x2e749cb27048c2)) (.leaf 0x638d8dd))
      (.fork (.leaf 0x15dd301cbdd) (.leaf 0x7ba9ecc))) (.fork (.fork (.fork (.leaf 0x5234951)
      (.leaf 0x166647311c647091c046b91a84020e012f449bf)) (.leaf 0x9d6274e9d1273a423cc50)) (.fork
      (.leaf 0x1eeb3dccee7) (.leaf 0x107f3c68f0c3a1cd1f343cc5230f0acc)))) (.fork (.fork (.fork
      (.fork (.leaf 0xade6b73) (.leaf 0xe813460b3e2920a35274c92723848b8)) (.leaf 0xae46b7b)) (.fork
      (.leaf 0x193537d4d55) (.leaf 0x9cd272e9c425cc972a4558bf22f6376cdc231c4c603140c322e8c98a)))
      (.fork (.fork (.leaf 0x13932c94a5f) (.leaf 0x2cfc3824ddb31c09d7)) (.fork
      (.leaf 0x2443424d075) (.leaf 0x6f997a5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fecbf7) (.leaf 0x2ccca48)) (.leaf 0x203559755f9)) (.fork (.leaf 0x31ccbad)
      (.leaf 0x4d6933c))) (.fork (.fork (.fork (.leaf 0x380c9cb) (.leaf 0xf583d50f52))
      (.leaf 0x8be22ee8b922da3c0caca)) (.fork (.leaf 0x149b3becea1)
      (.leaf 0x6f01617423d07f41dce8d3a1cd4c30f4be42b30a732964a4f28d4a31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1ee47b89ee07b79edc) (.leaf 0xe0c382cb9d2924a2a)) (.leaf 0x2cd99d06733))
      (.fork (.leaf 0x37e4d1f) (.leaf 0x9d265aa37dcddb275c98a))) (.fork (.fork (.leaf 0x3ab4a75)
      (.leaf 0xadee8ae)) (.fork (.leaf 0x18fb422d027) (.leaf 0x4264e87347cbbd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x42b10aa42a10a6) (.leaf 0x3460d0f2e9ca4828d4a2a23848c2))
      (.leaf 0x9c5e2d9)) (.fork (.leaf 0x1a653154bfb)
      (.leaf 0xae5646c91510a742310783a1ce09376cdc3274098a))) (.fork (.fork (.leaf 0x1d79272493d)
      (.leaf 0x1479)) (.fork (.leaf 0xa84cf5d)
      (.leaf 0x1bc151d147247a51a4467918c40e500a301cae12b54a56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15bb028c099) (.leaf 0x3830df834649b5)) (.leaf 0x35b8d643568d503450a3b)) (.fork
      (.leaf 0x9194de7) (.leaf 0x9154e863788ddb315c98f))) (.fork (.fork (.leaf 0x68f4ac5)
      (.leaf 0x5e597945e4978e)) (.fork (.leaf 0xb3fd0b5) (.leaf 0x2f78bc02e748c2))))))

/-- A part of `db6_5`. -/
def db6_5_136 : Bank ℕ :=
  .fork db6_5_134 db6_5_135

/-- A part of `db6_5`. -/
def db6_5_137 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493f) (.leaf 0x19034255031))
      (.leaf 0x273d48a51f7)) (.fork (.leaf 0x8b9cacd) (.leaf 0xb3d2cf2b3c2cee))) (.fork (.fork
      (.fork (.leaf 0x3a40df) (.leaf 0x42590953dc8e8131e09d7)) (.leaf 0x1496523148251e0bd3)) (.fork
      (.leaf 0x2a0d37b4dcf) (.leaf 0xe803534d192924a3b28a891523088bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15165451512544150e) (.leaf 0xe003464ba62cec8b8)) (.leaf 0x9d3e47d)) (.fork
      (.leaf 0x8c7cc39) (.leaf 0x10a7423106e3a1cddb370cc543148c4b2eb48d6))) (.fork (.fork
      (.leaf 0x28a126cc991) (.leaf 0x14c9)) (.fork (.leaf 0x48fcff9) (.leaf 0xf233a84e97)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde3) (.leaf 0x3a04d192e98a3528a88e123088b8))
      (.leaf 0x6ea58df)) (.fork (.leaf 0x2f64bcf) (.leaf 0x2cf6a2f8f75))) (.fork (.fork (.fork
      (.leaf 0x4bcc91d) (.leaf 0xc062e9ca2b)) (.leaf 0x1aae6a91a9a6a41033)) (.fork
      (.leaf 0x6e7ceff) (.leaf 0x3a1cd1f301cba32924a35230c8b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d4e751) (.leaf 0x40c4de52fe4927)) (.leaf 0xa876a11)) (.fork (.leaf 0x17cf37dcd4d)
      (.leaf 0x9cfa7388c1a30059c5658544922041fd07741b4e01275c9cb27209bf))) (.fork (.fork
      (.leaf 0x12372cbca53) (.leaf 0x42a4e09376cd1931c09d7)) (.fork (.leaf 0x85c5099) (.leaf
      (words [0x1f2fc0bde2f68a73, 0x101e4068ffd3aa0d, 0x60103c40e102f40a, 0x4467919046391864,
      0x3044c092fa4be11a, 0x5751]))))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2eb4ba7) (.leaf 0xc392b34a2a)) (.leaf 0x577d5c1)) (.fork (.leaf 0xde131e4b9d)
      (.leaf 0x5d797544068be5))) (.fork (.fork (.fork (.leaf 0xc6126348c9) (.leaf 0x10b5))
      (.leaf 0x26b89a42668990235c8be)) (.fork (.leaf 0x3aace97) (.leaf 0xd6e3540d14)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6eedbb5) (.leaf 0x3d60ba72e74a4823588b8))
      (.leaf 0x28b19d16711)) (.fork (.leaf 0xf73383cd15) (.leaf 0x3c38ad9))) (.fork (.fork
      (.leaf 0x3564a3b) (.leaf 0xf6d)) (.fork (.leaf 0x17a1425d01f) (.leaf
      (words [0x602950a3523848b9, 0xb322ca0aee29d8a, 0xc64bd82f10bba2e7, 0xf4d6d1e941d4ff43,
      0x162])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x40f903c40e9038)
      (.leaf 0x3dccd5e2ceca4923848b8)) (.leaf 0x91162d9)) (.fork (.leaf 0x18fd3154bf1)
      (.leaf 0x3a1cd0f30d0ba62e70acc28a88dc))) (.fork (.fork (.leaf 0x1aa5272c929) (.leaf 0x1451))
      (.fork (.leaf 0x27473d7cf23) (.leaf 0x6ed98ec3c90f203a1cd573534c4630d4bec2ba8ad72478912))))
      (.fork (.fork (.fork (.fork (.leaf 0x13070304087) (.leaf 0x10743464c522b28a4928a88e0))
      (.leaf 0x164e539937e48589ad)) (.fork (.leaf 0x21bf3834d95)
      (.leaf 0x2b813d7ce87382ce03376cc4a3100a4928c498f))) (.fork (.fork (.leaf 0x6304ab1)
      (.leaf 0x51b146a5199464)) (.fork (.leaf 0xa86d0a1) (.leaf 0xc7f26ac8c2))))))

/-- A part of `db6_5`. -/
def db6_5_138 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29aca67) (.leaf 0x10ab268c8e0))
      (.leaf 0x20334e35325)) (.fork (.leaf 0xa2b4b25) (.leaf 0x130e4c112fa4bc0a5f))) (.fork (.fork
      (.fork (.leaf 0x2b7f053c131) (.leaf 0xe813834c78)) (.leaf 0x5e497885df97743534914)) (.fork
      (.leaf 0x382cdf7)
      (.leaf 0x4c2903e40e90204070ffd3a1cd683004be82f3ca722960a4e28c4915235c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x637d8dd) (.leaf 0x7b2966e5960d7e2f70bd82f04ba628a8947))
      (.leaf 0x9d265db)) (.fork (.leaf 0x31c4c5d) (.leaf 0x25f08c38e0b37d09d0))) (.fork (.fork
      (.leaf 0x2cd926d49a9) (.leaf 0x165b)) (.fork (.leaf 0x15bf407d015)
      (.leaf 0xe87347cd0e24508b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c24f07)
      (.leaf 0x7b29b8c68f1a3a63518d25d50f70365cd873010be62cf0abb)) (.leaf 0x703daa7)) (.fork
      (.leaf 0x5d9cbe9) (.leaf 0xb3bace442dcc78))) (.fork (.fork (.fork (.leaf 0x597c9b9)
      (.leaf 0xf73)) (.leaf 0x2e98b9c28a88c2)) (.fork (.leaf 0x23013d54f09) (.leaf
      (words [0xeb2b84ad524c08bf, 0xcd1430fcba62e8ca, 0x588d583538d4a347, 0x83a28e8035b0d683,
      0x773c80f183c58ea, 0x1178e5df97765dc1, 0x6ef9a4669]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x29b4091) (.leaf 0x97325ca91924626fdd0b1422106a40ecd6d34608e0))
      (.leaf 0xbda2f40bc62ef08c3)) (.fork (.leaf 0x6ebcd6d)
      (.leaf 0x10b742a901437d4de23460d0f2e749d426d8991))) (.fork (.fork (.leaf 0x15032ca4a6b)
      (.leaf 0xb322cc0b2e)) (.fork (.leaf 0x976d07f) (.leaf 0x4234d18)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3184c5d) (.leaf 0xd972b0ca34)) (.leaf 0x688d755)) (.fork
      (.leaf 0x42d4c7d) (.leaf 0x974a46a37b49b2))) (.fork (.fork (.fork (.leaf 0xf6b272c8dd)
      (.leaf 0x3140c322f04ba628a88c3)) (.leaf 0xb3c2b88a8828b83d9cb30)) (.fork
      (.leaf 0x162f3c9ceab) (.leaf 0x40a4e87347cbf72e98ba328d4a2b230c8bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x8c3e30d) (.leaf 0x378cd0f28d098e26288e0235c8c2)) (.leaf 0xade68a1)) (.fork
      (.leaf 0x4dd4ddb) (.leaf 0x28be9d78f773d48f093a1cddb30d09d7))) (.fork (.fork
      (.leaf 0x10012984a4f) (.leaf
      (words [0x31257093e235c8bf, 0xa77299ca5f2938a, 0xa84d0e2f4cbc72e7, 0xe3bf0efa3bc8ede3,
      0x3304c491c44000ff, 0x1]))) (.fork (.leaf 0x1a8542ad033) (.leaf 0x5329362370898e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x120a48212064811202)
      (.leaf 0x3d9cf5f3d54e093800dec3464ba62c94a34)) (.leaf 0x28c58c962e1)) (.fork
      (.leaf 0x1bbf311cc01) (.leaf 0x3824ddb275c98e))) (.fork (.fork (.leaf 0x8bdc9ad)
      (.leaf 0x955)) (.fork (.leaf 0xb3dcf73) (.leaf 0x3c24e872eb4acc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17cb053c0a3) (.leaf 0xadea8ae424cf773dc8e8131e08d6))
      (.leaf 0x6ea9a4263697723c08acb)) (.fork (.leaf 0x97d4e0d) (.leaf 0xe0a38209d5))) (.fork
      (.fork (.leaf 0x6ec4acf) (.leaf 0x6e49b906e39b8c)) (.fork (.leaf 0x52351bf)
      (.leaf 0x7bbdecb))))))

/-- A part of `db6_5`. -/
def db6_5_139 : Bank ℕ :=
  .fork db6_5_137 db6_5_138

/-- A part of `db6_5`. -/
def db6_5_140 : Bank ℕ :=
  .fork db6_5_136 db6_5_139

/-- A part of `db6_5`. -/
def db6_5_141 : Bank ℕ :=
  .fork db6_5_133 db6_5_140

/-- A part of `db6_5`. -/
def db6_5_142 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x1d6d48bd1cb))
      (.leaf 0x1783477d189)) (.fork (.leaf 0x1d6d2c94aa3) (.leaf 0x8c4a3108c3a30c))) (.fork (.fork
      (.fork (.leaf 0x1a4f03fc0b9) (.leaf 0x109c4250f743dccf563a04e0937b8c5c27589b926d09a2))
      (.leaf 0x6fc1a8864817b8)) (.fork (.leaf 0x9d54e03) (.leaf 0x70197ce3d78b28)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13364cd13324cc132e) (.leaf 0x10103fe4f673a00ba62920a2b23848d723088b8))
      (.leaf 0x2cfb8c9e2ff)) (.fork (.leaf 0x74e4c5b) (.leaf 0x10a73dccddb370cd18275c8dc))) (.fork
      (.fork (.leaf 0x96b498d) (.leaf 0xadb)) (.fork (.leaf 0x119140a4ff9)
      (.leaf 0x6959a54312cbfb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4d)
      (.leaf 0x1eca2ce4aad)) (.leaf 0x70057c9)) (.fork (.leaf 0x11d730e4bbf) (.leaf 0x5eb97a4)))
      (.fork (.fork (.fork (.leaf 0x109926348e7) (.leaf 0xd0e2e9cb9c23808c2))
      (.leaf 0x3820dfe37d0dea3464b9c)) (.fork (.leaf 0x5f04f59)
      (.leaf 0x10293a00d1f3010bf62e9cba32924a3528ac914230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9236489) (.leaf 0x10993a04de2343c8d7)) (.leaf 0xb3ee8c3)) (.fork (.leaf 0x56e4d4d)
      (.leaf 0xa2fa71f42a90a04258f5f3d60f2737c4ddb347c9d726a88e0))) (.fork (.fork (.leaf 0x2ccca4f)
      (.leaf 0x59d965857f95e040590103ff8ff43aa8ea93a1cbd92f1ca7729c8a4e)) (.fork
      (.leaf 0x1bd9426503b) (.leaf 0x8694b1c2c68ac72aecaa5293ca2b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b3cacd) (.leaf 0x35dcb9c)) (.leaf 0x58554ad)) (.fork
      (.leaf 0xb3dcb3d) (.leaf 0x6f017883c60adf))) (.fork (.fork (.fork (.leaf 0xaad25148b9)
      (.leaf 0x1ecb27449b5)) (.leaf 0x9c625b091222e0370c990)) (.fork (.leaf 0x108f3c8ce87)
      (.leaf 0xbdb2f14bc123848c3)))) (.fork (.fork (.fork (.fork (.leaf 0x653d949)
      (.leaf 0x3fe4e0337b4d192f68b9d)) (.leaf 0x2b7397565bd)) (.fork (.leaf 0xae14c73)
      (.leaf 0x97125bc8c7a2e48b610b7423108141e0f093a1cd19))) (.fork (.fork (.leaf 0x27249b5)
      (.leaf 0x1663)) (.fork (.leaf 0x161141c5013)
      (.leaf 0x6ef9ba841d507140f0e80347cd142e98ba324508bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3db0f6a3da0f66) (.leaf 0xe81295ca4828d4a2a)) (.leaf 0x6a95a93)) (.fork
      (.leaf 0x1795315cbe7) (.leaf 0x4250dc4317098c))) (.fork (.fork (.leaf 0x17a7265c915)
      (.leaf 0xefa3648ac225680e9)) (.fork (.leaf 0x24733d74f11)
      (.leaf 0xe873560d1f3148c382b88ade2b60a4928d491423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a94091) (.leaf 0xe813460ba62b30a3524a48b8)) (.leaf 0x57414684c011983580927)) (.fork
      (.leaf 0x1bf937b4d6f) (.leaf 0x382cddb275c98e))) (.fork (.fork (.leaf 0x162f2baca77)
      (.leaf 0xf6a3da0f66)) (.fork (.leaf 0x9cfd08f) (.leaf 0x3464d0f2e74a35))))))

/-- A part of `db6_5`. -/
def db6_5_143 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab) (.leaf 0x2b755f157a5))
      (.leaf 0x543539d)) (.fork (.leaf 0x24732ca4ad7) (.leaf 0x57e11c03620951))) (.fork (.fork
      (.fork (.leaf 0x44c0ff) (.leaf 0x425cf5c3a04e0c3808c782e989d426d88e1))
      (.leaf 0x866a0327b29d62)) (.fork (.leaf 0x2b7b37dcdd7) (.leaf
      (words [0x4928c493324a48c9, 0x4bd82ee8bad2e88a, 0x5a8d683580c012fe, 0xe407100a4000e803,
      0x2ee4bb1186460102, 0x15be56e14565151]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x163858d963458c9630) (.leaf 0xf673464b9c2cec8b8)) (.leaf 0x2a2f922e453)) (.fork
      (.leaf 0x25af3184c4b) (.leaf 0xa2dd09527509c727009b6263898c))) (.fork (.fork
      (.leaf 0x26ac997) (.leaf 0x22e3)) (.fork (.leaf 0x135b422cfff)
      (.leaf 0xe8b3a1cd1f3438ad624c891423748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a18e80) (.leaf 0x3a04ba62924a2a24dc91f24548c2)) (.leaf 0x1d6964c58b5)) (.fork
      (.leaf 0x15bf2fa4bdd) (.leaf 0x6ac9a9440c4bf8))) (.fork (.fork (.fork (.leaf 0x4eb49d5)
      (.leaf 0xb9d)) (.leaf 0x97ca5e8977a5d44204c48)) (.fork (.leaf 0x1d793da4edd)
      (.leaf 0x1a4947a4f193580d0f314cc4930f4c3924a48dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa896a23) (.leaf 0xe81343c9d2)) (.leaf 0xadf6b73)) (.fork (.leaf 0x63fcd59)
      (.leaf 0x3be0eda376cd1f2e749d726b098e230c8b8))) (.fork (.fork (.leaf 0x135b2baca5f)
      (.leaf 0xb3f2b94a8a509c3dcce0931909d726b09a2)) (.fork (.leaf 0x8c45071)
      (.leaf 0x6411902)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be5)
      (.leaf 0x108b2bbca48)) (.leaf 0x1bc158855db)) (.fork (.leaf 0xf113104bad)
      (.leaf 0x2bb8ad028ec8be))) (.fork (.fork (.fork (.leaf 0x376c9a3) (.leaf 0x423cf23))
      (.leaf 0x64899186439904)) (.fork (.leaf 0x13af3ddce97)
      (.leaf 0x695107f407901c35b0d583540d4e3528d1f2fa0a35)))) (.fork (.fork (.fork (.fork
      (.leaf 0x75e5d77) (.leaf 0x28b6a2b10953460990)) (.leaf 0x2a2d9d7e721)) (.fork
      (.leaf 0x109d3734d19) (.leaf 0xae5ab94adea5f396f631e8bc50b44258f733c08e0f3730ad52740994)))
      (.fork (.fork (.leaf 0xe092ce4a35) (.leaf 0xa8aaa0c4280c66)) (.fork (.leaf 0x18dd41b5027)
      (.leaf 0x40f4c00))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4255093)
      (.leaf 0x3464b3b28d49d4274c8b8)) (.leaf 0x9766309)) (.fork (.leaf 0x1a553124bf7)
      (.leaf 0x422ce87343cc342b308dc))) (.fork (.fork (.leaf 0x254493d) (.leaf 0x1195)) (.fork
      (.leaf 0xa2fcf71) (.leaf 0x1bb740f8c073008ad724dc932247c8e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c9046c091) (.leaf 0x2b90a8a0f763dd0f7034389d6)) (.leaf 0xc042fe8bf02f98a2b))
      (.fork (.leaf 0x8c7ce0f) (.leaf 0x25b891724488ba0f10373cc7c31e8c7831c8c5e315cc3f2e9c8c9)))
      (.fork (.fork (.leaf 0x650cb33) (.leaf 0x598165e5971658)) (.fork (.leaf 0xb37d0b7)
      (.leaf 0x1d6d2c9cac3))))))

/-- A part of `db6_5`. -/
def db6_5_144 : Bank ℕ :=
  .fork db6_5_142 db6_5_143

/-- A part of `db6_5`. -/
def db6_5_145 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930) (.leaf 0x190326a4927))
      (.leaf 0x47a51d5)) (.fork (.leaf 0x21bf2cecac7) (.leaf 0xa892a22a87aa1c))) (.fork (.fork
      (.fork (.leaf 0x1d8105840cb) (.leaf 0x2b7a4254f723a04e0c31e0c682e749d427489ae23848d623088b9))
      (.leaf 0x47211be46d11aa3fc8bbb)) (.fork (.leaf 0x28c5383cdc7)
      (.leaf 0x119640c4ff92ef0a562948a4f)))) (.fork (.fork (.fork (.fork (.leaf 0x530d4c1)
      (.leaf 0x1d6964b992c62d4deb35d4d58)) (.leaf 0x9cbe467)) (.fork (.leaf 0x8c04c37)
      (.leaf 0x429cddb370cba7275c8dc))) (.fork (.fork (.leaf 0x26ac98d) (.leaf 0x1a59)) (.fork
      (.leaf 0x12014254ff9)
      (.leaf 0x422d08141d4ea93a84e973a2cc5030d4bd82ee8ae1293ca3528ac8e123248bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x373cdcd) (.leaf 0x3dc8f5e3d50e813828a4827489cb))
      (.leaf 0x69558ed)) (.fork (.leaf 0x134b3104bc9) (.leaf 0x2ceaae0aa1aa2c8f5f))) (.fork (.fork
      (.fork (.leaf 0x48cc9c1) (.leaf 0x10b2376cdc424c8914235c8c2)) (.leaf 0x17de5f517ca5f0101f))
      (.fork (.leaf 0x6a6cf5d) (.leaf 0x40a4e80347cc072fd8ba62e8ca4928d4a2b230c8bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x27409cfa73c9cea738) (.leaf 0x3a04d0f29208e0))
      (.leaf 0xb3dea2d)) (.fork (.leaf 0x5e5cd4f)
      (.leaf 0x42a90a0426109641b906c41a8f6a3d80f5630d0b3a2bb0ad82b308b8))) (.fork (.fork
      (.leaf 0x4844a55) (.leaf 0xae4eb7a3824df9376c9d0)) (.fork (.leaf 0x7fad075)
      (.leaf 0xe862958a4f28d4a31239c8b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf4b39) (.leaf 0x108c4220e802bb0ae82920a2a)) (.leaf 0x54154fb)) (.fork
      (.leaf 0xdc3316cb9d) (.leaf 0x11c646a0bbf))) (.fork (.fork (.fork (.leaf 0x25248c9)
      (.leaf 0xe812c708d6)) (.leaf 0x9d725f4923232438249d4)) (.fork (.leaf 0x484ce91)
      (.leaf 0xff5347cc503100c392f00bbc2eb4a31)))) (.fork (.fork (.fork (.fork (.leaf 0x6addab1)
      (.leaf
      (words [0xd323808d723088b9, 0x8dd03718a4828a89, 0x8b4f613c90df7376, 0xcb3da8c4a2f96654,
      0x2cf]))) (.leaf 0x9cce715)) (.fork (.leaf 0xf5537c4d15)
      (.leaf 0x230c8ba22e442dd0a7427d08e41b8f083c10ddb3464c3426e09ac26388d6))) (.fork (.fork
      (.leaf 0x316ca2b) (.leaf 0x2a27)) (.fork (.leaf 0x178341dd021)
      (.leaf 0x108f3c40e873478c462e9cb9c293ca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x408501f) (.leaf 0x21ab)) (.leaf 0x760dd6f)) (.fork (.leaf 0x18ed311cbef)
      (.leaf 0x275642c8e803788ddb3720ba32bb0a4828c4a2a263898a23848d7))) (.fork (.fork
      (.leaf 0x1a6b262c927) (.leaf 0xa6d)) (.fork (.leaf 0x27393d64f23) (.leaf
      (words [0xce2924a2b2478912, 0xaec2ba8ae22b54a, 0xa1cd573534d1f2fb, 0x43c80f1a3c18f023,
      0x6388f2]))))) (.fork (.fork (.fork (.fork (.leaf 0x1223050c07b) (.leaf 0x3ddcd0e2ce88d6))
      (.leaf 0x58c94ca4d891fa370898b)) (.fork (.leaf 0x2053382cd89)
      (.leaf 0xb3b8e0c376cd19292098f))) (.fork (.fork (.leaf 0x5f04b21) (.leaf 0x134a4d21344))
      (.fork (.leaf 0xa315099) (.leaf 0x3dc8e0f28d09d2))))))

/-- A part of `db6_5`. -/
def db6_5_146 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x295ca55) (.leaf 0xb3d27548b8))
      (.leaf 0x1a454d05305)) (.fork (.leaf 0x274b2c9caef) (.leaf 0x40f90203a18a49))) (.fork (.fork
      (.fork (.leaf 0x28c1058411b) (.leaf 0xe813830c782e989d3)) (.leaf 0x4d693504d1933c)) (.fork
      (.leaf 0x2cfb383cde7) (.leaf 0x40e8c043008c002e8c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5f3d7cd) (.leaf 0x7b28f733d4cef2)) (.leaf 0x9236473)) (.fork (.leaf 0x9ce4c57)
      (.leaf 0xa310f743da8ddb370cc342e709d7))) (.fork (.fork (.leaf 0x2b85272499f) (.leaf 0x2459))
      (.fork (.leaf 0x540500b) (.leaf
      (words [0x2b24cc91423848bf, 0x8ba729c8a58293ca, 0x438c472f60bce2ee, 0x83a60e8b3a1cd1f3,
      0x4238ff83ab0ea])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bf8efc3be8ef8)
      (.leaf 0x4070be92e70914)) (.leaf 0x6efda57)) (.fork (.leaf 0x59dcbdf)
      (.leaf 0xae4ab74429cc70))) (.fork (.fork (.fork (.leaf 0x575c933) (.leaf 0xf5d274893c))
      (.leaf 0xb3e2ceeb392cda42ccc78)) (.fork (.leaf 0x8bdcf09) (.leaf
      (words [0xe22b5ca4924488dd, 0xcc4930d0bad2bb0a, 0xc98f043a1cd4d343, 0x863695ce46350823,
      0xbc26f01bb66eb9ba, 0x1bcc6f19]))))) (.fork (.fork (.fork (.fork (.leaf 0x24b40b9)
      (.leaf 0x1bc06ed9a5c696903f40f102f35bcd18)) (.leaf 0xb3decf3)) (.fork (.leaf 0x1a9537b4d61)
      (.leaf 0xae110aa3a04dec3788ddb2e70b3c2ce89d727289bf26a0996265098a))) (.fork (.fork
      (.leaf 0x534ca67) (.leaf 0x9ca27209c6)) (.fork (.leaf 0x25bd42a507f) (.leaf 0x31ccba6))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3154c53) (.leaf 0x1d6d599d603))
      (.leaf 0x638d781)) (.fork (.leaf 0x420cc4b) (.leaf 0x272296ea4528ba8dcd))) (.fork (.fork
      (.fork (.leaf 0x26b48dd) (.leaf 0x28a88b8)) (.leaf 0x2cd8adc2a08a280f57)) (.fork
      (.leaf 0x15f73bbcea9) (.leaf 0x3a00d583538d1f3124c072fdcba62e8ca35230c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x8b9e2e5) (.leaf 0x3a04d183438b9d28ac8b9)) (.leaf 0xa8768bd)) (.fork
      (.leaf 0x4bc4d51) (.leaf 0xa84a8be42a8e8137f8dec37889d727289c6))) (.fork (.fork
      (.leaf 0x3dd4b3d) (.leaf 0x13303bf0efa3454ac7297c95c235c8bf)) (.fork (.leaf 0x1a554205033)
      (.leaf 0x6e59b8c40e0c04))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x477d1dd)
      (.leaf 0x37d49c1)) (.leaf 0x28a58c262e1)) (.fork (.leaf 0x1ba930d4c07)
      (.leaf 0x275642c8e09376cdc82ce4a48263898a23848d7))) (.fork (.fork (.leaf 0x21bd275495f)
      (.leaf 0x1497)) (.fork (.leaf 0xb37cf57)
      (.leaf 0x1bc13c3ceac3aa0e8e3a28d58347cc063008ae12b54932239c8bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x176903a40a3) (.leaf 0x3dd0f723d58e813830c783190ba62c709d427489d026e09b4))
      (.leaf 0x57615ce57115ba3aa0a77)) (.fork (.leaf 0x976cdf5) (.leaf 0x37a89b7))) (.fork (.fork
      (.leaf 0x6e44ab1) (.leaf 0x6971a5a6959a54)) (.fork (.leaf 0x516d18d)
      (.leaf 0x1ecb3d54ef1))))))

/-- A part of `db6_5`. -/
def db6_5_147 : Bank ℕ :=
  .fork db6_5_145 db6_5_146

/-- A part of `db6_5`. -/
def db6_5_148 : Bank ℕ :=
  .fork db6_5_144 db6_5_147

/-- A part of `db6_5`. -/
def db6_5_149 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9) (.leaf 0x17a5375cd69))
      (.leaf 0x1a57479d197)) (.fork (.leaf 0x8074ab7) (.leaf 0x97b25ea979a5e4))) (.fork (.fork
      (.fork (.leaf 0x1bc904440c1) (.leaf 0xf733d58e8127589b5)) (.leaf 0x7061ab065217e03dc0b3f))
      (.fork (.leaf 0x28a537c4dc9) (.leaf 0x37e4ba629d0a70293ca2a23848c2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x145851594545149450) (.leaf 0x3be0ac32ac495c2568947235c8b8))
      (.leaf 0x96ae443)) (.fork (.leaf 0x3124c35) (.leaf 0xddb370c8b9))) (.fork (.fork
      (.leaf 0x9c44991) (.leaf 0x1791)) (.fork (.leaf 0x4704ff5)
      (.leaf 0x103a4080d6c3588d583540d4e3450a4928ac9322470918))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35e4d75) (.leaf 0x28af75b1d3d)) (.leaf 0x2b935f8d7b1)) (.fork
      (.leaf 0x48e4bbd) (.leaf 0x25ce97125ba96c0f17))) (.fork (.fork (.fork (.leaf 0x461c919)
      (.leaf 0x5e90dda2e9cb9c28ac8c2)) (.leaf 0x4ea93a04e5938c3ff4bc6)) (.fork (.leaf 0x63fcf27)
      (.leaf 0x103d3018c00)))) (.fork (.fork (.fork (.fork (.leaf 0x978e5e1)
      (.leaf 0x2cf642d90b23710ba629248e0)) (.leaf 0xadf6a15)) (.fork (.leaf 0x59dce0d) (.leaf
      (words [0xcc27289b826d88c3, 0xcdc4347cc5330d8a, 0x2a8f04382ce01376, 0xc9c7e7158c1a2fb4,
      0x2a0])))) (.fork (.fork (.leaf 0x11a92aa4a55) (.leaf 0xe0b37c0d1f)) (.fork (.leaf 0x705d039)
      (.leaf 0x40e101a2960a56293ca3528c48e723708b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c74b1b) (.leaf 0x24fc8c2)) (.leaf 0x523547b)) (.fork (.leaf 0xd552fb4b9d)
      (.leaf 0x70197ce3d78b27))) (.fork (.fork (.fork (.leaf 0xb3d27548bf)
      (.leaf 0x4234e8130c89d626d88d6)) (.leaf 0x272e971a45e8bd8de5)) (.fork (.leaf 0x4664e8d)
      (.leaf 0x3528d1f3450be92f90ba324508bf)))) (.fork (.fork (.fork (.fork (.leaf 0x6995a63)
      (.leaf 0x3ab0ea83a50e8d3438a74235c8b9)) (.leaf 0x97ce5d5)) (.fork (.leaf 0x35a4d0f)
      (.leaf 0x28ac9d16711))) (.fork (.fork (.leaf 0xbdf29cca31) (.leaf 0x160)) (.fork
      (.leaf 0x59dd013) (.leaf 0x3ab8d1e2f60bba2e70a73293ca2b23848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3ffcffd) (.leaf 0xb3dece6)) (.leaf 0x25cf6fddbc1)) (.fork
      (.leaf 0x5f7cbe9) (.leaf 0x108c3a00d182bb0ae82920a31))) (.fork (.fork (.leaf 0x636c91d)
      (.leaf 0xf5c37d0b2426f014f)) (.fork (.leaf 0x25f33dccf19)
      (.leaf 0xe87347cd0f2e98ba32924a3528ac8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x24407d)
      (.leaf 0xf553bf4e812e9cb212b108d6)) (.leaf 0x15ea520931a46c8949)) (.fork
      (.leaf 0x1d6f37dcd75) (.leaf 0x3dc8e87383ca3b28ac8bf))) (.fork (.fork (.leaf 0x5dc4acb)
      (.leaf 0x11d847591d4)) (.fork (.leaf 0xa285095) (.leaf 0x422107e41d106a34608e0))))))

/-- A part of `db6_5`. -/
def db6_5_150 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x272c9c9) (.leaf 0x103b35bcd18))
      (.leaf 0x596538b)) (.fork (.leaf 0x25db2ca4ae1) (.leaf 0x599922e37d89bf))) (.fork (.fork
      (.fork (.leaf 0x25e90564109) (.leaf 0xe813834ba726d48d6)) (.leaf 0x3158c4c3108c382e748c8))
      (.fork (.leaf 0x2b95383cddb) (.leaf 0xe873534a4928a891423088b8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x178c5e297885e19784) (.leaf 0x2cec8b8)) (.leaf 0x2b939236455)) (.fork
      (.leaf 0x9794c4b) (.leaf 0xae310b642d0f743dc0f69382cdf437c0ddb370c9d7))) (.fork (.fork
      (.leaf 0x2a1d271c999) (.leaf 0x25c7)) (.fork (.leaf 0x146740bd007)
      (.leaf 0x18f463c978c5e2908140f1032311cc062e9cba328ac914))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3ab8eac3aa8ea8) (.leaf 0xd4a3460d0f2e9cb9c28ac91423088b8)) (.leaf 0x63fd8e3))
      (.fork (.leaf 0x5814bdf) (.leaf 0x248e921247a91c1077))) (.fork (.fork (.fork
      (.leaf 0x53dc9b9) (.leaf 0x3804df7)) (.leaf 0xa3028b6a2b28a24264c5a)) (.fork
      (.leaf 0x21a53d74ef9) (.leaf 0xf213c0ce9f)))) (.fork (.fork (.fork (.fork (.leaf 0xae4eb91)
      (.leaf 0xe813460a4828d493224a08b8)) (.leaf 0xb3becd9)) (.fork (.leaf 0x6924d63)
      (.leaf 0x2a1ca2cd0b442a8e81))) (.fork (.fork (.leaf 0x5184a6b)
      (.leaf 0x423108a4220e872bb0ae8293ca31)) (.fork (.leaf 0x245542a5079) (.leaf 0x8141ecb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x301cc05) (.leaf 0x10293564d18))
      (.leaf 0x25e759bd61f)) (.fork (.leaf 0x402cbd3) (.leaf 0x18fe63d18ea6380d55))) (.fork (.fork
      (.fork (.leaf 0x3ab48dd) (.leaf 0xbde2f68bd8)) (.leaf 0x919a45c914a4483c3cada)) (.fork
      (.leaf 0x536cea3) (.leaf 0x69298ec5e3961756f95b84ba8f0c3aacd1f2e8cad02b30a3524c88bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x204c812a048811a044) (.leaf 0x3d50e0c37c4b9d28ac8b8))
      (.leaf 0x9d1e739)) (.fork (.leaf 0x46a4d75)
      (.leaf 0xae12b7a42d10963dd0f603d78f563d50e86376cc7831909d726388dc))) (.fork (.fork
      (.leaf 0x3bf4ac5) (.leaf 0x5261330364095c)) (.fork (.leaf 0x40e502f) (.leaf 0x3a1cd1f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x42dd0b5) (.leaf 0xb3b28d48b8)) (.leaf 0x9d06309))
      (.fork (.leaf 0x1a8531ccbfb) (.leaf 0x3824ddb319c9d726d08d7))) (.fork (.fork
      (.leaf 0x1ed526f4945) (.leaf 0x94b)) (.fork (.leaf 0xa8b4f77)
      (.leaf 0x3c64ea83a28e873450bad2b848dd)))) (.fork (.fork (.fork (.fork (.leaf 0x160b03cc099)
      (.leaf 0xf743d60f563d48d0e2ce8b2027589d2)) (.leaf 0x468919846391843a30a55)) (.fork
      (.leaf 0x91f4e01) (.leaf 0x9c527104264f272eb4aea))) (.fork (.fork (.leaf 0x6944ad9)
      (.leaf 0x63598d463498d0)) (.fork (.leaf 0x4c551a9) (.leaf 0xa762960a35))))))

/-- A part of `db6_5`. -/
def db6_5_151 : Bank ℕ :=
  .fork db6_5_149 db6_5_150

/-- A part of `db6_5`. -/
def db6_5_152 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264498b) (.leaf 0x190326ac91f))
      (.leaf 0x48fd221)) (.fork (.leaf 0x23132c9cad1) (.leaf 0x51492ea3528915))) (.fork (.fork
      (.fork (.leaf 0x215d04240e9) (.leaf 0xf663a04e0c37c0ba6274c8e0))
      (.leaf 0x63498c862f98b44098bef)) (.fork (.leaf 0x2a1b37e4dd1)
      (.leaf 0x57715d6469119e40fcd56301cbef2e88a31247c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15d457495d057395cc) (.leaf 0x103c40c8ba72e70a2b24d093023808c2))
      (.leaf 0x28a591b6445)) (.fork (.leaf 0x245531c4c3d) (.leaf 0x10a73c20e87376cdc330d49d7)))
      (.fork (.fork (.leaf 0x28b326fc991) (.leaf 0x2441)) (.fork (.leaf 0x12f34094fff)
      (.leaf 0x108b41d4f213a5ce8c30d4bd82ee8b9c2b84a54293ca3528ac8e123248bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37c4def) (.leaf 0x3724d182e7098c)) (.leaf 0x6f0d8ed)) (.fork
      (.leaf 0x522cbd3) (.leaf 0x54494f4401cbd0))) (.fork (.fork (.fork (.leaf 0x4cd495d)
      (.leaf 0x3438b9d23808c2)) (.leaf 0x814a04880fa034)) (.fork (.leaf 0x6fe4f55)
      (.leaf 0xe803564d1f314cc393018bfa2fd8be62e98ba32924a3528ac8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x28bca2ea8b8a2da8b4)
      (.leaf 0x1c1c7059c127021bfe6fe0e0b35bcd4d3460b3c29249d227408e123588b8)) (.leaf 0xa8bea13))
      (.fork (.leaf 0x18b935e4d57) (.leaf 0x230c41b906a3804c5331009c8))) (.fork (.fork
      (.leaf 0x299ca5d) (.leaf 0x275a9d5a7269c7108a3dccf273a00d18)) (.fork (.leaf 0x22e14255071)
      (.leaf 0x15dc57595c857195be56e119c46351804048ff83fd0e8629aca60293c8e1)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f1cbc5) (.leaf 0xaee2b408b9)) (.leaf 0x577d5cb)) (.fork
      (.leaf 0xe952f14ba7) (.leaf 0x6e59b8c40e0c03))) (.fork (.fork (.fork (.leaf 0x26cc8c3)
      (.leaf 0x1011)) (.leaf 0x3780dd63730dc2343ca34)) (.fork (.leaf 0x13353bfce99)
      (.leaf 0x3a1cba628c4914230c8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x6f8dbdd)
      (.leaf 0x2920a3528a88b9)) (.leaf 0x28c59d76717)) (.fork (.leaf 0x10253554d19)
      (.leaf 0x274a9d227273dccf223c14e0f376caec2b609d7))) (.fork (.fork (.leaf 0xd932b1ca3b)
      (.leaf 0x1c0d)) (.fork (.leaf 0x5f0501d)
      (.leaf 0x167259c1668599950c54295025400a6a2954a4f28e88b9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x41c506b)
      (.leaf 0x4e30f743dccf563ab0ea83a88e983a38e8a3800d182c94a4827509b623848b8)) (.leaf 0x91ce30f))
      (.fork (.leaf 0x192331ecbef) (.leaf 0x28c596c25ac96aa48c91223248b80e093720dc42750990)))
      (.fork (.fork (.leaf 0x6f04933) (.leaf 0x118b)) (.fork (.leaf 0x275b3dccf23)
      (.leaf 0x3c9cf063c08e873118c3c2e74aea2b408c2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x137f04e4087) (.leaf 0xadcaa0a3d58b1a)) (.leaf 0x166253e939248a89c1)) (.fork
      (.leaf 0x8bd4ddb) (.leaf 0xddb346498f))) (.fork (.fork (.leaf 0x638cad5)
      (.leaf 0x53914e253794dc)) (.fork (.leaf 0xaddd0ab) (.leaf 0x245c8b8))))))

/-- A part of `db6_5`. -/
def db6_5_153 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a94aa3) (.leaf 0x263c8d6))
      (.leaf 0x27454e4d35b)) (.fork (.leaf 0xa874b2f) (.leaf 0x57395c43aa0a77))) (.fork (.fork
      (.fork (.leaf 0x564145) (.leaf 0x4260dc52e70990)) (.leaf 0x63f18f263a18de355c920)) (.fork
      (.leaf 0x10073a7ce81) (.leaf 0x12ea2f8cbcf2e74915)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63f58fb) (.leaf 0x1ecb59d96584e30e003620bd82f04ba628a88c2)) (.leaf 0x28a997565b1))
      (.fork (.leaf 0xa2f4c61) (.leaf 0x96f4e0a376cdc331489d7))) (.fork (.fork
      (.leaf 0x2ceb27049ad) (.leaf 0x2469)) (.fork (.leaf 0x15c940a5017) (.leaf
      (words [0x2b24a08e123748bf, 0xcb9c2b58a4f28d4a, 0xaa0e873564c352e9, 0x541c4f193c40f063,
      0x108b420507])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c6cf19)
      (.leaf 0x4228c543148c502e98a2a)) (.leaf 0x692da47)) (.fork (.leaf 0x177130d4be9)
      (.leaf 0x4080d502fa0918))) (.fork (.fork (.leaf 0x59f49d7) (.leaf 0xff43a30bbc295007b))
      (.fork (.leaf 0x231d3da4f09) (.leaf 0xe87347cc3d2e9cba32b60a4928d48b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f54091) (.leaf 0x42c103b355cd183438be52e98acc28d4a2a24a48e0))
      (.leaf 0x3ab8ea43a68e9034508d7)) (.fork (.leaf 0x6f14d6d) (.leaf 0x376cd1f275c98e))) (.fork
      (.fork (.leaf 0x574ca77) (.leaf 0xc7231c0c6e)) (.fork (.leaf 0x2715425508b)
      (.leaf 0xb2126d48b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ccc6f)
      (.leaf 0x7b29d83)) (.leaf 0x695578b)) (.fork (.leaf 0x11852fa4bc1) (.leaf 0x9d4231838049c8)))
      (.fork (.fork (.fork (.leaf 0x40548e7) (.leaf 0x3d50e0c3438b9d23808c2))
      (.leaf 0xb3fab96a8ba8c63dc4b3e)) (.fork (.leaf 0x16733daceaf)
      (.leaf 0x3588d5828d493324508bf)))) (.fork (.fork (.fork (.fork (.leaf 0x9116443)
      (.leaf 0x3a04de2343c9ae235c8b9)) (.leaf 0xae368bd)) (.fork (.leaf 0x5154d4d)
      (.leaf 0x274a3d7cf093788ddb275c98b23808d7))) (.fork (.fork (.leaf 0x40f4a4f)
      (.leaf 0xa5d29608bf)) (.fork (.leaf 0x1ba941c5039)
      (.leaf 0x10783c68f103c18b9c2ba8ae828d08c8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12464911242490123e) (.leaf 0x3d54ee12cec9c9256093a23588b8)) (.leaf 0x8bde2f1))
      (.fork (.leaf 0x1bcb315cc07) (.leaf
      (words [0xb4263898a23848dc, 0x4ba62b609d7271c9, 0xa00dfe376cd18319, 0x642dd0a73dccf593,
      0xb3feb73a8468b])))) (.fork (.fork (.leaf 0x8c7c9d7) (.leaf 0x175d)) (.fork (.leaf 0x3ddcf59)
      (.leaf 0x6f04f0f3aa0e8a3560d1f3018c022b84ad524c88e723748bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18d903cc0af) (.leaf 0x3dd0f723d58e8137b8b3a2c949d6))
      (.leaf 0x6ee9a5263a97823c48ad7)) (.fork (.leaf 0x9c64dc7) (.leaf 0x101d24508e023088b8)))
      (.fork (.fork (.leaf 0x6f34aed) (.leaf 0x7051c127041c0e)) (.fork (.leaf 0x545d247)
      (.leaf 0x1d6d3804d75))))))

/-- A part of `db6_5`. -/
def db6_5_154 : Bank ℕ :=
  .fork db6_5_152 db6_5_153

/-- A part of `db6_5`. -/
def db6_5_155 : Bank ℕ :=
  .fork db6_5_151 db6_5_154

/-- A part of `db6_5`. -/
def db6_5_156 : Bank ℕ :=
  .fork db6_5_148 db6_5_155

/-- A part of `db6_5`. -/
def db6_5_157 : Bank ℕ :=
  .fork db6_5_141 db6_5_156

/-- A part of `db6_5`. -/
def db6_5_158 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x1d6d3d9cef9))
      (.leaf 0x4675189)) (.fork (.leaf 0x755caa5) (.leaf 0x8baa2e88b9a2e4))) (.fork (.fork (.fork
      (.leaf 0x1a27035c0b9) (.leaf 0x42610964250f723a04c78)) (.leaf 0x6f49a6a640979a)) (.fork
      (.leaf 0x9d04def) (.leaf 0x10313580bf92f70bd82f04bad28c4929)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c65315) (.leaf 0xe003464ba72ceca4923848b8)) (.leaf 0x2cff8c8e2f7)) (.fork
      (.leaf 0x7044c03) (.leaf 0x2b7a3d78df5373cd0f))) (.fork (.fork (.leaf 0x91f49c7)
      (.leaf 0x1e79)) (.fork (.leaf 0x1187407cff9) (.leaf 0xf263c60f0e3c20f063c10d0f))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3540d4e3530d4a) (.leaf 0xd952b14a34)) (.leaf 0x6f2d793))
      (.fork (.leaf 0x470cbc1) (.leaf 0x121647e0e8f))) (.fork (.fork (.fork (.leaf 0x42248e1)
      (.leaf 0x10a93d50d0e31c0ba727509a126548d6)) (.leaf 0xb3a2cc0b262c70a49)) (.fork
      (.leaf 0x5e3cf23) (.leaf 0x6f1577f585d19e2b84a562948919)))) (.fork (.fork (.fork (.fork
      (.leaf 0x921647f) (.leaf 0x10b74250de231a0c5e29248e0)) (.leaf 0xb3868a9)) (.fork
      (.leaf 0x5414dff) (.leaf 0xf5f376c9d7263898b23808d7))) (.fork (.fork (.leaf 0x424ca49) (.leaf
      (words [0xb4257093e235c8bf, 0x8b1c297ca4e28ac9, 0x600d763454bc72c7, 0xe3a64e873650d8a3,
      0xffe3bf0ef23ba0ed, 0x13304c48]))) (.fork (.leaf 0x1bc5420503f)
      (.leaf 0x21b18685a3c6350f563becee83648c042f98ba32cf0abb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b1cac3) (.leaf 0x1097263c8e0)) (.leaf 0x572d45b)) (.fork
      (.leaf 0xb364b21) (.leaf 0x1bba69498ea5e08ad5))) (.fork (.fork (.fork (.leaf 0x24ac8bf)
      (.leaf 0x2a283dccf563a04dc427588d6)) (.leaf 0x6f31bc26ee1bae35ac934)) (.fork
      (.leaf 0x10793c44e87) (.leaf
      (words [0x3124548d723248bf, 0xcbef2ee8ba22924a, 0xa1cd613558d0e301, 0x451612f046310293,
      0x15c]))))) (.fork (.fork (.fork (.fork (.leaf 0x1944650994064f993c)
      (.leaf 0xf7237b4d192e749d2)) (.leaf 0x972e5bd)) (.fork (.leaf 0x31e4c6f)
      (.leaf 0xa8527268ba10a7420906e3c98f243c80f0437dcddb3158c34))) (.fork (.fork
      (.leaf 0x2cfb275c9af) (.leaf 0xf63)) (.fork (.leaf 0x5785013)
      (.leaf 0xe8735a0d1f3450ba7293ca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d88f603d78f5c) (.leaf 0x41c4f0430d0a48)) (.leaf 0x699da53)) (.fork
      (.leaf 0x1793314cbe5) (.leaf 0x41d0f0c30f0ad4))) (.fork (.fork (.leaf 0x5e34919)
      (.leaf 0xedc35d0aa424f00cb)) (.fork (.leaf 0x246b3d4cf0d) (.leaf
      (words [0xa32924a3528ac8bf, 0xcc33301cbf62f88b, 0x1c4d623540d1f315, 0xc63f98fc63817704,
      0x6f39bc]))))) (.fork (.fork (.fork (.fork (.leaf 0x3774131)
      (.leaf 0x25cc9729a57640d0b7420902f)) (.leaf 0x571945e4bd918e355891d)) (.fork
      (.leaf 0x1be93764d6b) (.leaf 0x9d58d19343cba32ba0a3528c48e123708be))) (.fork (.fork
      (.leaf 0x161f2b7ca71) (.leaf 0xef23bc0eee)) (.fork (.leaf 0x273742dd08b)
      (.leaf 0x108f3c8ce80))))))

/-- A part of `db6_5`. -/
def db6_5_159 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8) (.leaf 0x2a2b5f8d7a4))
      (.leaf 0x53ed399)) (.fork (.leaf 0x246b2c6cad5) (.leaf 0x15e046a093f))) (.fork (.fork (.fork
      (.leaf 0x2303050c0f3) (.leaf 0xe81383c9d2)) (.leaf 0x21708021ea074e0c5f)) (.fork
      (.leaf 0x2b7937c4dd9) (.leaf 0xe872e98a4928eca2a24508e123088bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x588561f) (.leaf 0x1bfe5f18f553804dea2cc49c626e48e0235c8b8))
      (.leaf 0x2a1191be451)) (.fork (.leaf 0x9224c3d)
      (.leaf 0x10a73dc8e87382cddb370cc342e9ca49266098e))) (.fork (.fork (.leaf 0x28c3275c991)
      (.leaf 0x190f)) (.fork (.leaf 0x4cc4ffd) (.leaf 0x3abce8c3a1cc4730fcbd9293ca3a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x383ce09) (.leaf 0x3c80f023a84e803438ba629a48d7))
      (.leaf 0x703d93d)) (.fork (.leaf 0x53ecbcf) (.leaf 0x5f597cc4084be2))) (.fork (.fork (.fork
      (.leaf 0x4e749c7) (.leaf 0x95d)) (.leaf 0x248691f247291a1079)) (.fork (.leaf 0x1d693d64edd)
      (.leaf 0xbf72e9cba32924a2b24a88c3)))) (.fork (.fork (.fork (.fork (.leaf 0xa856a13)
      (.leaf 0xe81343ca49)) (.leaf 0xb3c6b85)) (.fork (.leaf 0x63b4d57) (.leaf 0x10b64260a4e)))
      (.fork (.fork (.leaf 0x13372b1ca5f) (.leaf 0xae5ab903dc8f7038289d2)) (.fork
      (.leaf 0x22fd42d5071) (.leaf 0x3a60a6a2960a5628d48d7)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f94be3) (.leaf 0xf5937b4d0e)) (.leaf 0x1a6758bd5d1)) (.fork
      (.leaf 0xf0330ccba7) (.leaf 0x8699d6e))) (.fork (.fork (.fork (.leaf 0x371c98f)
      (.leaf 0x423108241e106e)) (.leaf 0x14e653714d25320ea3)) (.fork (.leaf 0x139f3d9ce95)
      (.leaf 0x10753a1cd1f30d0acc)))) (.fork (.fork (.fork (.fork (.leaf 0x1d687599d647589d60)
      (.leaf 0x2e74a4928a88b9)) (.leaf 0x2a0d9ce6723)) (.fork (.leaf 0x1093370cd19)
      (.leaf 0xadc909c3dc8f553820df43478d142ce8b2e2ca0b1a26508b8))) (.fork (.fork
      (.leaf 0xdf12c74a3b) (.leaf 0xf5837c0dec37a8b20)) (.fork (.leaf 0x62cd025)
      (.leaf 0x3a1cd1f293ca31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x423508b)
      (.leaf 0xd19343cb3b28d48b8)) (.leaf 0x97362f7)) (.fork (.leaf 0x1a4b30f4bfb)
      (.leaf 0x2a2b8c7a2e4427d08b3dcce873464d0f23988dc))) (.fork (.fork (.leaf 0x1c13272c937)
      (.leaf 0x92d)) (.fork (.leaf 0xa2c4f61) (.leaf
      (words [0x3224a08dc23248bf, 0x4aea2924a2b24dc9, 0x47cc40301cba72e7, 0xc3c80f023a1cd613,
      0x5e2177e571118]))))) (.fork (.fork (.fork (.fork (.leaf 0x14910384091)
      (.leaf 0x2b90a8a0f583d58e813808df82ce8b20)) (.leaf 0x24d892c248891823708b9)) (.fork
      (.leaf 0x8c6ce03) (.leaf 0x27563dc8e87376c98f))) (.fork (.fork (.leaf 0x1915)
      (.leaf 0x1610583960c)) (.fork (.leaf 0xb3650b3) (.leaf 0x3dd0f723da8dec2cf8b3a28ac8b8))))))

/-- A part of `db6_5`. -/
def db6_5_160 : Bank ℕ :=
  .fork db6_5_158 db6_5_159

/-- A part of `db6_5`. -/
def db6_5_161 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c) (.leaf 0x190226ac929))
      (.leaf 0x1ecd48951b7)) (.fork (.leaf 0x21af2cbcac1) (.leaf 0xa2f28baa2e28b6))) (.fork (.fork
      (.fork (.leaf 0x1d3b046c0cb) (.leaf 0x10953dc8e8131e09d723808d6))
      (.leaf 0xefa3bc0ee63b70ba7)) (.fork (.leaf 0x28bf3824dc5)
      (.leaf 0xe813464ba628d4a2a272c8e123088bf)))) (.fork (.fork (.fork (.fork (.leaf 0x52954a3)
      (.leaf 0x3becac5)) (.leaf 0x9c8e453)) (.fork (.leaf 0x22f131c4c35)
      (.leaf 0x3c18e87343cc5230d0aea2b308dc))) (.fork (.fork (.leaf 0x9d5c9d5) (.leaf 0x1351))
      (.fork (.leaf 0x11f5423cff7) (.leaf 0x4e5523048b8b282974a59))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x371cdc5) (.leaf 0x24d8918235c8b9)) (.leaf 0x686d8b3)) (.fork
      (.leaf 0x4c8cbc9) (.leaf 0xadcaa0a3d64b1a))) (.fork (.fork (.fork (.leaf 0x48849b3)
      (.leaf 0x3438ba7)) (.leaf 0x59e166e599165a4054bd8)) (.fork (.leaf 0x6954f1b)
      (.leaf 0x6edd78d57715d6469119e2b84a35244c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9c8e71f) (.leaf 0xa4828d08d6230c8b8)) (.leaf 0xb3bea1d)) (.fork (.leaf 0x5e04d51)
      (.leaf 0x10a0423d08a3dc8f6a37c0ddb31489d723088bf))) (.fork (.fork (.leaf 0x11f72baca59)
      (.leaf 0x28b842c8f693788b3c2ca0b1e29249a2267899123848d7)) (.fork (.leaf 0x7a3507f)
      (.leaf 0xff43a88bbc29c8a702950a52)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cccb2f) (.leaf 0x2ac4a2a)) (.leaf 0x53754cb)) (.fork (.leaf 0x30dcba3)
      (.leaf 0x3658d783478b9d))) (.fork (.fork (.fork (.leaf 0xc0124c48c3)
      (.leaf 0x3a04ba62e708d6)) (.leaf 0x9d425e8920231838049c8)) (.fork (.leaf 0x11f73c9ce8d)
      (.leaf 0x3aa8e87347cc392f44ba628c4914230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1aac6aa9aa86a99aa4)
      (.leaf 0x275c9d5a5da8c78f773d60f523a04e0c3820df42c80aec2b38a2b274c9bd)) (.leaf 0x9ca6715))
      (.fork (.leaf 0x3744d15) (.leaf 0x9d227298c990a74230f093c10e8737dcddb275c8dc))) (.fork (.fork
      (.leaf 0xc3d2b54a2b) (.leaf 0x2487)) (.fork (.leaf 0x177541c5021)
      (.leaf 0x420ce873478c492f68bd82ee8b9c293ca2b23848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x407501b) (.leaf 0x1ed1)) (.leaf 0x86fdd87)) (.fork (.leaf 0x18e93104bf1)
      (.leaf 0x10943824ddb28e89d7))) (.fork (.fork (.leaf 0x690c927) (.leaf 0x9b)) (.fork
      (.leaf 0x9cdcf25) (.leaf
      (words [0x4928ac93023748bf, 0xcaec2ba8ae22b60a, 0x560d1f343cbad2e8, 0x83a1cd6e35b0d623,
      0x17885df908]))))) (.fork (.fork (.fork (.fork (.leaf 0x11fb046c07b)
      (.leaf 0x3ddcf6b2cec9d427489c7)) (.leaf 0x58594ae4d191de)) (.fork (.leaf 0x203537b4d89)
      (.leaf 0x3d70df92b84ad7))) (.fork (.fork (.leaf 0x5e3caef) (.leaf 0x4c3930c4c29308)) (.fork
      (.leaf 0xa2fd095) (.leaf 0x2b3ca34))))))

/-- A part of `db6_5`. -/
def db6_5_162 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf 0xbe524648c2))
      (.leaf 0x18f34d4d2f9)) (.fork (.leaf 0x27392c84aeb) (.leaf 0x3018be82eb0a2b))) (.fork (.fork
      (.fork (.leaf 0x4ec11d) (.leaf 0x10973a04c78)) (.leaf 0x422107e41d106a347c8e0)) (.fork
      (.leaf 0x2cf53804de7) (.leaf 0x118c2fdcbbb2e9ca56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ed57af) (.leaf 0xe0b3804df52e70b392c70a4928d0a2a275c9b524f88b8)) (.leaf 0x920e473))
      (.fork (.leaf 0x272931c4c53) (.leaf 0xf7437b0ddb370cc342e709d7))) (.fork (.fork
      (.leaf 0x2b7d26f499f) (.leaf 0x1a81)) (.fork (.leaf 0x14c3422d009)
      (.leaf 0x3aa4e87347cd0e30d491423748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ba4ee5) (.leaf 0x3560a3524548b8)) (.leaf 0x6ea5a47)) (.fork (.leaf 0x5964bdf)
      (.leaf 0x28bea281097))) (.fork (.fork (.fork (.leaf 0x56fc919) (.leaf 0x23808b9))
      (.leaf 0xae5ab8cae0ab7842a4c74)) (.fork (.leaf 0x8b7cf09)
      (.leaf 0x3c3cea83a28e873450bad2b5c8dd)))) (.fork (.fork (.fork (.fork (.leaf 0xb3d6cef)
      (.leaf 0xe813564d182e98a4828d48b8)) (.leaf 0xb3dece9)) (.fork (.leaf 0x1a83376cd63)
      (.leaf 0x42d8e81376cd1f275c98e23848b8))) (.fork (.fork (.leaf 0x14a52b34a69)
      (.leaf 0x952254094e)) (.fork (.leaf 0x25ad4255081) (.leaf 0x3bccba6)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x312cc49) (.leaf 0xbc12954a2a)) (.leaf 0x59bd665)) (.fork
      (.leaf 0x41bcc37) (.leaf 0x27108b60dc7))) (.fork (.fork (.fork (.leaf 0x3c848d7)
      (.leaf 0x6fd97be)) (.leaf 0x9cc27269c727123c9cae8)) (.fork (.leaf 0x5744eab)
      (.leaf 0xf263c88e803454ba6)))) (.fork (.fork (.fork (.fork (.leaf 0x86d61b1)
      (.leaf 0x3a00d192e74a49)) (.leaf 0xa84e8b3)) (.fork (.leaf 0x48fce0b) (.leaf 0xdf4376c9d7)))
      (.fork (.fork (.leaf 0x3d5cb21) (.leaf 0x21ba3d7cefb3624d7f2ce89d2)) (.fork
      (.leaf 0x1a55420502f) (.leaf 0x108b41c0d1f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11c447091c046f91bc) (.leaf 0x2cec8e0230c8b8)) (.leaf 0x8bfe2d9)) (.fork
      (.leaf 0x1bad30d4c03) (.leaf 0x3824ddb275c9b4))) (.fork (.fork (.leaf 0x21a726fc95b)
      (.leaf 0xeb)) (.fork (.leaf 0xae54f75) (.leaf 0x63f98fa315cbee24748c3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x30c0a5) (.leaf 0xa892a22427100a4000e813838e0c31e0c642e98b25271c8e0))
      (.leaf 0x57615ce57115ba3aa0a73)) (.fork (.leaf 0x973cde5) (.leaf 0x3538d4a347cbe92e8c914)))
      (.fork (.fork (.leaf 0x6a84b29) (.leaf 0x68d1a3268b9a2c)) (.fork (.leaf 0x4e7523d)
      (.leaf 0xaa924f48b8))))))

/-- A part of `db6_5`. -/
def db6_5_163 : Bank ℕ :=
  .fork db6_5_161 db6_5_162

/-- A part of `db6_5`. -/
def db6_5_164 : Bank ℕ :=
  .fork db6_5_160 db6_5_163

/-- A part of `db6_5`. -/
def db6_5_165 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0x17a42684933))
      (.leaf 0x18fb47dd193)) (.fork (.leaf 0x1ee52cccab1) (.leaf 0x97125c296fa5bc))) (.fork (.fork
      (.fork (.leaf 0x1ba103a40c1) (.leaf 0x3dd8f743d58f543a04e0e37b8dec31e09d627509b926d0998))
      (.leaf 0x7061ab065217e03dc0b39)) (.fork (.leaf 0x28a937c4dc5)
      (.leaf 0x3dd0f703da8f5f3a04d15293c8dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ae4eb13aa4ea13a6) (.leaf 0xf673d7cede3834df735c8b3b2aa0a4928ac8b8))
      (.leaf 0x8c5e30d)) (.fork (.leaf 0x2199) (.leaf 0x2489429cf723c24ddb370cd1f30d0b3e2ce8b38)))
      (.fork (.fork (.leaf 0x97cc9d3) (.leaf 0x113)) (.fork (.leaf 0x11a740ecff9)
      (.leaf 0x3a1cd1f292491423748b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd69)
      (.leaf 0x1d6c2c94ac1)) (.leaf 0x2a0d5f157a7)) (.fork (.leaf 0x121f31ecbc1)
      (.leaf 0x246691724529120f0d))) (.fork (.fork (.fork (.leaf 0x27548e7)
      (.leaf 0xc032e9cb9c28ac8c2)) (.leaf 0x490123648b12223fd4bba)) (.fork (.leaf 0x638cf11)
      (.leaf 0x40a0d1f301cbf62f88ba32924a3528ac8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x97365cb) (.leaf 0xe812920a3528a88d7)) (.leaf 0xa30e8af)) (.fork (.leaf 0x5964df1)
      (.leaf
      (words [0x3127208d623208b8, 0x8c5030d4bad2e74a, 0x2090784050df5314, 0x8975246e91b108c4,
      0x274e9cfa73])))) (.fork (.fork (.leaf 0x4694a57) (.leaf 0x3a64a5d)) (.fork (.leaf 0x702503f)
      (.leaf 0xe81295ca4f28e8a2a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bb4aeb)
      (.leaf 0x2efc8c2)) (.leaf 0x18e952cd461)) (.fork (.leaf 0xd4b2f8cb9d)
      (.leaf 0x6a4992a3d48b1d))) (.fork (.fork (.fork (.leaf 0xb2927048bf)
      (.leaf 0x3ddcf6b3824e023464c5030c8b9c2cec9d2)) (.leaf 0x9ca25c091622f037649a0)) (.fork
      (.leaf 0x3abce91) (.leaf 0x3a1cba628c48d7230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x696da57) (.leaf 0xff93ab8e8c2f78bbc2970a34235c8b9)) (.leaf 0x2cef979e5c9)) (.fork
      (.leaf 0xe813464d0f) (.leaf 0x248891c8e0b37d09d0))) (.fork (.fork (.leaf 0xbc92984a31)
      (.leaf 0x2a17)) (.fork (.leaf 0x5965017)
      (.leaf 0x108b3c64eac3aa8ea83a88e8e3a28e873478c352e9cb9c293ca3523848bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3fdcff5) (.leaf 0xb3dd0b4)) (.leaf 0x6f3dbbb)) (.fork
      (.leaf 0x5f3cbe5) (.leaf 0xb39ab7aa2a28a03d78f563d50ddb3714b322c94b1e))) (.fork (.fork
      (.leaf 0x17df274c919) (.leaf 0x10b23788c7a26a8139)) (.fork (.leaf 0x25e53da4f17) (.leaf
      (words [0xd82924a3528ac912, 0x4d143100bad2bb0a, 0x1e0ea83a28e87353, 0x863b18da5e317704,
      0xbc06ee1bb66eb9ba, 0x6f31bc66f09]))))) (.fork (.fork (.fork (.fork (.leaf 0x4214109)
      (.leaf 0x25d491b0d182e98b9d2ce4aec2b88ad82b38a2a27408b9)) (.leaf 0x578947a4c491aa35c8941))
      (.fork (.leaf 0x365cd79) (.leaf 0x9d5a7443d7ce87343cc342bb0aea2b30a4928c48dc))) (.fork (.fork
      (.leaf 0x5d24aa5) (.leaf 0x46991a4468919e)) (.fork (.leaf 0x42a5095) (.leaf 0xc572baca2a))))))

/-- A part of `db6_5`. -/
def db6_5_166 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bf) (.leaf 0x1d6c599d5e5))
      (.leaf 0x5795315)) (.fork (.leaf 0x25d52c74ae1) (.leaf 0x53c938a37a89b3))) (.fork (.fork
      (.fork (.leaf 0x25c104c4109) (.leaf 0x3a04ba627509d226d89b4))
      (.leaf 0x2bb8ae42b68ad028ec8be)) (.fork (.leaf 0x2b8d380cddb)
      (.leaf 0x103d407ce872938a3b28c48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17825e0177e5df177a) (.leaf 0xd192cec8b8)) (.leaf 0x2b8791f6455)) (.fork
      (.leaf 0x974cc47) (.leaf 0x429cddb370c9d7))) (.fork (.fork (.leaf 0x2a1d2724995)
      (.leaf 0x1ebf)) (.fork (.leaf 0x145d4095007) (.leaf 0xff53aa8c3f2b5ca56293ca35))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0x108e41fcd18))
      (.leaf 0x63b58e3)) (.fork (.leaf 0x579cbdf) (.leaf 0x231e8c0106f))) (.fork (.fork (.fork
      (.leaf 0x14ab) (.leaf 0x526123947311c647091c046b91a837e0bba27249bd))
      (.leaf 0xa31a8bca2ca8a8424cc60)) (.fork (.leaf 0x20513dc4eef)
      (.leaf 0x6ed57875e0d77e40e501e4070f04347cd0f3118c342bb0ad7)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae0eb81) (.leaf 0x40e0d6e3460ba62920a3528a89d4274893724a08b8)) (.leaf 0xae4eb85))
      (.fork (.leaf 0x1a2f361cd5f) (.leaf 0x9cba2f642d8ddb347c9d7265498e23808b8))) (.fork (.fork
      (.leaf 0x13af2cfca5f) (.leaf 0xa8a8e09376cdc83178b3c2ce8a4828a89d726b89ac239c8d7)) (.fork
      (.leaf 0x245542ad075) (.leaf 0x7b31eca)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3014c01) (.leaf 0x1d6c3d9cedb)) (.leaf 0x58bd611)) (.fork (.leaf 0x3fdcbbf)
      (.leaf 0x5e1977c3534912))) (.fork (.fork (.fork (.leaf 0xe8123848d7) (.leaf 0x3da0f66))
      (.leaf 0x8be22ee8b922da3c24aca)) (.fork (.leaf 0x14c13c84e9f)
      (.leaf 0x17825de177041d50714078d51347cbe4)))) (.fork (.fork (.fork (.fork (.leaf 0x80d6033)
      (.leaf 0xb9d2924a2a)) (.leaf 0x2cf79d76733)) (.fork (.leaf 0x4634d55)
      (.leaf 0x3c24d0f3118c35))) (.fork (.fork (.leaf 0x3b7caa9) (.leaf 0xdec2c80b1a26e48bf))
      (.fork (.leaf 0x192342cd027) (.leaf 0xe873708d1f2e8c990))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x42cd0b1) (.leaf 0xb3b28d48e1230c8b8)) (.leaf 0x9cce2fb)) (.fork
      (.leaf 0x1a6d3174bf9) (.leaf 0xa8b6a2aa8310b2275c9a226388d7))) (.fork (.fork
      (.leaf 0x253c945) (.leaf 0x1a19)) (.fork (.leaf 0xa874f67) (.leaf 0x57395c43aa0a74)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15e3032c099)
      (.leaf 0x2cf6ae42b8ca8a2a18a30a8bea2dd09f3a04df831a0c662ce89d6))
      (.leaf 0x40f903440a90203a18a49)) (.fork (.leaf 0x91ccdf5) (.leaf 0x915644a41d0c7e2eb4ad4)))
      (.fork (.fork (.leaf 0x691cad1) (.leaf 0x5f997e45f897de)) (.fork (.leaf 0x4bd518d)
      (.leaf 0x3ab8e90343c8d7))))))

/-- A part of `db6_5`. -/
def db6_5_167 : Bank ℕ :=
  .fork db6_5_165 db6_5_166

/-- A part of `db6_5`. -/
def db6_5_168 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x256c959) (.leaf 0x1ecb65258bb))
      (.leaf 0x487d20b)) (.fork (.leaf 0x23012c84acd) (.leaf 0x2f78bc02e888c9))) (.fork (.fork
      (.fork (.leaf 0x202704e40e1) (.leaf 0xae46a1fa2ca8a742990983ddcf6b3a04e0931b8c602cec9d2))
      (.leaf 0x5da175e5d5174a4068be3)) (.fork (.leaf 0x2a1537d4dcd)
      (.leaf 0x11a4467903f3558bef2f70bd82ef8bbc2ee8bad28c491f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15ca57215c657115c2) (.leaf 0x1b9f40f10322e9cb9c28ac8c2)) (.leaf 0x9d6e48b)) (.fork
      (.leaf 0x24453174c3f) (.leaf 0x271e373cc352e98b9c28a8995))) (.fork (.fork
      (.leaf 0x28a926d4991) (.leaf 0x1d3b)) (.fork (.leaf 0x12eb406cffd)
      (.leaf 0x4070be92e8c914))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37bcdeb)
      (.leaf 0xf703d80e813438ba729209d2272c8d6)) (.leaf 0x6ed58e3)) (.fork (.leaf 0x1473300cbd1)
      (.leaf 0x4ea938c3ff4bc6))) (.fork (.fork (.fork (.leaf 0x4c5c93f) (.leaf 0xee9))
      (.leaf 0x7061c0e7011bfa40fcc00)) (.fork (.leaf 0x6efcf17)
      (.leaf 0xe87358cd1f3140c392fe4ba62e8ca3524508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x28b2a2c28aea2b28aa) (.leaf 0xe8135b8d0f29248c3)) (.leaf 0xa896a13)) (.fork
      (.leaf 0x17e53834d51) (.leaf 0x922a46c41e0c3e))) (.fork (.fork (.leaf 0x123f2cfca55)
      (.leaf 0x2b9396f50a93a1ce09376cd1831bc9d7)) (.fork (.leaf 0x422d06d)
      (.leaf 0x12fa4be119a466119046390274090ff92fe8bbc)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2efcbbd) (.leaf 0x3c94d0e)) (.leaf 0x178d58855c1)) (.fork (.leaf 0x3824b9d)
      (.leaf 0x18c462e8bf1))) (.fork (.fork (.fork (.leaf 0xc73268c8c9) (.leaf 0xf75))
      (.leaf 0xc7c31c8c683178ba7)) (.fork (.leaf 0x4c24e95) (.leaf 0x3544d1f2e8c914)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6f0dbbf) (.leaf 0xba62e74a4828d48b8)) (.leaf 0x28c59d7e711))
      (.fork (.leaf 0x4044d19) (.leaf 0x2b84adf22ee3dd0f5e3d58f543c14e81376cb3c2ce8a3426e08d7)))
      (.fork (.fork (.leaf 0xd792a94a3b) (.leaf 0x166d)) (.fork (.leaf 0x17af429d01b)
      (.leaf 0xf193a1cd1f311cbda2ef4a4f28d48c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40fd03b) (.leaf 0xa35235c8b8)) (.leaf 0x91962f7)) (.fork (.leaf 0x191131a4bf1)
      (.leaf 0xb39aa2b3824ddb2ccca2a275c98e))) (.fork (.fork (.leaf 0x6ea4933) (.leaf 0x923))
      (.fork (.leaf 0x27513da4f23) (.leaf 0x177f56f95b84bb92ec406d0003c34ea930fcad7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x132f03a4087) (.leaf 0x31fcb9c26b09a823808c2))
      (.leaf 0x165853c138848809b7)) (.fork (.leaf 0x8b64dc9) (.leaf 0x3830ddb346498f))) (.fork
      (.fork (.leaf 0x6354ac5) (.leaf 0x14b252c14ac)) (.fork (.leaf 0xa8950a1)
      (.leaf 0x295c8b8))))))

/-- A part of `db6_5`. -/
def db6_5_169 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a73) (.leaf 0x3a3c8d6))
      (.leaf 0x21bf4ebd333)) (.fork (.leaf 0xa2fcb3f) (.leaf 0x14645168a6b))) (.fork (.fork (.fork
      (.leaf 0x2ce3053c139) (.leaf 0x3a04c78)) (.leaf 0x63e98f063998dc355491e)) (.fork
      (.leaf 0xff73a3ce87) (.leaf 0x14522f8cbc52e74915)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63cd8ef) (.leaf 0x7b2967c59d96584eb93ac4040d7e2f60bc12e98a2a25148c2))
      (.leaf 0x96f65af)) (.fork (.leaf 0xa284c61) (.leaf 0x97c230e383cddb370cc5731489d7))) (.fork
      (.fork (.leaf 0x2cdf26dc9af) (.leaf 0x1bfb)) (.fork (.leaf 0x15bf407d017) (.leaf
      (words [0x2b24a08e123748bf, 0xcb9c2954a4f28d4a, 0x564c352f60bba2e9, 0x53c40eaa3aa0e873,
      0x108b420507])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c44f0f)
      (.leaf 0x107541c0d18)) (.leaf 0x20536ac5a2d)) (.fork (.leaf 0x177530d4be5)
      (.leaf 0x4018e9e2f38a66))) (.fork (.fork (.leaf 0x59dc9d1) (.leaf 0x3a00d0e2e988d6)) (.fork
      (.leaf 0x23133d7cf09) (.leaf 0x1bbe3a1cd1f30f4ba72e8cad82924a3524508b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2b94109) (.leaf 0x10b642c0de73460c7c31e8bf72e70929))
      (.leaf 0x2f78bd42f28bc02e888c9)) (.fork (.leaf 0x6ee4d6d) (.leaf 0x4248ddb347cc7b275c98e)))
      (.fork (.fork (.leaf 0x56e4a73) (.leaf 0xbfa2fe0bf6)) (.fork (.leaf 0x97ad083)
      (.leaf 0x3834d18)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a4c65)
      (.leaf 0x1d6c272495b)) (.leaf 0x6925779)) (.fork (.leaf 0x2f44bbd)
      (.leaf 0x274a978a47a8c48df5))) (.fork (.fork (.fork (.leaf 0xf77274c8dd)
      (.leaf 0x3dc8e0b37b0b3a29248b8)) (.leaf 0xb3c2b88a8828b83da4b30)) (.fork (.leaf 0x592ceaf)
      (.leaf 0x16172b84ad728d48bf)))) (.fork (.fork (.fork (.fork (.leaf 0x8c6e319)
      (.leaf 0x3a04d0f2e748d7)) (.leaf 0xadee8b3)) (.fork (.leaf 0x4e74dff)
      (.leaf 0xae52b84a31274a9cf23128c00f093a00e0b3788ddb30d49d7262c8e0))) (.fork (.fork
      (.leaf 0x101729cca4f) (.leaf
      (words [0x3124f88d7230c8bf, 0xcb9c29dca5f2938a, 0xa78d0e2f70bce2f1, 0x43bf0ef23ba0ede3,
      0x5fe4c48ffe3ff4ff, 0x1]))) (.fork (.leaf 0x6aad033) (.leaf 0xde226bc9aa239c8c9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x123248c122e48b122a)
      (.leaf 0x3d9cf5f3d54efc3bc8ee83b80ede3800dec3464d0f2e70a34274495c25208e1))
      (.leaf 0x2a0d8c262eb)) (.fork (.leaf 0x1bcf315cc03) (.leaf 0xe09376c9d7))) (.fork (.fork
      (.leaf 0x8c349bd) (.leaf 0x11bd)) (.fork (.leaf 0xb3fcf75) (.leaf 0xf193c18e872e98ae1))))
      (.fork (.fork (.fork (.fork (.leaf 0x18b1032c0af) (.leaf 0x3d84b25))
      (.leaf 0x6ed9a4e639977e3c38ad5)) (.fork (.leaf 0x9c44dc5) (.leaf 0x37fc9cb))) (.fork (.fork
      (.leaf 0x6f14ae3) (.leaf 0x6f39bcc6f29bc6)) (.fork (.leaf 0x53e5229)
      (.leaf 0x1ecb3824d87))))))

/-- A part of `db6_5`. -/
def db6_5_170 : Bank ℕ :=
  .fork db6_5_168 db6_5_169

/-- A part of `db6_5`. -/
def db6_5_171 : Bank ℕ :=
  .fork db6_5_167 db6_5_170

/-- A part of `db6_5`. -/
def db6_5_172 : Bank ℕ :=
  .fork db6_5_164 db6_5_171

/-- A part of `db6_5`. -/
def db6_5_173 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x1d6d7045b85))
      (.leaf 0x465d18d)) (.fork (.leaf 0x2adcaad) (.leaf 0x914a450913244a))) (.fork (.fork (.fork
      (.leaf 0x1a8104c40b9) (.leaf 0xe813838e0827589d3)) (.leaf 0x1bf86a419285f00b1f)) (.fork
      (.leaf 0x9d74e0f) (.leaf 0xb3e2cbca4f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x134a4d213464d11342) (.leaf 0xe003464b3b23848b8)) (.leaf 0x8c5e301)) (.fork
      (.leaf 0x7ad4c6f) (.leaf 0x22e8429d09f41b906c376cacd))) (.fork (.fork (.leaf 0x96f49a3)
      (.leaf 0x1347)) (.fork (.leaf 0x119d40c4ff9) (.leaf 0x63818dc3550c392fb8bec))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3564d55) (.leaf 0x1d6c26fc93d)) (.leaf 0x5e4d775))
      (.fork (.leaf 0x11e330fcbc1) (.leaf 0x1d5674e0edf))) (.fork (.fork (.fork
      (.leaf 0x10ab268c8e7) (.leaf 0x17a5429d09f3008c002e708c2)) (.leaf 0x3820dfe37d0dea347cb9c))
      (.fork (.leaf 0x5f7cf77) (.leaf 0x6f1908240b8d6d3560c342fd8ad42924a3524c88bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x96b65ab) (.leaf 0xe813788d0f26f48d7)) (.leaf 0xa2e68a5)) (.fork
      (.leaf 0x5784d75) (.leaf
      (words [0x32275c9c826408e7, 0x4ddb347cc523140c, 0x28106e3c88e0b37c, 0x9ce271d975246c4,
      0xa8328a])))) (.fork (.fork (.leaf 0x29cca55)
      (.leaf 0x59d90103ff8ea93a64e872f64bc52ef8b1c2b1ca67297ca4e28ac9b425708bf)) (.fork
      (.leaf 0x1be942a503b) (.leaf 0x3a1ca742958a4f28d4a31)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b64ad5) (.leaf 0x30dcb9c)) (.leaf 0x599d4fb)) (.fork (.leaf 0x2cecb1d)
      (.leaf 0x69818f83c80ae9))) (.fork (.fork (.fork (.leaf 0x2b2c8b9) (.leaf 0x3dcce8127588d6))
      (.leaf 0x9c4a5aa910a2da371c98a)) (.fork (.leaf 0x42d4e87)
      (.leaf 0xe873454bad2e74a31235c8c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a3e68f1a3a68e1a36) (.leaf 0xffc3a38bc429cca56235c8b9)) (.leaf 0x2b8797965bd))
      (.fork (.leaf 0xb364c7f) (.leaf 0x2b7a9d7e7298bf22f68ba22de41b0f263c88f1937d0ddb2b349d7)))
      (.fork (.fork (.leaf 0x274c9bf) (.leaf 0x1c03)) (.fork (.leaf 0x161741dd013)
      (.leaf 0xe87347c8b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dd8f743dc8f70)
      (.leaf 0x409cde43718d573460b9c28d491f)) (.leaf 0x6efdba9)) (.fork (.leaf 0x17a13184be5)
      (.leaf 0x42c8de231e89aa))) (.fork (.fork (.leaf 0x17c926e4915) (.leaf 0x10743c30c3c2b500ff))
      (.fork (.leaf 0x24893dc4f0d) (.leaf 0xe87347cd0e2e9cba329248b8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3c74109) (.leaf 0x3438ba7274c8d6230c8b8)) (.leaf 0x57694724c291a235a8933))
      (.fork (.leaf 0x1c113804d6b) (.leaf 0x3830ddb3464b3a293c98f))) (.fork (.fork
      (.leaf 0x593ca73) (.leaf 0x103240c102e)) (.fork (.leaf 0x9d4d08d)
      (.leaf 0x2e9cb9d28ac8c3))))))

/-- A part of `db6_5`. -/
def db6_5_174 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d49b3) (.leaf 0x17a531c4be5))
      (.leaf 0x57152f3)) (.fork (.leaf 0x247d2cbcad9) (.leaf 0x58811e8))) (.fork (.fork (.fork
      (.leaf 0x245f04e40ff) (.leaf 0x3dc0f5c3a04e0c37f8df431e0ba62e709d427488d6))
      (.leaf 0x86e20507ba1d80)) (.fork (.leaf 0x2b7b37dcddb)
      (.leaf 0x56f95b84084be92f70bd82eb4a31)))) (.fork (.fork (.fork (.fork (.leaf 0x599d665)
      (.leaf 0xf673464d0f2f7cbd82ee8ba629208e123088b8)) (.leaf 0x9186457)) (.fork
      (.leaf 0x25bd31ccc47) (.leaf 0x10953d98f5c37d8df4370cc5a27509b6263898c))) (.fork (.fork
      (.leaf 0x2a1126dc999) (.leaf 0x13b)) (.fork (.leaf 0x4e6d001)
      (.leaf 0x10753fd0eae3a30c3f2f60bba2e70a54293ca3528ac8e1230c8bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a44e8b) (.leaf 0xddb3708a3426288b9)) (.leaf 0x205365258c5)) (.fork
      (.leaf 0x15cb2fbcbdf) (.leaf 0x7039c0440ecc00))) (.fork (.fork (.fork (.leaf 0x516c91f)
      (.leaf 0x10713438a48)) (.leaf 0x9d6274e9d1273a4224c50)) (.fork (.leaf 0x3becee7)
      (.leaf 0x6f31bc56ed5a6463f179440f103a3c88e87347cc52)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa8b6a2b) (.leaf 0x30d8c322e98acd2920a2a)) (.leaf 0xae16b79)) (.fork
      (.leaf 0x191b376cd59) (.leaf 0x9c722e43c90f06376c8b9))) (.fork (.fork (.leaf 0x4e04a5d)
      (.leaf 0xadf674e422cddb3140aec2ba0a4f)) (.fork (.leaf 0x8c7d071) (.leaf 0x6a21903))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc4bed) (.leaf 0x40cca48))
      (.leaf 0x581d5e9)) (.fork (.leaf 0xf23315cbad) (.leaf 0x3c98f0834548dc))) (.fork (.fork
      (.fork (.leaf 0x37bc9b7) (.leaf 0x427909c)) (.leaf 0x1d567531d4274e0edf)) (.fork
      (.leaf 0x5194e9f) (.leaf 0xf703d48c002f88bac2924a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7b35ecb) (.leaf
      (words [0xd726a899026308d7, 0x4df13460c5e2cf89, 0x254f713da0e0137d, 0x8b39ab96a8728bc4,
      0x2cf2b3c2ce]))) (.leaf 0x2b799d06729)) (.fork (.leaf 0x10b13784d19)
      (.leaf 0x2472423908c37dcddb2b549d7))) (.fork (.fork (.leaf 0x3a3ca59) (.leaf 0xaded0aa))
      (.fork (.leaf 0x18ed4205025) (.leaf 0x4254e87347c8c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4265097) (.leaf 0x3b80e812e98a4828d48e123088b8)) (.leaf 0x97ce323)) (.fork
      (.leaf 0x1a5b312cbfb) (.leaf 0xadd4f733824ddb31e09d7))) (.fork (.fork (.leaf 0x1d6926d4941)
      (.leaf 0xcd)) (.fork (.leaf 0xa314f77)
      (.leaf 0x1a5469190773c68f103c14d583120c3f2e9ca4928ac932239c8d723248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14f1050c091) (.leaf 0x3dd0f6a3d70f583a04df82ce8b2e2c849d7))
      (.leaf 0xd6a3580d563530a35)) (.fork (.leaf 0x9124dc7) (.leaf 0x41b0f092eb4acc))) (.fork
      (.fork (.leaf 0x687caa7) (.leaf 0x5d697585d59754)) (.fork (.leaf 0xb3cd0b7)
      (.leaf 0xeff364cd0e))))))

/-- A part of `db6_5`. -/
def db6_5_175 : Bank ℕ :=
  .fork db6_5_173 db6_5_174

/-- A part of `db6_5`. -/
def db6_5_176 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc935) (.leaf 0x69c5903))
      (.leaf 0x247f48dd1dd)) (.fork (.leaf 0x2bbcad1) (.leaf 0xae32b8aae1ab84))) (.fork (.fork
      (.fork (.leaf 0x1ea1046c0d7) (.leaf 0xf773dd0f723d58e81275c8d6))
      (.leaf 0x4cc93284c793143ff8bc7)) (.fork (.leaf 0x28c7382cdc9)
      (.leaf 0x407901a3534d1f28a891423088b8)))) (.fork (.fork (.fork (.fork (.leaf 0x53d54f3)
      (.leaf 0x3d9ce0a3800dfe3464ba62cec8b8)) (.leaf 0x9cf646d)) (.fork (.leaf 0x8c64c35)
      (.leaf 0x10a7376cdc3275c8dc))) (.fork (.fork (.leaf 0x28a526d498d) (.leaf 0x11d)) (.fork
      (.leaf 0x489cff9) (.leaf
      (words [0x3224508e123248bf, 0xcad5293ca3528ac9, 0xa2cd1f3140c352e9, 0xb4204ea93a84e973,
      0x6ed908])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x376cdd9) (.leaf 0xb3e2cbca48))
      (.leaf 0x6e258b9)) (.fork (.leaf 0x4e2cbc5) (.leaf 0xb3c28b83da4b30))) (.fork (.fork (.fork
      (.leaf 0x48fc9d3) (.leaf 0xf582e9c8c2)) (.leaf 0x653994464e9930409cbf2)) (.fork
      (.leaf 0x6e04ee1) (.leaf 0x3a00d623534ba628d491f24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9d2e745) (.leaf 0x5f78d18343cba62924a34274c93723588c3)) (.leaf 0xa856a0b)) (.fork
      (.leaf 0x17b13764d4d) (.leaf 0x2cd8422d06a4050f6037c4ddb2f489d7272c9c8262c8e6))) (.fork
      (.fork (.leaf 0x12212c7ca55) (.leaf 0xae4eb8191f631e380cdf7376cc6f2e8cb3f2cbcb27)) (.fork
      (.leaf 0x80750ab) (.leaf 0x40e101a405cff63a88e982960a56293ca3528c48b9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cfcb3d) (.leaf 0x10b726ac8e0)) (.leaf 0x5445507))
      (.fork (.leaf 0xdcd3194b9d) (.leaf 0x526947c4020bd1))) (.fork (.fork (.fork (.leaf 0x31448c3)
      (.leaf 0xe81)) (.leaf 0x9d625f09222320383c9d0)) (.fork (.leaf 0x12373d9ce8b)
      (.leaf 0x3528d1f3450c352f98be42e8cacf24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6ebdbad) (.leaf 0xde237108e023088b9)) (.leaf 0x28a59d06711)) (.fork
      (.leaf 0xf6137e4d15) (.leaf 0x9a8265098c26288dd))) (.fork (.fork (.leaf 0xd192924a35)
      (.leaf 0x158)) (.fork (.leaf 0x178f423d01d) (.leaf 0x405ce872f68a4f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x40a5027) (.leaf 0x118e357cd18343cb9c28d48b8)) (.leaf 0x86be047))
      (.fork (.leaf 0x18f5312cbf1) (.leaf 0x91510a7423108841e0e87376cdc3316cc402b6098a))) (.fork
      (.fork (.leaf 0x1a8926a4927) (.leaf 0xa5)) (.fork (.leaf 0x27393d54f27) (.leaf
      (words [0xea2b84ad724788bf, 0xcd1f3100bec2e74a, 0xc40f063c08e87355, 0xe4658f243c80f1a3,
      0xbc26f01bae6ea15c, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x26c087)
      (.leaf 0x3788d183438a4928d48e0)) (.leaf 0x163a534936a4808999)) (.fork (.leaf 0x21a537d4d91)
      (.leaf 0x3830e0a37e0ddb346498f))) (.fork (.fork (.leaf 0x5f7cb3b) (.leaf 0x4e913a24e7939c))
      (.fork (.leaf 0xa8450a1) (.leaf 0xdf12c74a34))))))

/-- A part of `db6_5`. -/
def db6_5_177 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2984a5d) (.leaf 0xf6127048d6))
      (.leaf 0x1d694e35319)) (.fork (.leaf 0x275d2cfcaed) (.leaf 0x119e4600a57))) (.fork (.fork
      (.fork (.leaf 0x2a210564127) (.leaf 0x3a04e0c31e0ba6)) (.leaf 0x5e417865df1772352c912))
      (.fork (.leaf 0x3804ded) (.leaf 0xe8728a891423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18c263018be62f18ba) (.leaf 0x3d70f5437d4d18343cba62cf0a4928d08b8))
      (.leaf 0x9c465b1)) (.fork (.leaf 0x9d5cc53) (.leaf 0xb3a2c70a4828d08b8))) (.fork (.fork
      (.leaf 0x2b85271c9a3) (.leaf 0x142)) (.fork (.leaf 0x545500b)
      (.leaf 0xe87347cd0e30d491423748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3c20f063c10f02) (.leaf 0x35bcd182e70932)) (.leaf 0x6f1da65)) (.fork
      (.leaf 0x301cbe9) (.leaf 0x2b84ade90ab))) (.fork (.fork (.fork (.leaf 0x1609) (.leaf 0xb3f))
      (.leaf 0xb3e2ceeb392cda42dcc78)) (.fork (.leaf 0x23053d54f05) (.leaf 0xf163c30f05343c8dd))))
      (.fork (.fork (.fork (.fork (.leaf 0x2694131)
      (.leaf 0x108841a903a409cd6a3554d183150c502fbcba62920a2a)) (.leaf 0xa7429a8a6029588b9)) (.fork
      (.leaf 0x1aa53804d5f) (.leaf 0x10b6376cd1f275c98e))) (.fork (.fork (.leaf 0x14f92c7ca6b)
      (.leaf 0xaba2ae0ab6)) (.fork (.leaf 0x25c942c507f)
      (.leaf 0x42310823148c5030e4c342e98a2a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3174c5b) (.leaf 0xeab2f7cba6)) (.leaf 0x64357a5)) (.fork (.leaf 0x425cc5f)
      (.leaf 0x9ca22f037649a0))) (.fork (.fork (.fork (.leaf 0xf5926d48dd)
      (.leaf 0x3438ba72920a2b23848b8)) (.leaf 0xb3aab82a86a8b23d74b2a)) (.fork
      (.leaf 0x16173c3ceab) (.leaf 0xe873560d4e3454c4a30f4bf72e98a3524508bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x22fe8bf22fa8be22f6) (.leaf 0x2b85a2b0dc43460c72264098c))
      (.leaf 0xa8be8bf)) (.fork (.leaf 0x4cccd93)
      (.leaf 0x108e4230f723d98f523c24e8737b0ddb3190c46275c9b426388d7))) (.fork (.fork
      (.leaf 0xff52964a4f) (.leaf
      (words [0xd2257093e235c8bf, 0xa5f2938a2b27509, 0x808df83454b3a2c7, 0x43bf0ede3a64e873,
      0x39c4cc13123d60f5, 0x4eb9]))) (.fork (.leaf 0x1a6d4255031) (.leaf 0xd96361cba3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x47b51e7) (.leaf 0x2cec8d7230c8b8))
      (.leaf 0x28c58c9e2d9)) (.fork (.leaf 0x1bb730fcc03) (.leaf 0x3824ddb275c8b9))) (.fork (.fork
      (.leaf 0x8b64991) (.leaf 0x1a37)) (.fork (.leaf 0xb3acf61) (.leaf
      (words [0x4928eca2b27408bf, 0xbe22e98aeb2b84a, 0x820d5e3554c472fb, 0x3c80f163a1ce0c3,
      0x3e40f103a4078f7, 0x39a565f797ce5e19, 0x8c]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x179104440a3) (.leaf 0x42510933a04c783190c5e31709d7)) (.leaf 0x1b9468b18c45d70abb))
      (.fork (.leaf 0x9794dff) (.leaf 0xf7237bcba228ec8e7))) (.fork (.fork (.leaf 0x6ea4acd)
      (.leaf 0x6a61a966a51a92)) (.fork (.leaf 0x51cd1a3) (.leaf 0x1ecb37b4d89))))))

/-- A part of `db6_5`. -/
def db6_5_178 : Bank ℕ :=
  .fork db6_5_176 db6_5_177

/-- A part of `db6_5`. -/
def db6_5_179 : Bank ℕ :=
  .fork db6_5_175 db6_5_178

/-- A part of `db6_5`. -/
def db6_5_180 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23748d7) (.leaf 0x17a5427d03b))
      (.leaf 0x1bb7477d1a3)) (.fork (.leaf 0x204b2cccabb) (.leaf 0x9cb272a9ca2726))) (.fork (.fork
      (.fork (.leaf 0x1c03053c0c1) (.leaf 0x10953dcce8131e09d627508e1))
      (.leaf 0x2b00ab62ab0aa22920a2b)) (.fork (.leaf 0x28af37dcdc5) (.leaf 0x2e749ca27008e1))))
      (.fork (.fork (.fork (.fork (.leaf 0x146c51a94685199464)
      (.leaf 0x6e01748365cba62cecac42b08ac02a98a2b26cc8b8)) (.leaf 0x978e473)) (.fork
      (.leaf 0x22df3184c37) (.leaf 0x3da4f5f3bf0ef83b78eda))) (.fork (.fork (.leaf 0x9cbc9ad)
      (.leaf 0x1e97)) (.fork (.leaf 0x11d941c4ff5)
      (.leaf 0x1bb640a0d6e3560c3f30d4c072e8ca2b24c8926))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3658d943648d90) (.leaf 0x1d6c541d47b)) (.leaf 0x5f8d7c5)) (.fork (.leaf 0x2f3cbc5)
      (.leaf 0x9c9a71c3c84ae8))) (.fork (.fork (.fork (.leaf 0x467c933)
      (.leaf 0x3dc0f593438a3427509b623588c3)) (.leaf 0x544950853f94f4401cbd0)) (.fork
      (.leaf 0x64f4f6b) (.leaf 0x18e240ccc3c2b64ad4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x97ce5f1) (.leaf 0x30d8c322e98ad12920a2a)) (.leaf 0xae36a1d)) (.fork
      (.leaf 0x35acd4d) (.leaf 0x2cf4b3b90b63804de32e8c9cb))) (.fork (.fork (.leaf 0x11d92b44a55)
      (.leaf 0x10163fe0d1e)) (.fork (.leaf 0x705d03f) (.leaf 0x56e103b405ca7629c0a4f)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1d) (.leaf 0xc73268c8c2))
      (.leaf 0x203353d548d)) (.fork (.leaf 0xd693004b9d) (.leaf 0x6ac19483dc0b39))) (.fork (.fork
      (.fork (.leaf 0x2f248c9) (.leaf 0xa874f562c689c926cc9a826288d6))
      (.leaf 0x9cea5d291aa30237c49b2)) (.fork (.leaf 0x11bf3bbce8b)
      (.leaf 0x42310824024c5030c8bd12eb4ba328c48c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a7a69e1a7669d1a72) (.leaf 0x37b4d192e74a35)) (.leaf 0x97c65db)) (.fork
      (.leaf 0xeef361cd0f) (.leaf 0xb3ea327426108b3dc8e81383ce0a347c9d7))) (.fork (.fork
      (.leaf 0x3014a31) (.leaf 0x1679)) (.fork (.leaf 0x40c501d) (.leaf 0xf193a1cc472f64ae1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4025007) (.leaf 0x1909)) (.leaf 0x707dc01))
      (.fork (.leaf 0x18dd30d4bef)
      (.leaf 0x28b842c8f693d98dfe3788ddb27409c626f09b2263898a23848dc))) (.fork (.fork
      (.leaf 0x1903262c91d) (.leaf 0x7d)) (.fork (.leaf 0x9c44f23) (.leaf
      (words [0x2b24c091e24488dd, 0xaea2b88ad82924a, 0x43cc4a3100bad2bb, 0x735bcd573534d1f3,
      0x8da573918d4220e8, 0x19bc06ed9ba863e1, 0x6f]))))) (.fork (.fork (.fork (.fork
      (.leaf 0x119502e407b) (.leaf 0x3b7ce812e9cb312c949c9)) (.leaf 0x15f4523132446f0953)) (.fork
      (.leaf 0x361cd7d) (.leaf 0x25f29790f673a1ce0337b4ddb26c898f))) (.fork (.fork
      (.leaf 0x5ddcad1) (.leaf 0x487921c4869216)) (.fork (.leaf 0xa29d099)
      (.leaf 0x3798dc83438a35))))))

/-- A part of `db6_5`. -/
def db6_5_181 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27549d3) (.leaf 0x101d3544d18))
      (.leaf 0x59ed3ab)) (.fork (.leaf 0x25f32cecae1) (.leaf 0x59c123838009c9))) (.fork (.fork
      (.fork (.leaf 0x272504c4111) (.leaf 0x10973ddce812e9c8e0)) (.leaf 0xf223c60f0e3c10d0f))
      (.fork (.leaf 0x2ce137b4de7) (.leaf 0x51610212f94bde2f60ba228c48e123248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e2d789) (.leaf 0x3ddcf543a04e012e98b312924a34275c9c726fc95c24f88b8))
      (.leaf 0x2cff9236465)) (.fork (.leaf 0x27113174c57) (.leaf
      (words [0x202c78a4828d08b8, 0x8c603178c3930d0b, 0xc80e87376cd1831c, 0xc9d5a71042a4f733,
      0x2b93a8aa75])))) (.fork (.fork (.leaf 0x2a2b274c997) (.leaf 0x9a5)) (.fork
      (.leaf 0x147540f500b) (.leaf 0x14fc41b4ff83a2cc5330c8bdb2f38ba7299ca5c29608e1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3abceab) (.leaf 0x3a00d193438ba72920a2b23848b8))
      (.leaf 0x6435903)) (.fork (.leaf 0x161f311cbd9) (.leaf 0x25f697b25e29761081))) (.fork (.fork
      (.fork (.leaf 0x54149c7) (.leaf 0x59c123838009ca)) (.leaf 0xa8b2a22a862a0e427cc68)) (.fork
      (.leaf 0x21bf3ddcefb) (.leaf
      (words [0x3424c893024a08dd, 0xcaec2b60a4928ac9, 0x140c3430c8ba72e8, 0x735acd61347cd0f3,
      0x7885df9770571119, 0x6981a425e39]))))) (.fork (.fork (.fork (.fork (.leaf 0xb376cd9)
      (.leaf 0x8c19c0e3a04df535b8d1830d0c002e98b9c2cfca4827289b826d891624508e0)) (.leaf 0xb3fecd9))
      (.fork (.leaf 0x694cd63) (.leaf 0x15124e74b3f2cc09d7272c8bf))) (.fork (.fork
      (.leaf 0x51d4a6b) (.leaf 0xb3aece1ae52b784250e873824ddb2c94aed275c8be)) (.fork
      (.leaf 0x91c5079) (.leaf 0x86b9d6d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x30dcc35) (.leaf 0xefb365cd0e)) (.leaf 0x5935639)) (.fork (.leaf 0x407cbe7)
      (.leaf 0x1a666971a526920d5f))) (.fork (.fork (.fork (.leaf 0xedd25048dd)
      (.leaf 0x1c1c6ad194c5f90b3b)) (.leaf 0x97325c296e25ae3c64ae2)) (.fork (.leaf 0x14fd3d74e9f)
      (.leaf 0xe8728a88b8)))) (.fork (.fork (.fork (.fork (.leaf 0x21a0867a19c866a198)
      (.leaf 0x592964858d963053914e24265017401ce80)) (.leaf 0x9d6e73d)) (.fork (.leaf 0x4814dcd)
      (.leaf 0xade8f6137d09bc))) (.fork (.fork (.leaf 0x3c1cad1)
      (.leaf 0xd943464d152938a2b24f48bf)) (.fork (.leaf 0x68e502f)
      (.leaf 0xd1f3154c502eb4b9d28c48c8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x464518d)
      (.leaf 0x1bfe6fe0f6837c4b3127249b924d093024548e0)) (.leaf 0x9d7e327)) (.fork
      (.leaf 0x6a6cbf7) (.leaf 0xe09376c9d726b88dd))) (.fork (.fork (.leaf 0x203526d4951)
      (.leaf 0x11b3)) (.fork (.leaf 0xadecf5d)
      (.leaf 0x178947a519646191803c3ceac3aa0e8e3a28ae12b54a56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x164504c4099) (.leaf 0x3d60f563d48d0e2c809b8)) (.leaf 0x4c393044be92f03a68a5d))
      (.fork (.leaf 0x96bcdc7) (.leaf 0xe86376c98f))) (.fork (.fork (.leaf 0x696cae3)
      (.leaf 0x63f98fc63e98f8)) (.fork (.leaf 0x4dad207) (.leaf 0x1d6d4e7d331))))))

/-- A part of `db6_5`. -/
def db6_5_182 : Bank ℕ :=
  .fork db6_5_180 db6_5_181

/-- A part of `db6_5`. -/
def db6_5_183 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26689982658994) (.leaf 0x645d902))
      (.leaf 0x491d233)) (.fork (.leaf 0x23232cfcad1) (.leaf 0x571918e355891f))) (.fork (.fork
      (.fork (.leaf 0x21b905840e9) (.leaf 0x108241e0e8130c8ba623848b9))
      (.leaf 0x6e81b966e31b8240e0c01)) (.fork (.leaf 0x2a1d380cdcf)
      (.leaf 0x147040e8ea03588d4d3010bc529a48c9)))) (.fork (.fork (.fork (.fork (.leaf 0x57a55e7)
      (.leaf
      (words [0x4828d0a2b24508b8, 0xcb9c2cc4b252b10a, 0xd9ce013464c032e9, 0x464b17c65f00f683,
      0x6a59a9]))) (.leaf 0x28b791fe443)) (.fork (.leaf 0x246131e4c3d)
      (.leaf 0x10a73a04ddb370c9d7))) (.fork (.fork (.leaf 0x28bf275c98b) (.leaf 0x126)) (.fork
      (.leaf 0x12ff40bcffd) (.leaf 0x422d02f3abce8b3a1cd1f3438c352fe4ae1293ca2b23848dd23248bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x37e4df7) (.leaf 0xf753438ba729208d6))
      (.leaf 0x6f1d8fd)) (.fork (.leaf 0x527cbd3) (.leaf 0x59b96644044bd8))) (.fork (.fork (.fork
      (.leaf 0x134d) (.leaf 0xc5b)) (.leaf 0x8c9231a8c4230641b4c36)) (.fork (.leaf 0x705cf73)
      (.leaf 0x5e297883c98e8035b8d6b3564c4930f4bf62f98be42f88ba628ac930)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa2ee8b9) (.leaf 0x3744995)) (.leaf 0xa8bea1d)) (.fork (.leaf 0x18d7365cd57)
      (.leaf 0x27114228c52))) (.fork (.fork (.leaf 0x4beca61)
      (.leaf 0x2b9342a508c42090783dccf093a04e09376cc6f2eb49d7)) (.fork (.leaf 0x22eb427d071)
      (.leaf 0x1a6d3718dc2347cc5e3168bf92e8c929)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f4cbcf) (.leaf 0x3fdc8e0)) (.leaf 0x18eb585d5cb)) (.fork (.leaf 0xeab2f7cbad)
      (.leaf 0x1fea7a08c41))) (.fork (.fork (.fork (.leaf 0x3564921)
      (.leaf 0x3d64ba72e70a3423808d723088b9)) (.leaf 0x3798ddc3748dc83454a3a)) (.fork
      (.leaf 0x13593c84e95) (.leaf 0xe8e3a28e872f00bbd2eb4a31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6fb5be9) (.leaf 0x3460c722e74a4923088b9)) (.leaf 0x28c79d6e719)) (.fork
      (.leaf 0x103b35bcd1f) (.leaf 0x2b949d727279230f223c40f0f376cdc62cecad62b509d7))) (.fork
      (.fork (.leaf 0x2b64a3b) (.leaf 0x2481)) (.fork (.leaf 0x5f6d021)
      (.leaf 0x584533d48e923848c122e4004ad029d8a4f28d48b9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x41e907841d9074) (.leaf 0x4e3938c2c94b21297c9c1)) (.leaf 0x96ae2d9)) (.fork
      (.leaf 0x6524bed) (.leaf
      (words [0xf7376cc7b27509c0, 0x90a742310783824d, 0x3168ad91be46c912, 0x1ae0eb73a866a11a,
      0xb3feb9])))) (.fork (.fork (.leaf 0x1bdf265c933) (.leaf 0xc3)) (.fork (.leaf 0x275b3ddcf27)
      (.leaf 0x585d5ce5710f172b5ca74)))) (.fork (.fork (.fork (.fork (.leaf 0x13a70584087)
      (.leaf 0x2cef42acf743d80f583d58f543bf0ef23b78e813808c7b2c90b20))
      (.leaf 0x59c950a4e8923a38089c9)) (.fork (.leaf 0x8c04deb)
      (.leaf 0x25f28c78f773c24e8737b0d18343cb1c2b78ad428ec8b8))) (.fork (.fork (.leaf 0x63b4adf)
      (.leaf 0x54595145449510)) (.fork (.leaf 0xae050ab) (.leaf 0xb1d26e48b8))))))

/-- A part of `db6_5`. -/
def db6_5_184 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa7) (.leaf 0xf5526e48d6))
      (.leaf 0x4e5538b)) (.fork (.leaf 0xade4b21) (.leaf 0x1a2c6310abb))) (.fork (.fork (.fork
      (.leaf 0xa2b230c8b9) (.leaf 0x3a04b9c2c749d623588b8)) (.leaf 0x6999a5c6949a48357c92c)) (.fork
      (.leaf 0x10173aace87) (.leaf 0xe872e98a4928a891523088bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1912644190e643190a) (.leaf 0x40290002e98b9d28a88c3)) (.leaf 0x28c597d65b1)) (.fork
      (.leaf 0x31bcc65) (.leaf 0x3828ddb370c9d7))) (.fork (.fork (.leaf 0x2cf127249ab)
      (.leaf 0x2a09)) (.fork (.leaf 0x15d540c5017)
      (.leaf 0x1bba5df906d40c4e873564d4e347cba72e8ca4f28d4a2b24a892824608e6))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3c9cf23) (.leaf 0x3768dc6343c99123588b9)) (.leaf 0x698da45))
      (.fork (.leaf 0x177f30fcbe5) (.leaf 0x40f8d6e3018936))) (.fork (.fork (.leaf 0x24cc915)
      (.leaf 0x10123aa8bda29c8099)) (.fork (.leaf 0x23233ddcf09) (.leaf 0x35b8d6c357cd58)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3134109) (.leaf 0x3558d4c3460d0e3010bfa2f94a3524a88c3))
      (.leaf 0x101440290003fd88e1)) (.fork (.leaf 0x6f3cd6d) (.leaf 0xe0b376cc7b2e8c9d726388b8)))
      (.fork (.fork (.leaf 0x15e92a94a77) (.leaf 0xd8a3620d86)) (.fork (.leaf 0x271f427d08b)
      (.leaf 0x42ace80)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc79)
      (.leaf 0x80f5eca)) (.leaf 0x6a657c9)) (.fork (.leaf 0x11972fdcbbb) (.leaf 0x27568c78e0d)))
      (.fork (.fork (.fork (.leaf 0x102524748e1) (.leaf 0x3dccf58)) (.leaf 0x2cf6ae3aa26a2f8f75))
      (.fork (.leaf 0x5d7ceef) (.leaf
      (words [0xd42924a3524648bf, 0x4c3930d0bf92bb0a, 0x5b8d6a3560d4e30f, 0x575919e42090293,
      0xbc66f118e25dd977, 0x6f39]))))) (.fork (.fork (.fork (.fork (.leaf 0x914e451)
      (.leaf 0x2a1c4284e813788d0f26508d7)) (.leaf 0xae5e8bf)) (.fork (.leaf 0x51dcd6f)
      (.leaf 0xa2f8f77382cde2376cdc637109d7))) (.fork (.fork (.leaf 0x106d2b44a4f) (.leaf
      (words [0x67297c93e235c8b9, 0x4bc72b00aa229dca, 0xba0ede3a30d152f6, 0x63ff8ff43fc8ef23,
      0x4c4901]))) (.fork (.leaf 0x1baf41c503d) (.leaf 0xb2f2b04aa5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x12fa4be12f64bd12f2)
      (.leaf 0x3ddcf673d7cf553bc0ee02e9c9d6272495f254893e24e88d6)) (.leaf 0x2b7d8c362ef)) (.fork
      (.leaf 0x1bdf319cc03) (.leaf 0x2454429d0883a1cddb370cd1f31c4bad26288dc))) (.fork (.fork
      (.leaf 0x912c999) (.leaf 0xf5)) (.fork (.leaf 0x3ff4ff3) (.leaf 0x3a1ce0c3454ba228ac8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x190f049c0af) (.leaf 0xf723834b3a))
      (.leaf 0x6f01a5863c17883c60ae1)) (.fork (.leaf 0x9cbcde3)
      (.leaf 0x123748c92303800b9d27248c9))) (.fork (.fork (.leaf 0x6fe4b21) (.leaf 0x1d867611d82))
      (.fork (.leaf 0x581d1cf) (.leaf 0x1d6d48e51ad))))))

/-- A part of `db6_5`. -/
def db6_5_185 : Bank ℕ :=
  .fork db6_5_183 db6_5_184

/-- A part of `db6_5`. -/
def db6_5_186 : Bank ℕ :=
  .fork db6_5_182 db6_5_185

/-- A part of `db6_5`. -/
def db6_5_187 : Bank ℕ :=
  .fork db6_5_179 db6_5_186

/-- A part of `db6_5`. -/
def db6_5_188 : Bank ℕ :=
  .fork db6_5_172 db6_5_187

/-- A part of `db6_5`. -/
def db6_5_189 : Bank ℕ :=
  .fork db6_5_157 db6_5_188

/-- A part of `db6_5`. -/
def db6_5_190 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x86d5d6d))
      (.leaf 0x59ed243)) (.fork (.leaf 0x2b1caa9) (.leaf 0x21be86f21ba))) (.fork (.fork (.fork
      (.leaf 0x3040b7) (.leaf 0xf743dc8f563a04dee2ce89d6274c9b626d08e1))
      (.leaf 0x6f31a6463f17943c90aeb)) (.fork (.leaf 0x9cfcdef)
      (.leaf 0xe8a3a1cd142ee8bad2e88a3123748c9)))) (.fork (.fork (.fork (.fork (.leaf 0x4c55313)
      (.leaf 0xf5f37dcd192e70ac728d08b8)) (.leaf 0x2cf18c662fb)) (.fork (.leaf 0x6fe4c07)
      (.leaf 0x2cfc429cf733d58e81383cddb370cd1f31f0c7a26548d7))) (.fork (.fork (.leaf 0x91cc9bd)
      (.leaf 0x1a41)) (.fork (.leaf 0x11874084ff7)
      (.leaf 0x178957395be56e119646191803c3cd0f2b84ad523748bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3478d18) (.leaf 0x1eca37b4d7f)) (.leaf 0x6f05789)) (.fork (.leaf 0x46a4bc1)
      (.leaf 0x42d90983a04a4e))) (.fork (.fork (.fork (.leaf 0x25648e1)
      (.leaf 0x5f617d65f017a542a50213438c702e9c8d6)) (.leaf 0x27409c626f09b2239c8c2)) (.fork
      (.leaf 0x5df4f0d)
      (.leaf 0x6ea10784090e8035a8d583540c4730fcc022fecbe82e8cade2924a3524508bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x91ee479) (.leaf 0x10973788c683178c5c29248e0)) (.leaf 0xb37e8a1))
      (.fork (.leaf 0x53ecdf5) (.leaf 0x274a3d7cf583788ddb275c98b23808d7))) (.fork (.fork
      (.leaf 0x108b2bbca4f) (.leaf
      (words [0xb4257093e235c8bf, 0x8b1c297ca4e28ac9, 0x628d8035d8d152c7, 0x83b78e993a1cd943,
      0x3154c48efc3bc8ee, 0x4cc1]))) (.fork (.leaf 0x1bbf41fd039)
      (.leaf 0x20536e31a3c68e98c53dc0d97361cc042cf0abb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b0cac1) (.leaf 0xf5926d48d6)) (.leaf 0x4ea539f)) (.fork (.leaf 0xb364b1d)
      (.leaf 0x1ba85dc0acf))) (.fork (.fork (.fork (.leaf 0x245c8bf) (.leaf 0xe0e2e74b1d))
      (.leaf 0x6f21bbe6ed1baa35ac930)) (.fork (.leaf 0x10713c14e87)
      (.leaf 0x4c3903e40f0ffe300893724c88e7)))) (.fork (.fork (.fork (.fork (.leaf 0x64b592b)
      (.leaf 0xe0337b4d192f68ba62e749d3)) (.leaf 0x2a2997c65b5)) (.fork (.leaf 0xa874c69)
      (.leaf 0xae468ad9d2a7489ca4df4376c9d7))) (.fork (.fork (.leaf 0x2cff275c9ab) (.leaf 0xb2b))
      (.fork (.leaf 0x15db40fd017) (.leaf 0x3a1cd68347cd142e9ca4f28d4a2b23848bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d64f55) (.leaf 0x3460c502e98b9d28a88c3)) (.leaf 0x6995a4b))
      (.fork (.leaf 0x178f314cbe3) (.leaf 0x41b0f0430d0acc))) (.fork (.fork (.leaf 0x5e0c919)
      (.leaf 0x103a35a8c0224c80c1)) (.fork (.leaf 0x9154f0d)
      (.leaf 0x6ef8e87347cd0e2e9cba32b88ad829248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x36340e1) (.leaf 0x4284d182e98b9c2b30a2a268492a24548e1))
      (.leaf 0x15b851412e84600917)) (.fork (.leaf 0x1bdf373cd6b) (.leaf 0xe0b376c9d726388b8)))
      (.fork (.fork (.leaf 0x16152b54a71) (.leaf 0xea23a80e9e)) (.fork (.leaf 0x272f42dd08b)
      (.leaf 0x23228c790713dccf063c08e80))))))

/-- A part of `db6_5`. -/
def db6_5_191 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c99f) (.leaf 0x19023174bef))
      (.leaf 0x53cd38b)) (.fork (.leaf 0x9154ad5) (.leaf 0x15d64678935))) (.fork (.fork (.fork
      (.leaf 0x22ed04c40f3) (.leaf 0x425cf5c37e0c782e989d427289b623848d6))
      (.leaf 0x215c7fd1e8c7490c4b)) (.fork (.leaf 0x2b7337acdd7) (.leaf 0xe87343cba628a88c2))))
      (.fork (.fork (.fork (.fork (.leaf 0x586d615) (.leaf 0x256893c23848c2)) (.leaf 0x9156453))
      (.fork (.leaf 0x91f4c3d) (.leaf 0x41b906c41a8e8730d0acc))) (.fork (.fork
      (.leaf 0x28c7275498f) (.leaf 0x14d7)) (.fork (.leaf 0x4c6cffd)
      (.leaf 0x422d0753abce8b3a1cc5030d4bd82ee8b9c2b84a6a2954a4f28e8a2b23848c9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x382ce09) (.leaf 0xbdb2f008c2)) (.leaf 0x7005931)) (.fork
      (.leaf 0x14c3314cbd1) (.leaf 0x5f597cc4074be2))) (.fork (.fork (.fork (.leaf 0x4e649c1)
      (.leaf 0xbc9)) (.leaf 0x923248291e246e41dcc40)) (.fork (.leaf 0x74fcedf) (.leaf
      (words [0xe62f90ba628ac930, 0xcc3f3018bf62fc0b, 0x204d6b3564c57311, 0x85e0177e5dd97704,
      0xbba5e5178e5e2978, 0x6f19]))))) (.fork (.fork (.fork (.fork (.leaf 0xa83ea0d)
      (.leaf 0x3808b3f28d08d6230c8b8)) (.leaf 0xb3aeb7b)) (.fork (.leaf 0x63acd59)
      (.leaf 0x28c2a2c9094382ce013718dc43708c6026e09b6264498c))) (.fork (.fork
      (.leaf 0x13312b04a5d) (.leaf 0x42a4f733824ddb31c09d7)) (.fork (.leaf 0x22f742d5071)
      (.leaf 0x404d0002f488c3)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdd)
      (.leaf 0xf5737bcd0e)) (.leaf 0x1a4b58555d5)) (.fork (.leaf 0x3bccbad) (.leaf 0x218e7558c7d)))
      (.fork (.fork (.fork (.leaf 0x35e493f) (.leaf 0x4074e0c3710d0e2e9cb9c28d091823808c2))
      (.leaf 0x1216483120247e0e8f)) (.fork (.leaf 0x13933d74e97) (.leaf 0x108e41fcd1f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1c1e7071c1a7061c16) (.leaf 0xa2bcdf93708b272ba0aca28d098a))
      (.leaf 0x9cde723)) (.fork (.leaf 0x420cd1f)
      (.leaf 0x2cdeb362b74adca73842c909c3dd0f723da8f593c14dec2c68994))) (.fork (.fork
      (.leaf 0xded2c84a3b) (.leaf 0x2ced)) (.fork (.leaf 0x40bd025) (.leaf 0xe87347cba7293ca2b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x422d089) (.leaf 0x37b4d19343cb3b28d48b8))
      (.leaf 0x97262f7)) (.fork (.leaf 0x1a4d30f4bf7)
      (.leaf 0x2b7391ba46c91510a73da4f593a00df8376ca48275c8dc))) (.fork (.fork
      (.leaf 0x1c0f271c931) (.leaf 0xb7)) (.fork (.leaf 0xa29cf59)
      (.leaf 0x6991a606951a42571118c3c9cf1a3c18f023a1cc402fd8b9d2ba8ad72b408bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1479032c091) (.leaf 0xb364c78)) (.leaf 0x59e15104ea124038209d7))
      (.fork (.leaf 0x8c44df9) (.leaf 0x429cf093a1ce0b376cba728a898f))) (.fork (.fork
      (.leaf 0x63fcaed) (.leaf 0x57f15fa57e15f6)) (.fork (.leaf 0xae5d0ab) (.leaf 0x3c44d0e))))))

/-- A part of `db6_5`. -/
def db6_5_192 : Bank ℕ :=
  .fork db6_5_190 db6_5_191

/-- A part of `db6_5`. -/
def db6_5_193 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464915) (.leaf 0x6a3d903))
      (.leaf 0x1d6f48bd1ad)) (.fork (.leaf 0x21a52c94ac1) (.leaf 0xa2a28a6a2928a0))) (.fork (.fork
      (.fork (.leaf 0x1d1b03fc0cb) (.leaf 0x10953dc8e81378cc78275c8e023588c2))
      (.leaf 0x3658d8c3608d783478ba3)) (.fork (.leaf 0x28bd3804dc9)
      (.leaf 0x3dc8f5e3d50e813828a4f27489cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14945249490523948c) (.leaf 0xe0c382ce003464ba62cec8b8)) (.leaf 0x9c7644b)) (.fork
      (.leaf 0x22eb319cc39) (.leaf 0x2a0d9c725f1429cf70382cddb373cd193128c4030d8acc275c8dc)))
      (.fork (.fork (.leaf 0x9d3c9c7) (.leaf 0xf1d)) (.fork (.leaf 0x11e94204ff5)
      (.leaf 0x3dd0f703830e0a3820d1527509d023748bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x371cdc3) (.leaf 0x3018be82e9ca2b)) (.leaf 0x5f7d7d3)) (.fork (.leaf 0x4c6cbc7)
      (.leaf 0xadcaa0a3d54b1a))) (.fork (.fork (.fork (.leaf 0x47e4991)
      (.leaf 0x27383dd8f733c18f023838aec2b38a4828a88e1)) (.leaf 0x59e9670599965c404cbda)) (.fork
      (.leaf 0x692cf0d) (.leaf 0x40f90333564d1f314cc062fe4bef2e8ca3528ac8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x9c8671d) (.leaf 0x28b6a2b10964248d183168990)) (.leaf 0xb386a11))
      (.fork (.leaf 0x5ddcd51) (.leaf 0x108241e0c523140c3430c89d726d48e1))) (.fork (.fork
      (.leaf 0x11f72bbca55) (.leaf 0xf773dacb3b275c9c7)) (.fork (.leaf 0x755d0b3)
      (.leaf 0x40ece862958a4f28d4a31239c8b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cd0b322cc0b2e) (.leaf 0x3014a2a)) (.leaf 0x274553ed4c3)) (.fork (.leaf 0x362cba3)
      (.leaf 0x2b18aa82938a2b))) (.fork (.fork (.fork (.leaf 0xbed24748c3)
      (.leaf 0x382cdff3464b9c27408c3)) (.leaf 0x2742976a4728c28df9)) (.fork (.leaf 0x11e93c64e8d)
      (.leaf 0x10773fd4c3d2f00bbc)))) (.fork (.fork (.fork (.fork (.leaf 0x6a55a93)
      (.leaf 0xf743d60f563d48e812cf0b202c68a49)) (.leaf 0x9c8e711)) (.fork (.leaf 0x3c94d15)
      (.leaf 0xa2b27263dccf233a04df4376c9d7))) (.fork (.fork (.leaf 0xc352b44a31) (.leaf 0x21b9))
      (.fork (.leaf 0x177541b501d) (.leaf 0x4230f1a3464c4730f8c342e9ca2b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x405d015) (.leaf 0x1d73)) (.leaf 0x814dd83)) (.fork
      (.leaf 0x18e330f4bf1) (.leaf 0xa3110943824ddb28ec9d7))) (.fork (.fork (.leaf 0x24c4927)
      (.leaf 0xe9b)) (.fork (.leaf 0x9cbcf23) (.leaf
      (words [0x4928ac91e24488dc, 0x4aec2ba8ae22b60a, 0x47cd0f3128c402eb, 0x3c08e87355cd4d3,
      0xba863695ce4634f2, 0x1bc26f01bb66eb9]))))) (.fork (.fork (.fork (.fork (.leaf 0x11d303cc07b)
      (.leaf 0x3da0ee03b78e813460b3129208e0)) (.leaf 0x58294a24ce91d2)) (.fork (.leaf 0x3644d87)
      (.leaf 0x2756922a31e42090783c18e0e37bcd19343caea2b308dc))) (.fork (.fork (.leaf 0x5e3cae9)
      (.leaf 0x4be92f84bd12f2)) (.fork (.leaf 0xa2ed099) (.leaf 0x358ca34))))))

/-- A part of `db6_5`. -/
def db6_5_194 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28eca35) (.leaf 0xc0324dc8c2))
      (.leaf 0x18e94d252f9)) (.fork (.leaf 0x9ca4aeb) (.leaf 0x24d891823708b9))) (.fork (.fork
      (.fork (.leaf 0x49411b) (.leaf 0x425cf723a04c78)) (.leaf 0x108c420907841b8d19)) (.fork
      (.leaf 0x2cf13804de3) (.leaf 0x5710bf72f64ba729d0a70)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ead7a7) (.leaf 0xf773d70f5437d4d18343cba62cf0a4928d08b8)) (.leaf 0x922e46d)) (.fork
      (.leaf 0x2723319cc57) (.leaf 0x3dd0df037b0ddb370cc342e709d7))) (.fork (.fork
      (.leaf 0x2b7926e49a1) (.leaf 0x1645)) (.fork (.leaf 0x14b141e500b) (.leaf 0x3c14acf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba8ee83b98ee4)
      (.leaf 0x42310824024c5030c8bd12e98b9c28a88c3)) (.leaf 0x6e3da23)) (.fork
      (.leaf 0x16353184bdf) (.leaf 0xa2da8ac424cc5a))) (.fork (.fork (.fork (.leaf 0x56e4915)
      (.leaf 0xa35)) (.leaf 0xae4ab88adfab7442a4c70)) (.fork (.leaf 0x8b64f05)
      (.leaf 0x3c64eaa3aa0e8a3a1cbad2b848dd)))) (.fork (.fork (.fork (.fork (.leaf 0xb3c6cef)
      (.leaf 0x3a04d593460ba62920a3527488b8)) (.leaf 0xb3dece5)) (.fork (.leaf 0x1a793744d63)
      (.leaf 0x10b6376cd1f275c99526388b8))) (.fork (.fork (.leaf 0x149b2b0ca69)
      (.leaf 0x92a24a0926)) (.fork (.leaf 0x422507f) (.leaf 0x3b7cba6)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3130c4a3120c46) (.leaf 0xee135d4d0e)) (.leaf 0x59ed65d)) (.fork
      (.leaf 0x40f4c07) (.leaf 0x96aa442370c98a))) (.fork (.fork (.fork (.leaf 0xeff256c8dd)
      (.leaf 0x41c4f05)) (.leaf 0x272e9c9271a9c40f25)) (.fork (.leaf 0x571ceab)
      (.leaf 0x47a51d8314cc392ef0bba)))) (.fork (.fork (.fork (.fork (.leaf 0x86c61af)
      (.leaf 0x3d50d192e74a49)) (.leaf 0xa8368a1)) (.fork (.leaf 0x48b4df5) (.leaf 0x9bd26e08e7)))
      (.fork (.fork (.leaf 0x3c9caed) (.leaf 0xedd3454aa82a888bf)) (.fork (.leaf 0x1a4b41d5031)
      (.leaf 0x347cc502eb4ba228c48c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11b046b91ac46a91a8) (.leaf 0x21a13bf0ef23ba0e803830df837b0b3b2a989c626e48e0235c8b8))
      (.leaf 0x8bde2d9)) (.fork (.leaf 0x6e7cc07)
      (.leaf 0x2b7396f631e41a8f063c08e87376cc712b88ace2b28a4f))) (.fork (.fork
      (.leaf 0x21a126d495f) (.leaf 0x1a27)) (.fork (.leaf 0xae2cf6b)
      (.leaf 0x3c68e87347cba62e74ad52924a2b24c891423208bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b40a3) (.leaf 0x3ddcf6b34389d7271c8d6)) (.leaf 0x146e519145a5140a6b)) (.fork
      (.leaf 0x9734de5) (.leaf 0x3538d4a347cbe62f88ba3245891424488c9))) (.fork (.fork
      (.leaf 0x1a7d) (.leaf 0x653994c6529948)) (.fork (.leaf 0x4e75239) (.leaf 0xac3257c8b8))))))

/-- A part of `db6_5`. -/
def db6_5_195 : Bank ℕ :=
  .fork db6_5_193 db6_5_194

/-- A part of `db6_5`. -/
def db6_5_196 : Bank ℕ :=
  .fork db6_5_192 db6_5_195

/-- A part of `db6_5`. -/
def db6_5_197 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0x17a431c4c03))
      (.leaf 0x18ef479d18d)) (.fork (.leaf 0x1edb2ca4ab1) (.leaf 0x96c25ae96b25aa))) (.fork (.fork
      (.fork (.leaf 0x1b8b035c0c1) (.leaf 0x109c3dd8f743dc0f563d50e813838def31e0c6427588e0))
      (.leaf 0x7049aaa65097da3da8b31)) (.fork (.leaf 0x28a137c4dc5)
      (.leaf 0x59d900a4000bdb2ee88e1)))) (.fork (.fork (.fork (.fork (.leaf 0x13a44e893a04e7939c)
      (.leaf 0xefc3ba0ba72b10ab02a94a2b)) (.leaf 0x8c8e305)) (.fork (.leaf 0x203b)
      (.leaf 0xf263c88f203c10dc33148c34))) (.fork (.fork (.leaf 0x97949c7) (.leaf 0x1d1b)) (.fork
      (.leaf 0x11a340fcff9) (.leaf
      (words [0x2b245091223748bf, 0xba62e74ad72924a, 0x118c3930d0c072fb, 0xc3c10e87347cd0f3,
      0x8ec63697945e0177, 0x1bb66eb1ba86951, 0x1bcc6f])))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35b8d6c35a8d68) (.leaf 0xaa525048b8)) (.leaf 0x5e5d783)) (.fork
      (.leaf 0x12013174bc1) (.leaf 0x22f68b60f07))) (.fork (.fork (.fork (.leaf 0x27048e7)
      (.leaf 0x64310a74074c032e9cb9c28ac8c2)) (.leaf 0x3dd8f6c3d88f583a1cbac)) (.fork
      (.leaf 0x6384f09) (.leaf 0x103b40a0be7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x25c4970a5c096fa5bc) (.leaf 0x10a03a04dc6343c9bc26308d7)) (.leaf 0xa2de8ad)) (.fork
      (.leaf 0x5964ded) (.leaf
      (words [0xcc275c9ca26d88c3, 0xcdc4314cc4030d8a, 0xbc50a03c10e0b376, 0xe9c725bd91ba2fb8,
      0x2a2e9cfa71])))) (.fork (.fork (.leaf 0x466ca59) (.leaf 0x29c8a5428d48bf)) (.fork
      (.leaf 0x702503d) (.leaf 0x40490103fd8ff23a58e942f68a5728a88e7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2bacae9) (.leaf 0x3158c382e708c3)) (.leaf 0x18db528d45d))
      (.fork (.leaf 0x2eecb9d) (.leaf 0x6a21920))) (.fork (.fork (.fork (.leaf 0xb2126d48bf)
      (.leaf 0x3a04ba627588d6)) (.leaf 0x9c8a5ba914a2ea373c99a)) (.fork (.leaf 0x3a84e8d)
      (.leaf 0xe873140c322f04ba628c48c8)))) (.fork (.fork (.fork (.fork (.leaf 0x694da51)
      (.leaf 0xf73380cded3464b9d)) (.leaf 0x2b9797ce5bd)) (.fork (.leaf 0xb3dcc7d)
      (.leaf 0x9d7a7293c98f223a1ce0a376c9d7))) (.fork (.fork (.leaf 0xbc12954a31) (.leaf 0x2743))
      (.fork (.leaf 0x16394255017) (.leaf 0x10793c64ea93a1cd1e311cba7293ca3528ac8e123748bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3fe0ff63fd0ff2) (.leaf 0xb3dcc78))
      (.leaf 0x6f1dbb5)) (.fork (.leaf 0x5f04be7) (.leaf 0x3dc8e0a2ce89d2))) (.fork (.fork
      (.leaf 0x17db272c919) (.leaf 0x109c3730c642650127)) (.fork (.leaf 0x25d73d64f1b)
      (.leaf 0x35a0d4a347cd142e9cba32924a2b23248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40d40b9) (.leaf 0x314cba62bb0ae82920a2a)) (.leaf 0x579947e4c591ae35d893d)) (.fork
      (.leaf 0x3624d75) (.leaf 0xe0f3828df9376cd19292498f))) (.fork (.fork (.leaf 0x16752cc4a77)
      (.leaf 0x4649190463918c)) (.fork (.leaf 0x9d7508f) (.leaf 0x1097371cd18))))))

/-- A part of `db6_5`. -/
def db6_5_198 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0x17a4319cbe5))
      (.leaf 0x576d30b)) (.fork (.leaf 0x96f4adf) (.leaf 0x53a138037809ab))) (.fork (.fork (.fork
      (.leaf 0x25a9046c109) (.leaf 0x425cf5d3a04e0c2e989d226dc8d6))
      (.leaf 0x2bb8ae42b68ad028d48be)) (.fork (.leaf 0x2b853804ddb) (.leaf 0x3be8ac728ec8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x17785dd97745dc9770) (.leaf 0x3464b3b29248b8))
      (.leaf 0x2b7d91ce455)) (.fork (.leaf 0x25cb31ecc49) (.leaf 0x429d06e376cdc32e889d7))) (.fork
      (.fork (.leaf 0x2a1326fc999) (.leaf 0x17b9)) (.fork (.leaf 0x14554075009)
      (.leaf 0x14fc422d0143fd8e9f30d4bd82f38bba2e70a6723848c9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3a64e95) (.leaf 0xe8028a88b8)) (.leaf 0x63d58e1)) (.fork (.leaf 0x5784bdb)
      (.leaf 0x86ba1a4))) (.fork (.fork (.fork (.leaf 0x527495f)
      (.leaf 0x599923947311c647091c046b91a84020bd12ee89bf)) (.leaf 0xa30a8b8a2ba8a4424cc5c)) (.fork
      (.leaf 0x20333d4ceef) (.leaf
      (words [0x2b24508dd23208bf, 0xae22b60ace2924a, 0xc8bf62e9cba32bb, 0x83538d1f343cc503,
      0xe873588d5]))))) (.fork (.fork (.fork (.fork (.leaf 0x2b82ae02b7eadf2b7a)
      (.leaf 0x40f103837d4d6e34609b824dc8e0)) (.leaf 0xae5eb7b)) (.fork (.leaf 0x35a4d5f)
      (.leaf 0xae12b76a2c90b642c90943d80f5f3d60f563a04c7d31e0c72))) (.fork (.fork
      (.leaf 0x13a92ce4a5d) (.leaf 0x42d90b33dcce09376c9d7)) (.fork (.leaf 0x244d4275075)
      (.leaf 0x75b9d6c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3018c043008c00)
      (.leaf 0x1d6c59c5603)) (.leaf 0x21b159c5603)) (.fork (.leaf 0x3d4cba7) (.leaf 0x5879614)))
      (.fork (.fork (.fork (.leaf 0x38349d7) (.leaf 0x3dc8dec2cf8b3a28ac8b8))
      (.leaf 0x8be22ee8b922da3c14aca)) (.fork (.leaf 0x14a53c14ea1)
      (.leaf 0x1bba6ec1ba841d507140f0d6f347cba3)))) (.fork (.fork (.fork (.fork (.leaf 0x7bbdee9)
      (.leaf 0xf543464b9d2924a2a)) (.leaf 0x2ce79d1e733)) (.fork (.leaf 0x3834d1f)
      (.leaf 0x28c2a2ba74996ba4468c9ce0f3828dc5343cb28275c98e))) (.fork (.fork (.leaf 0x3abca75)
      (.leaf 0x2ce1a8a90b742c90a03d50dcf26b08e7)) (.fork (.leaf 0x19054255027)
      (.leaf 0xe873140c322eb4ba328c48dc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x42ad0a7)
      (.leaf 0xba72ceca3523848b8)) (.leaf 0x9c662e1)) (.fork (.leaf 0x1a673154bfb)
      (.leaf 0xa8ace09376c9d7))) (.fork (.fork (.leaf 0x1d85275c93f) (.leaf 0x174b)) (.fork
      (.leaf 0xa864f61) (.leaf 0x1a4d477518c3c34a56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15cd02e4099) (.leaf 0xf743da8e8137bcb3a2c709b4)) (.leaf 0x103a40c10264070a49))
      (.fork (.leaf 0x91bcdf1) (.leaf 0x108b3a18de2376cc7e315898f))) (.fork (.fork
      (.leaf 0x68fcac5) (.leaf 0x5f497d05f397cc)) (.fork (.leaf 0xb3f50b7)
      (.leaf 0x10133abce80))))))

/-- A part of `db6_5`. -/
def db6_5_199 : Bank ℕ :=
  .fork db6_5_197 db6_5_198

/-- A part of `db6_5`. -/
def db6_5_200 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e) (.leaf 0x1902262c927))
      (.leaf 0x28af48b51f9)) (.fork (.leaf 0x8bc4acd) (.leaf 0x29d8a5828e88b9))) (.fork (.fork
      (.fork (.leaf 0x1fff04440e1) (.leaf 0x3dd8f743dc8e8138389d6))
      (.leaf 0x58195fc57c95e84058bd9)) (.fork (.leaf 0x2a0f37c4dd1)
      (.leaf 0xe8a3a1cd142f70bd82f04bad28c48d7)))) (.fork (.fork (.fork (.fork (.leaf 0x5455513)
      (.leaf 0xefa3be0ac5)) (.leaf 0x9d5647d)) (.fork (.leaf 0x314cc3f)
      (.leaf 0x2a2aa8a25f0975a5d296ed09c37309d72660994))) (.fork (.fork (.leaf 0x28a526e4991)
      (.leaf 0x179b)) (.fork (.leaf 0x401cffd) (.leaf
      (words [0x3528ac9322480914, 0xcc352e9cba32b64a, 0xf103240a0d4e347, 0x55e3908b42050754,
      0x1bb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c0dee37b0dea)
      (.leaf 0xd4d3460b9c28a891624508c2)) (.leaf 0x6eb58dd)) (.fork (.leaf 0x14552f94bd1)
      (.leaf 0x27589b8239c8c8))) (.fork (.fork (.fork (.leaf 0x4bf4927) (.leaf 0x343cba7))
      (.leaf 0x7061c0e7011bfa40ecc00)) (.fork (.leaf 0x6ea4f09)
      (.leaf 0x103a40e103040a4bfa2924a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x28a8a29a8a4a28a8a0) (.leaf 0x40f4e8135b8d0f29248c3)) (.leaf 0xa876a13)) (.fork
      (.leaf 0x17d93804d4d) (.leaf 0x422106a3d80ddb31489d7272c9c826fc9b4262c8e6))) (.fork (.fork
      (.leaf 0x123d2cc4a59) (.leaf 0x106c41acf693d98e8037f8d183148b3c2ca0b1e2ba8acc)) (.fork
      (.leaf 0x41d506b) (.leaf 0x15d4469119e464118e4619180409502140590003fccea829cca61)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ef4bbb) (.leaf 0x10a126648e0))
      (.leaf 0x1783585d5c1)) (.fork (.leaf 0xde731ecba3) (.leaf 0x5d797544068be9))) (.fork (.fork
      (.fork (.leaf 0xc6926648c9) (.leaf 0xf61)) (.leaf 0x26b89a4266899023748be)) (.fork
      (.leaf 0x4bcce95)
      (.leaf 0x58855dc57495c83aacd4a347cd14314cc392fc0be62e8ca5f2954914230c8bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1bc46f09bc06ef9bbc) (.leaf 0x10143464ba62e74a4828d48b8))
      (.leaf 0x28b19d26717)) (.fork (.leaf 0xf77382cd15)
      (.leaf 0xae5ab94915cf72383ce0a2bb0ae22b609d7))) (.fork (.fork (.leaf 0x35b4a3b)
      (.leaf 0x13a1)) (.fork (.leaf 0x17a5427501b)
      (.leaf 0x107541c503c40c8d1f30d4ba72e70a3428ac8c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40fd039) (.leaf 0x383cd18343cb9c2cec8e0)) (.leaf 0x915e2ef)) (.fork
      (.leaf 0x18ff3154bf1) (.leaf 0x378c9a226388d7))) (.fork (.fork (.leaf 0x1ab3274c929)
      (.leaf 0xad)) (.fork (.leaf 0x274b3d7cf27) (.leaf 0x3124c3f2e748c9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x131f035c087) (.leaf 0xde33438c7829249a823808c2))
      (.leaf 0x59694f24e2922237a89b3)) (.fork (.leaf 0x8b64dc3)
      (.leaf 0x246c3d54e8737bcd0f3100aea2b308dc))) (.fork (.fork (.leaf 0x632cabb)
      (.leaf 0x520147e51f147a)) (.fork (.leaf 0xa87509f) (.leaf 0xc7b26bc8c2))))))

/-- A part of `db6_5`. -/
def db6_5_201 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29cca71) (.leaf 0x109526448e0))
      (.leaf 0x21af4e7d331)) (.fork (.leaf 0xa2fcb3b) (.leaf 0x51c94543a80a69))) (.fork (.fork
      (.fork (.leaf 0x2b8f0584131) (.leaf 0xe8131e08d7)) (.leaf 0x178e5e1177a5dc0d4f)) (.fork
      (.leaf 0xff33a2ce81) (.leaf 0xe873438bad2e74a4928c4915239c8d723248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x63ad8e9) (.leaf 0x7b292364880d7e2f00ba62e74a2a25148c2)) (.leaf 0x9d4e5e5))
      (.fork (.leaf 0x31fcc61) (.leaf
      (words [0xf315cc52275c8b8, 0xf743da8e08370cd, 0xbc62ee425106e41b, 0x9c725f0976a30e8,
      0xb72a2fa8b8a2ba8a, 0xae4eb90adea])))) (.fork (.fork (.leaf 0x2cd926d49af) (.leaf 0x1929))
      (.fork (.leaf 0x15b94075017) (.leaf 0x420507541c4f192f60bba2e70ad62950a4f28d4a2b23848bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c3cf0d) (.leaf 0xe803140c322e98b9c28a88d7))
      (.leaf 0x68e5a23)) (.fork (.leaf 0x177130e4be3) (.leaf 0x3fe0e902f00a58))) (.fork (.fork
      (.leaf 0x59cc9cb) (.leaf 0x3460d0e2e70a34)) (.fork (.leaf 0x23093d54f09)
      (.leaf 0x3a1cd1f2e8ca49230c8b8)))) (.fork (.fork (.fork (.fork (.leaf 0x2af40e1)
      (.leaf 0x4224c543140ba62bb8a2a)) (.leaf 0x2f78bd42f28bc02e888c3)) (.fork (.leaf 0x6ea4d6f)
      (.leaf 0xa28109737b0c663180c5c2c708e1))) (.fork (.fork (.leaf 0x15112ce4a67)
      (.leaf 0xbd22f40bce)) (.fork (.leaf 0x9785083) (.leaf 0x37e4d18)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31a8c683198c64) (.leaf 0xac7256c8b8)) (.leaf 0x690d771)) (.fork
      (.leaf 0x42dcc7d) (.leaf 0x974a46a37c49b2))) (.fork (.fork (.fork (.leaf 0xf73275c8dd)
      (.leaf 0x3140c322e98b9c28a88d7)) (.leaf 0xb3d2b8ca8928bc3d9cb34)) (.fork (.leaf 0x58c4eaf)
      (.leaf 0x407cbe5)))) (.fork (.fork (.fork (.fork (.leaf 0x231c8c6a3188c5a314)
      (.leaf 0xe81378cd0f2e748d7)) (.leaf 0xadee8ad)) (.fork (.leaf 0x4e4cdf5)
      (.leaf 0xadda8c4a2fa7418b610a64248e87382cddb347c9d7))) (.fork (.fork (.leaf 0x100b29aca4f)
      (.leaf
      (words [0x5c24f88d7230c8bf, 0xca67297ca4e28c49, 0xf70bc72ef8b9c29d, 0x23ba0ede3a84d0e2,
      0xffe3fd0ff23bf0ef, 0x4cc13124000]))) (.fork (.leaf 0x6a85033) (.leaf 0x3a54a61))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x121e487121a4861216)
      (.leaf 0xf553bc8ee83b80e0837f8d19343cb9c28d09d1272895c25208e1)) (.leaf 0x8bbe2e5)) (.fork
      (.leaf 0x1bc5312cc05)
      (.leaf 0x2b7aa8aa8a042dcf5e3d50e0c37b8ddb3730b3c2c80a3427208e7235c8b8))) (.fork (.fork
      (.leaf 0x8c049b5) (.leaf 0xd8d)) (.fork (.leaf 0xb3f4f75) (.leaf
      (words [0x4928eca2b27408bf, 0xe08357cbed2f9ca, 0xf0f703c14e87383, 0x7059c066fe17754,
      0x25f]))))) (.fork (.fork (.fork (.fork (.leaf 0x17e105840a3)
      (.leaf 0x42610964250f723a04c7826e08e1)) (.leaf 0x6eb9a4663797763c18acd)) (.fork
      (.leaf 0x97dce0d) (.leaf 0xdf837d4d192e748e1))) (.fork (.fork (.leaf 0x6eecad9)
      (.leaf 0x6ee9bb86ed9bb4)) (.fork (.leaf 0x527d1cf) (.leaf 0x815decb))))))

/-- A part of `db6_5`. -/
def db6_5_202 : Bank ℕ :=
  .fork db6_5_200 db6_5_201

/-- A part of `db6_5`. -/
def db6_5_203 : Bank ℕ :=
  .fork db6_5_199 db6_5_202

/-- A part of `db6_5`. -/
def db6_5_204 : Bank ℕ :=
  .fork db6_5_196 db6_5_203

/-- A part of `db6_5`. -/
def db6_5_205 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0x257894023848c3))
      (.leaf 0x178d47a5189)) (.fork (.leaf 0x1d792cc4aa5) (.leaf 0x8c9a3248c8a31e))) (.fork (.fork
      (.fork (.leaf 0x1a5f04440b9) (.leaf 0xf763dd0f563d50e8137b89d627509d226e49b626d08e1))
      (.leaf 0x6fe9a9264a97c23d48b1b)) (.fork (.leaf 0x9d5ce0b)
      (.leaf 0x3da8e813828df437bcd152e88b2827009b6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4cd5333) (.leaf 0x3d9cd192f68ba62920a2b23848d723088b8)) (.leaf 0x2cff8c8e2ff))
      (.fork (.leaf 0x1d7f) (.leaf 0x429d08c3c9ce87376cbad))) (.fork (.fork (.leaf 0x96cc999)
      (.leaf 0xf13)) (.fork (.leaf 0x119740bcff3) (.leaf 0x41b0d1f30e0c342eb4b9d2ba88c3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3568d583558d54) (.leaf 0x1eca48951b7))
      (.leaf 0x5e25775)) (.fork (.leaf 0x11dd30f4bbb) (.leaf 0x6a29a6c))) (.fork (.fork (.fork
      (.leaf 0x10a126648e7) (.leaf 0x17a442a509d3008c002e708c2)) (.leaf 0xe0c3808df837b8d19))
      (.fork (.leaf 0x5f5cf67) (.leaf 0x69517785dd908240a4c3d30c8be92e8cad82924a3528ac8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x923648b) (.leaf 0x3a04de2343c9bc26308d7))
      (.leaf 0xa2be8a1)) (.fork (.leaf 0x573cd5f)
      (.leaf 0xa8310a03d7cf583c9cddb275c9ac26a898b23808c3))) (.fork (.fork (.leaf 0x2974a53)
      (.leaf 0x148a52213123fc8ef23b78e8b3454bbd2b18a67297ca4e28c493e235c8bf)) (.fork
      (.leaf 0x1bdf427d03b) (.leaf 0x3b94ab1)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b44acf) (.leaf 0x362cb9c)) (.leaf 0x591d4df)) (.fork (.leaf 0x2c94b1b)
      (.leaf 0x1bc469718f45e30ae1))) (.fork (.fork (.fork (.leaf 0xac3257c8bf)
      (.leaf 0xf733a04dc527588d6)) (.leaf 0x9c5a5ae911a2de371498e)) (.fork (.leaf 0x4284e87)
      (.leaf 0xff52f74b9d)))) (.fork (.fork (.fork (.fork (.leaf 0x1a206879a1c6869a18)
      (.leaf 0x3aace9e3a38e8a3438a56235c8b9)) (.leaf 0x2b81978e5bd)) (.fork (.leaf 0xb364c7b)
      (.leaf
      (words [0xdb3118b24275c8dc, 0x8f233c10df837d0d, 0x1e0f5e3d58f543c9, 0x697690aa425908c4,
      0xb74a85275c9d2272, 0xae12])))) (.fork (.fork (.leaf 0x275c9b9) (.leaf 0x1937)) (.fork
      (.leaf 0x161141b5017) (.leaf 0x107f4078e873528d1f3140c4930e4ba62e8ca3524508bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3dacf67) (.leaf 0x19033718dc23460c5e3168bf92e70929))
      (.leaf 0x6ac5a9b)) (.fork (.leaf 0x1793315cbe9) (.leaf 0x4270dcc3190994))) (.fork (.fork
      (.leaf 0x17bf26ac919) (.leaf 0x106c3c10c342b300f3)) (.fork (.leaf 0x247f3d9cf0d)
      (.leaf 0x3a1cd1f3438ba72e8cad829248b8)))) (.fork (.fork (.fork (.fork (.leaf 0x3bd40e1)
      (.leaf 0x8b990b7422cd183438a35)) (.leaf 0x15cc51912fc465092b)) (.fork (.leaf 0x1c0537d4d69)
      (.leaf 0x376c9d7))) (.fork (.fork (.leaf 0x58c4a77) (.leaf 0x100a4021006)) (.fork
      (.leaf 0x9d2d08d) (.leaf 0x27589b823848c3))))))

/-- A part of `db6_5`. -/
def db6_5_206 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ad) (.leaf 0x5ed57a5))
      (.leaf 0x56f52ed)) (.fork (.leaf 0x247f2cbcad5) (.leaf 0x528933a))) (.fork (.fork (.fork
      (.leaf 0x244f049c0ff) (.leaf 0x425cf673a04e0c3808c782e988e1)) (.leaf 0x869a03e7b59d6e))
      (.fork (.leaf 0x2b7b37d4dd9)
      (.leaf 0x15be56e145651512ee4bb1186460101b40290002fa4bd82eb4ba228c48c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1660597965c5969658) (.leaf 0xf773dace0e37f8d192e74a34))
      (.leaf 0x9196455)) (.fork (.leaf 0x25b53194c47) (.leaf 0x3da8f5d3d58dec2c708dd))) (.fork
      (.fork (.leaf 0x2a0d26d4997) (.leaf 0x25b7)) (.fork (.leaf 0x4e4cfff)
      (.leaf 0x10753fd0eae3a30c3f2f48a54293ca3523848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3a40e8e3a30e8a) (.leaf 0x3ddcea23a60e0b37f89d7272c8b8)) (.leaf 0x1eeb65258bb))
      (.fork (.leaf 0x15c52fb4bd9) (.leaf 0x1aa46a69033))) (.fork (.fork (.fork (.leaf 0x4ebc9d5)
      (.leaf 0xd8b)) (.leaf 0x97da5ec978a5d84204c4c)) (.fork (.leaf 0x1d853ddcedf) (.leaf
      (words [0x1e245091223748bf, 0xae22b60a4928ac9, 0xfd8be82e9cba32bb, 0xd343cc5030d0c322,
      0x8240e8d5f355cd4, 0x9bc06ed9bae6ea1, 0x6f31bc66f]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xa8aea29) (.leaf 0x3a04d0f)) (.leaf 0xae16b73)) (.fork (.leaf 0x19113744d59)
      (.leaf 0xae12b7a3bf0ef83b78eda37d4d0f271c999))) (.fork (.fork (.leaf 0x4daca5d)
      (.leaf 0xe873824ddb31c09d7)) (.fork (.leaf 0x8c9506f) (.leaf 0x6489903)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec) (.leaf 0x407ca48))
      (.leaf 0x1bcd58b55df)) (.fork (.leaf 0xf1b312cbad) (.leaf 0x3158c382e8c8c8))) (.fork (.fork
      (.fork (.leaf 0x37949af) (.leaf 0x42d9095)) (.leaf 0x6fc1be66f71bd2)) (.fork
      (.leaf 0x514ce9f) (.leaf 0x18e957214ac4d11190356091d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x75f5d79) (.leaf 0x4264e0b3460b9d2924a2a275c9b5)) (.leaf 0x2b739ce6729)) (.fork
      (.leaf 0x10a7375cd19) (.leaf 0x25f337dcddb2ce0ad5275c98b))) (.fork (.fork
      (.leaf 0xe0f2ceca3b) (.leaf 0x375c9a3)) (.fork (.leaf 0x18df41c5029)
      (.leaf 0x10943a1cd1f26388c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x425d095)
      (.leaf 0xd192ceca3527508b8)) (.leaf 0x979631b)) (.fork (.leaf 0x1a55311cbfb)
      (.leaf 0x246691724529120f10))) (.fork (.fork (.leaf 0x257c941) (.leaf 0x1469)) (.fork
      (.leaf 0xa2fcf77) (.leaf 0x1a546919a425e29788571118c41dcf1a3c40f053120c3f2fd8be82e9ca56))))
      (.fork (.fork (.fork (.fork (.leaf 0x14e104c4091)
      (.leaf 0xb3eacf6b3d2cf2ae42a28a892a223dd0f583d58e8137e0dc22ce8b2e2c80998))
      (.leaf 0x3018bfc2fc8be82eb0a31)) (.fork (.leaf 0x911cdc7) (.leaf 0x9d58e87376c98f))) (.fork
      (.fork (.leaf 0x6534b3d) (.leaf 0x59d167259c166e)) (.fork (.leaf 0xb3ad0b5)
      (.leaf 0x4058ff834648e1))))))

/-- A part of `db6_5`. -/
def db6_5_207 : Bank ℕ :=
  .fork db6_5_205 db6_5_206

/-- A part of `db6_5`. -/
def db6_5_208 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc931) (.leaf 0x25c9695d903))
      (.leaf 0x247148a51df)) (.fork (.leaf 0x2b84acd) (.leaf 0xade2b76add2b72))) (.fork (.fork
      (.fork (.leaf 0x1e7903cc0d7) (.leaf 0x3dd0f723d58e813830dcd31e0ba627509d227409b823848c2))
      (.leaf 0x11c646f11b246a0bbf)) (.fork (.leaf 0x28c3383cdc9) (.leaf 0x3dc0bed2cf0b29)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14e453894e053794dc)
      (.leaf 0x75b0f673828e0037f8d943464ba62cec8b8)) (.leaf 0x9ce646f)) (.fork (.leaf 0x8c3cc35)
      (.leaf 0x42710983c20e87376cdc33148c342eb48dc))) (.fork (.fork (.leaf 0x28a126d498b)
      (.leaf 0x1d25)) (.fork (.leaf 0x121b42dcff9)
      (.leaf 0x6ed908140c9028347cc352e9cae32b54a2b24d893424c891423848c9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3770dda3760dd6) (.leaf 0xf743dc0dec29209d323588b8)) (.leaf 0x69758ed))
      (.fork (.leaf 0x1355312cbc9) (.leaf 0xb3c28b83d9cb30))) (.fork (.fork (.fork
      (.leaf 0x48f49cb) (.leaf 0xf583010ba728ac8c2)) (.leaf 0x652193e64d192a409cbec)) (.fork
      (.leaf 0x6a94f6b) (.leaf 0x1ba86928f223c20e803560d503538c472fd8ba62e8ca352458914)))) (.fork
      (.fork (.fork (.fork (.leaf 0x274a9d227469d12742) (.leaf 0xe81343c8e0)) (.leaf 0xb3eea2b))
      (.fork (.leaf 0x5e54d51) (.leaf 0x4050df52e749cb))) (.fork (.fork (.leaf 0x485ca59)
      (.leaf 0x10a93824e02376cd1931c09d7)) (.fork (.leaf 0x804d09d)
      (.leaf 0x103c40e103240a101e4069016401cff53a60a582958a3528c48b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cf4b3b) (.leaf 0x10b7378cd18)) (.leaf 0x545d503)) (.fork
      (.leaf 0xdc7317cba3) (.leaf 0x4cc93143ff8bc7))) (.fork (.fork (.fork (.leaf 0x25748c9)
      (.leaf 0xe812e9cb9c)) (.leaf 0x9d725f49232324382c9d4)) (.fork (.leaf 0x4874e91)
      (.leaf 0x3528d1f3450c532f98be42e8caed24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b926e41b8e6e31b8a) (.leaf 0xf2437649a026548b9)) (.leaf 0x9cbe719)) (.fork
      (.leaf 0xf5937b4d15) (.leaf 0x8c310b7423906d34649b826b098e26308d6))) (.fork (.fork
      (.leaf 0x2c6ca2b) (.leaf 0x2cf9)) (.fork (.leaf 0x1789420501d) (.leaf 0x41bcc35))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x409d025) (.leaf 0x40ccbf7)) (.leaf 0x7b55ecb)) (.fork
      (.leaf 0x18ed3124bf1) (.leaf 0x376cdc32b7c98a))) (.fork (.fork (.leaf 0x1a752654927)
      (.leaf 0xea5)) (.fork (.leaf 0x27413d5cf25) (.leaf 0x63718da30dcbf1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1235056407b) (.leaf 0x3a04d182cfca48)) (.leaf 0x1630532136047e098f)) (.fork
      (.leaf 0x219d37c4d97) (.leaf 0x9d58f673d60e873828e03376cb1f292498f))) (.fork (.fork
      (.leaf 0x5f4cb29) (.leaf 0x4e4138e4e3138a)) (.fork (.leaf 0x42cd09f) (.leaf 0xe0b2cfca34))))))

/-- A part of `db6_5`. -/
def db6_5_209 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2964a57) (.leaf 0x27048e0))
      (.leaf 0x4c75313)) (.fork (.leaf 0x275b2cecaeb) (.leaf 0x465918c3a28a53))) (.fork (.fork
      (.fork (.leaf 0x2a09050c127) (.leaf 0x3a04e0c31e0ba627509b6)) (.leaf 0x58a161e585160a))
      (.fork (.leaf 0x2cff382cde7) (.leaf 0x106a3a1cd1f3128bd92f00a4f23988c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17e65f917e25f817de) (.leaf 0xf5c3d50df53460d0f2e98b3c2924a34275c8b8))
      (.leaf 0x922647f)) (.fork (.leaf 0x9d2cc57) (.leaf 0x3dd0ddb370cc342e709d7))) (.fork (.fork
      (.leaf 0x2b85271c9a1) (.leaf 0x2725)) (.fork (.leaf 0x542d00b)
      (.leaf 0x3aa0e87347cd0e30d4bd82ee8a4f28ac93324508e123748bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3bfcefb) (.leaf 0x40f10323018bf02e9cb9c28ac914)) (.leaf 0x6f15a55)) (.fork
      (.leaf 0x2fe4be5) (.leaf 0xae4ab7442a4c70))) (.fork (.fork (.fork (.leaf 0x5774937)
      (.leaf 0x274893c)) (.leaf 0xb3facf4b3aace042ccc7e)) (.fork (.leaf 0x23013d4cf05)
      (.leaf 0x6ef9bb663e17865df95ce46350783c88f083c10d0f3148c3f2b84ad529248dd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x25540e1) (.leaf 0x101d355cd183438a4828d4a2a24508b8))
      (.leaf 0x29c0a662970a5228d08b9)) (.fork (.leaf 0x1a9d37d4d5f)
      (.leaf 0xae110aa3a04dec3788ddb2e70b3c2ce89d726a0996265098a))) (.fork (.fork (.leaf 0x53a4a67)
      (.leaf 0xa6a29a0a66)) (.fork (.leaf 0x25bd429d081) (.leaf 0xf27314cba6)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x315cc55) (.leaf 0xa5d29608b8)) (.leaf 0x63b578d)) (.fork
      (.leaf 0x4234c57) (.leaf 0x272296ea4528ba8dcf))) (.fork (.fork (.fork (.leaf 0xf5526e48dd)
      (.leaf 0x108f3148a48)) (.leaf 0xb39ab7ea85a8ae3d74b26)) (.fork (.leaf 0x160f3c1ceaf)
      (.leaf 0x10293a00d1f3010bf72e98ba328d4a2b230c8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x22f48bca2f08bba2ec) (.leaf 0xf593a04de3343cb9d26d48d7)) (.leaf 0xa8ae8bf)) (.fork
      (.leaf 0x4c54d75) (.leaf 0x274e9d2cc50))) (.fork (.fork (.leaf 0x3ddcb3d)
      (.leaf 0x13304c48f693bf0ede3b70e013454aa4297ca4e28ac95c24f893c235c8bf)) (.fork
      (.leaf 0x1a67423d031) (.leaf 0x2aa4a2b253893d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x478d1df) (.leaf 0xf673d7cf553bf0e01364cd7226fc9b9256093a)) (.leaf 0x28ad8c462d9))
      (.fork (.leaf 0x1bb130d4c07) (.leaf 0x3824ddb275c8e1235c8b9))) (.fork (.fork
      (.leaf 0x8b6498d) (.leaf 0x1769)) (.fork (.leaf 0xb384f57) (.leaf
      (words [0x2b24c891423208bf, 0x8bad2e74ad52924a, 0x47cd14343cc4a301, 0x13dc0f0f3c10e873,
      0x1bc]))))) (.fork (.fork (.fork (.fork (.leaf 0x177b03fc0a3)
      (.leaf 0x3dd0f563a04c783190b1c275c9b4)) (.leaf 0x6e09a1a62c974a3b68aa9)) (.fork
      (.leaf 0x9784df9) (.leaf 0x3830e0237e0dee2e748e1))) (.fork (.fork (.leaf 0x6e7cac7)
      (.leaf 0x1a7a69e1a74)) (.fork (.leaf 0x5195197) (.leaf 0x1ecb26d4951))))))

/-- A part of `db6_5`. -/
def db6_5_210 : Bank ℕ :=
  .fork db6_5_208 db6_5_209

/-- A part of `db6_5`. -/
def db6_5_211 : Bank ℕ :=
  .fork db6_5_207 db6_5_210

/-- A part of `db6_5`. -/
def db6_5_212 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23248c3) (.leaf 0x6f8d7a5))
      (.leaf 0x1a6747dd199)) (.fork (.leaf 0x20412ca4abb) (.leaf 0x9c627169c52710))) (.fork (.fork
      (.fork (.leaf 0x1bf104e40c1) (.leaf 0x10b24274e8131e88e1)) (.leaf 0x2578954252894023988c3))
      (.fork (.leaf 0x28a937b4dc9) (.leaf 0xf753454bac293c8dd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x515d455) (.leaf 0x2c94ac12aa0aa6)) (.leaf 0x974e46b)) (.fork (.leaf 0x315cc39)
      (.leaf 0x429ce0b376cdc3347cc462b548dc))) (.fork (.fork (.leaf 0x9c9c99f) (.leaf 0x1a5f))
      (.fork (.leaf 0x471cff5) (.leaf 0xe87347ca4923748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3608d8035f8d7c) (.leaf 0x7b7dd6c)) (.leaf 0x5f657c5)) (.fork (.leaf 0x48fcbbf)
      (.leaf 0x25ce97125ba96c0f19))) (.fork (.fork (.fork (.leaf 0x467492b)
      (.leaf 0x3438ba72e708c2)) (.leaf 0x4eb93a44e693903ffcbca)) (.fork (.leaf 0x64ccf5d) (.leaf
      (words [0xe62b54a4928d48b8, 0xc063010c002fe8b, 0xa1cc52311cc3f30e, 0xe5dc108a40b901a3,
      0x695177]))))) (.fork (.fork (.fork (.fork (.leaf 0x97b65eb) (.leaf 0x3744ae82b2899f))
      (.leaf 0xae16a23)) (.fork (.leaf 0x3554d4b) (.leaf 0x9c8a72096ea5b88baa2e8373c998))) (.fork
      (.fork (.leaf 0x11c72b1ca55) (.leaf 0xde43788dc63710a35)) (.fork (.leaf 0x707503d) (.leaf
      (words [0x3424c8918239c8b9, 0x50133fd0bf02ef09, 0xe90274091020407, 0x8464118e46191804,
      0x466919]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c84b1b)
      (.leaf 0x254c8c2)) (.leaf 0x5265483)) (.fork (.leaf 0xd5f2fdcb9d) (.leaf 0x70417d83da0b31)))
      (.fork (.fork (.fork (.leaf 0xba7235c8c3)
      (.leaf 0x979231e8c64f6b3a04e0c3804c342cec9d027288e1)) (.leaf 0x9cea5d291aa30237b49b2)) (.fork
      (.leaf 0x467ce8d) (.leaf 0x42310823ffcc5030c8bc72eb4ba328c48c8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x69c5a6b) (.leaf 0x165d404cffd3fe4ff63dc8d192f78bdb2f38bbc2c80a34274c8b9))
      (.leaf 0x97ae5db)) (.fork (.leaf 0xee135d4d15) (.leaf 0x9d2a7489c98f263c88df4376c9d7)))
      (.fork (.fork (.leaf 0x2fc4a31) (.leaf 0x13a7)) (.fork (.leaf 0x59f5017)
      (.leaf 0x41e4e873478c3f2f68bd82ee8b9c29c88e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4004fff) (.leaf 0x17ab)) (.leaf 0x2b7b701dbe7)) (.fork (.leaf 0x300cbef)
      (.leaf 0xae110b242a10943dd0f603d58e81))) (.fork (.fork (.leaf 0x63b491d)
      (.leaf 0xf723828b3a2748161)) (.fork (.leaf 0x25f53ddcf1b) (.leaf
      (words [0x2b24c091e24488dd, 0xaea2b88ad82924a, 0x43cc4a3100bad2bb, 0x735bcd573534d1f3,
      0xbc06ef9bb66ea0e8, 0x6f19]))))) (.fork (.fork (.fork (.fork (.leaf 0x1183028c07b)
      (.leaf 0x3d54e813460b3b29209d5)) (.leaf 0x57e14904ca11c03620951)) (.fork
      (.leaf 0x1d873834d77) (.leaf 0x3d50def2b84ad7))) (.fork (.fork (.leaf 0x5dc4ad1)
      (.leaf 0x48011fe47f11f8)) (.fork (.leaf 0xa2a5097) (.leaf 0x423907034608e1))))))

/-- A part of `db6_5`. -/
def db6_5_213 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x274c9d1) (.leaf 0x10213534d18))
      (.leaf 0x59bd39d)) (.fork (.leaf 0x25e52cbcae3) (.leaf 0x14fa4e489c1))) (.fork (.fork (.fork
      (.leaf 0x2713046c111) (.leaf 0x10973dccba7)) (.leaf 0x3158c4c3108c382e8c8c8)) (.fork
      (.leaf 0x2cdd37b4de3) (.leaf 0x147451c91a44679039301cbde2e74a3123248bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e2d787) (.leaf 0x3ddcf693a04e012e98b312b00a34275c8b8))
      (.leaf 0x2b97922e455)) (.fork (.leaf 0x27153174c53)
      (.leaf 0x2b7aa2e10b642d0f693830dee376cd1931e0b3c2ca0b1e2924a3b))) (.fork (.fork
      (.leaf 0x2a25272c999) (.leaf 0x12f)) (.fork (.leaf 0x147140e5007)
      (.leaf 0x107f41dceae3a78e8c2b5ca54293ca3523848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3abcea9) (.leaf 0xf703d48c002f88ba72924a2a)) (.leaf 0x63ed8ed)) (.fork
      (.leaf 0x161530f4bd9) (.leaf 0x97ca5d441fcc48))) (.fork (.fork (.fork (.leaf 0x54049c1)
      (.leaf 0x160457f95fa57e15e6578122e3ff8e012f1cb2823808d7)) (.leaf 0xa8a2a1ea852a0a427cc64))
      (.fork (.leaf 0x21af3d9cef9) (.leaf 0x3c8cf033a88e95)))) (.fork (.fork (.fork (.fork
      (.leaf 0xae56b93) (.leaf 0xf66382cdfe2cf09d7272c8b8)) (.leaf 0xb3d6ce1)) (.fork
      (.leaf 0x692cd61) (.leaf
      (words [0x3a2cc89d726548e1, 0xcc7e31e8c722cf0b, 0x2c90943a04ddb347, 0xeb3da8a042d90b44,
      0x2cf])))) (.fork (.fork (.leaf 0x51aca6b) (.leaf 0xc7e3180a30)) (.fork (.leaf 0x246742dd077)
      (.leaf 0x8691d6c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30d4c33)
      (.leaf 0x101729cca48)) (.leaf 0x273d598562f)) (.fork (.leaf 0x4054bdf)
      (.leaf 0x18ec6388d59))) (.fork (.fork (.fork (.leaf 0x24c48d7) (.leaf 0x7619d68))
      (.leaf 0x973a5c496ea5b03c5cae4)) (.fork (.leaf 0x5394ea3) (.leaf
      (words [0xcc2954a3524a88c3, 0x8be22f68ba32ba8a, 0x10c002fdcbf02f9, 0x23c58eab347cc353,
      0x7140f1028405901, 0x15dc57595c841d5]))))) (.fork (.fork (.fork (.fork (.leaf 0x815e051)
      (.leaf 0x58c1095405ceac3aa0e803184bdc2f60ba6)) (.leaf 0x9d4673d)) (.fork (.leaf 0x471cd93)
      (.leaf 0xadea8be9d265f03dcce0f376cad4275c98e))) (.fork (.fork (.leaf 0x3bfcac5)
      (.leaf 0x51e931235c893e)) (.fork (.leaf 0x688d02f) (.leaf 0x22ee8b90aca))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1192464118e463118a) (.leaf 0x3d70ee03a04e0c2e98b3b26e48b8))
      (.leaf 0x9d5e31f)) (.fork (.leaf 0x1a8b31ecbf9) (.leaf 0xc662e98b9c28a8995))) (.fork (.fork
      (.leaf 0x256494f) (.leaf 0xd83)) (.fork (.leaf 0xaddcf59)
      (.leaf 0xd1f343cc072e98b9d2924a2b24c8914)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1633046c099) (.leaf 0x42590933a04c7831689d6)) (.leaf 0x119e465118a4600a57)) (.fork
      (.leaf 0x9234e0f) (.leaf 0xf093a18ddb373c98f))) (.fork (.fork (.leaf 0x6954adf)
      (.leaf 0x63a98e863918e2)) (.fork (.leaf 0x4d151dd) (.leaf 0xff52964a48))))))

/-- A part of `db6_5`. -/
def db6_5_214 : Bank ℕ :=
  .fork db6_5_212 db6_5_213

/-- A part of `db6_5`. -/
def db6_5_215 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264498d) (.leaf 0x1903378cd57))
      (.leaf 0x491d229)) (.fork (.leaf 0x23272cfcacd) (.leaf 0x51492ea3528919))) (.fork (.fork
      (.fork (.leaf 0x218504c40e9) (.leaf 0x2e98a2a27589b7)) (.leaf 0x68e9a306899a1c40c0bf9))
      (.fork (.leaf 0x2a1f37fcdcd) (.leaf 0x3a04ba6293ca3528a88e123088bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15de57715da57615d6) (.leaf 0x10322e9cb9c28ac8e023088b8))
      (.leaf 0x28af91ce443)) (.fork (.leaf 0x245531bcc3f) (.leaf 0x10aa42590953a04c722e9ca4e)))
      (.fork (.fork (.leaf 0x28b9272498d) (.leaf 0x2713)) (.fork (.leaf 0x12fb40a5001)
      (.leaf 0x106a3abce8c3a1cd1f3128bd9293ca3a23988c9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37dcdf5) (.leaf 0x27108b610b73788ddb3708d182e709ae26288b9)) (.leaf 0x6f158f5))
      (.fork (.leaf 0x5254bd3) (.leaf 0x1516543150253e1009))) (.fork (.fork (.fork
      (.leaf 0x4cdc95d) (.leaf 0x2e74a2a)) (.leaf 0x86fa1b486aa1a0)) (.fork (.leaf 0x7014f5d)
      (.leaf 0x6908f263c10e873564d1530d0ba6)))) (.fork (.fork (.fork (.fork (.leaf 0xa2ee8b7)
      (.leaf 0x4249027371cd182fbc91d)) (.leaf 0xa8aea1d)) (.fork (.leaf 0x18c7361cd55) (.leaf
      (words [0x522e8c9d7262c8e6, 0x8f6a3d80ddb347cc, 0xc010aa428108841a, 0x8975246c8c6630c8,
      0x2b749d1273])))) (.fork (.fork (.leaf 0x4bcca5d) (.leaf
      (words [0x6f319cc3930d09d7, 0xe813824ddb31fcc, 0x23108a4208f733c1, 0x68ba22de8b610944,
      0xae4ea298bf22f]))) (.fork (.leaf 0x22e7427d06d) (.leaf 0x3a18a56293ca3528c48b9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f24bc7) (.leaf 0x106d2b30a4828d0a2a))
      (.leaf 0x18e558555c5)) (.fork (.leaf 0xe9f2f3cba7) (.leaf 0x6e59b8c40e0c07))) (.fork (.fork
      (.fork (.leaf 0x353c919) (.leaf 0xbdd)) (.leaf 0xde43768dd03718d0f)) (.fork
      (.leaf 0x133d3c14e97)
      (.leaf 0x698978a5e0177651c907f41dd06d4070ff43aa0ea23558d4a2ef0a7324548bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6fa5be7) (.leaf 0x2e74a35)) (.leaf 0x28c79d76717)) (.fork
      (.leaf 0x102f357cd19) (.leaf 0x9d2a7489c9cf223828ddb2b609d7))) (.fork (.fork
      (.leaf 0xd972b0ca3b) (.leaf 0x2049)) (.fork (.leaf 0x5f1d021) (.leaf 0xe87347cc47293ca2b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x41c506d) (.leaf 0xf732cec8b8)) (.leaf 0x91f6319))
      (.fork (.leaf 0x64ccbed)
      (.leaf 0x2b91adce8c591ad0823dcce873824ddb3710d183184b1d2b88ad8275c990))) (.fork (.fork
      (.leaf 0x6f1c933) (.leaf 0x145f)) (.fork (.leaf 0x275d3dd4f25)
      (.leaf 0xe87347cba72ba8a4924508b8)))) (.fork (.fork (.fork (.fork (.leaf 0x1397053c087)
      (.leaf 0xf603d70f583d50e813808dec2c90b202c708e0)) (.leaf 0x59b95064e7923637f89c9)) (.fork
      (.leaf 0x8bdcde7) (.leaf 0x97de3228c7906c3ddcf043a1cd18343cc3c2b78ad428ec8b8))) (.fork (.fork
      (.leaf 0x63a4ad9) (.leaf 0x540950053f14fa)) (.fork (.leaf 0xaded0a7) (.leaf 0x24ac8b8))))))

/-- A part of `db6_5`. -/
def db6_5_216 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a9caa5) (.leaf 0x268c8d6))
      (.leaf 0x4dd5363)) (.fork (.leaf 0xa8bcb3f) (.leaf 0x68698b23b68aa9))) (.fork (.fork (.fork
      (.leaf 0x58c14f) (.leaf 0x42cd0984258f733824d0e27589d4267c997))
      (.leaf 0x6989a586939a44357c928)) (.fork (.leaf 0x10113aa4e81)
      (.leaf 0x3c80f023a84e873454bad29a48dc)))) (.fork (.fork (.fork (.fork (.leaf 0x6425903)
      (.leaf 0xded2e98b9d28a88c2)) (.leaf 0x28c397ce5ad)) (.fork (.leaf 0xa2fcc5f)
      (.leaf 0x9ce0f703d70f093a04df0343cc543148c4030f8b9d28ec9b8))) (.fork (.fork
      (.leaf 0x2ceb26fc9af) (.leaf 0x273b)) (.fork (.leaf 0x15cf40bd011)
      (.leaf 0x6989a443588928))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c8cf21)
      (.leaf 0x42050772e98b9d28a88c2)) (.leaf 0x6955a43)) (.fork (.leaf 0x177930d4be9)
      (.leaf 0x40b8d5e2fd8926))) (.fork (.fork (.leaf 0x2474913) (.leaf 0xffc3a50bc42970087))
      (.fork (.leaf 0x231f3dccf07) (.leaf 0x103a40c10293578bf62924a2b24c48e1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2ff40b9) (.leaf 0xe813460a4828d48b8)) (.leaf 0x40410063ff0ff234608e1))
      (.fork (.leaf 0x6f1cd6b) (.leaf 0xa30a8be3dc8e0b37f8de63464d0f28e89d7272c8bf))) (.fork (.fork
      (.leaf 0x575ca77) (.leaf 0xd623580d5e)) (.fork (.leaf 0x2715426508f) (.leaf 0x425ce80))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ecc79) (.leaf 0x1eca2cecab9))
      (.leaf 0x698d793)) (.fork (.leaf 0x118f2fbcbbd) (.leaf 0x97c248838249d0))) (.fork (.fork
      (.fork (.leaf 0x101d24648e7) (.leaf 0xae42a283dd8f7034389d6))
      (.leaf 0xb3eab92a8aa8c23dccb3a)) (.fork (.leaf 0x5d24ee1)
      (.leaf 0x1ba9692108240a4c342b80a49)))) (.fork (.fork (.fork (.fork (.leaf 0x9126443)
      (.leaf 0x27269c70ae8)) (.leaf 0xae4e8c3)) (.fork (.leaf 0x5194d63)
      (.leaf 0x3720dc63708d1f2e8c990))) (.fork (.fork (.leaf 0x2b04a49)
      (.leaf 0x59d965857f95e04040ffe3fd0eaa3aa4e872f64bc72c80a7729388bf)) (.fork
      (.leaf 0x1ba941c503b) (.leaf 0x97c248838309d0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4bb52eb) (.leaf 0x21a14e353344cc8f553be4e98)) (.leaf 0x2b738c062f1)) (.fork
      (.leaf 0x1bd93184c03) (.leaf 0xf5737c09b8))) (.fork (.fork (.leaf 0x9124991) (.leaf 0x1a31))
      (.fork (.leaf 0x3dccf5f) (.leaf 0x40f0c042fb4be92924a2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18f104240af) (.leaf 0x3dacb2f)) (.leaf 0x6f01a5863c17883c60adf)) (.fork
      (.leaf 0x9cacddb) (.leaf 0x4050e0337d4b9d))) (.fork (.fork (.leaf 0x6f3caed)
      (.leaf 0x7501d3e74f1d38)) (.fork (.leaf 0x576d1a3) (.leaf 0x1d6d59c55e5))))))

/-- A part of `db6_5`. -/
def db6_5_217 : Bank ℕ :=
  .fork db6_5_215 db6_5_216

/-- A part of `db6_5`. -/
def db6_5_218 : Bank ℕ :=
  .fork db6_5_214 db6_5_217

/-- A part of `db6_5`. -/
def db6_5_219 : Bank ℕ :=
  .fork db6_5_211 db6_5_218

/-- A part of `db6_5`. -/
def db6_5_220 : Bank ℕ :=
  .fork db6_5_204 db6_5_219

/-- A part of `db6_5`. -/
def db6_5_221 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x1d6d271c959))
      (.leaf 0x469d189)) (.fork (.leaf 0x1d672c84aa7) (.leaf 0x8bfa2fc8bea2f6))) (.fork (.fork
      (.fork (.leaf 0x1a3703a40b9) (.leaf 0x42710943dd0f733d84e0e3824dda31709d626f49a2))
      (.leaf 0x6f79a7664397a6)) (.fork (.leaf 0x9d2cdf9) (.leaf 0xd4c24508e023088b8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4c8d321) (.leaf 0xe033800bdb23848c2)) (.leaf 0x2cfb8c8e2fb))
      (.fork (.leaf 0x705cc05) (.leaf 0x429cf73376cdc334609d726288dc))) (.fork (.fork
      (.leaf 0x922c9d3) (.leaf 0xfd)) (.fork (.leaf 0x118d4094ff3) (.leaf 0xe87347cae129248b8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0x7bbdeca)) (.leaf 0x6fdd7bf))
      (.fork (.leaf 0x471cbc1) (.leaf 0x14dc5348ea3))) (.fork (.fork (.fork (.leaf 0x109526448e7)
      (.leaf 0x7071ab45f910273d60f523834bee)) (.leaf 0x2cf8b342ca8b202924a30)) (.fork
      (.leaf 0x5e3cf27) (.leaf
      (words [0x3524c891924508bf, 0xbe42e8cade2924a, 0x5a8d4e347cc022fa, 0x45e5178e40a501e3,
      0xbba6ec1ba86999a5, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0x248e923248a9222486) (.leaf
      (words [0xae265498c235c8b8, 0x4dd0370cd0f31c09, 0x2810a93dd0f563a0, 0x4a88a8baa2e28a6a,
      0xadeaa2]))) (.leaf 0xb3c68b9)) (.fork (.leaf 0x544ce0b)
      (.leaf 0x28be9c7d0aa3d7cf583c9ce80376cd1f275c8e0))) (.fork (.fork (.leaf 0x2c7ca4f)
      (.leaf 0x57f95e03ff8ff43a78e993a1cd0e2f38bc72e98b9c2c78b1c29dca4e26d08bf)) (.fork
      (.leaf 0x1bcb422d03b) (.leaf 0x2b1caad28ac95b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b40ace2b30aca) (.leaf 0x3bf8ee03a04ba6)) (.leaf 0x57cd483)) (.fork
      (.leaf 0xb3bcb2f) (.leaf 0x1bba69498ea5e08ad7))) (.fork (.fork (.fork (.leaf 0xaa525048bf)
      (.leaf 0x2cdeb362a12a83aa0c3da8f613828dec375cdc53464b30)) (.leaf 0x6f21bbe6ed1baa35bc930))
      (.fork (.leaf 0x10833c6ce87) (.leaf 0x4094e872fbcbc12958a52293ca31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x194e653194a6521946) (.leaf 0xe813464b9d28d48d7)) (.leaf 0x973e5bd)) (.fork
      (.leaf 0xadecc6f) (.leaf 0x272642d10a042590944224f243c80a49))) (.fork (.fork
      (.leaf 0x2cff274c9af) (.leaf 0x1397)) (.fork (.leaf 0x57e5013)
      (.leaf 0x420507540f10324078e803528d1f3450ba62e8ca3524508bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3d84f5d) (.leaf 0x3a00a4828d4a2a)) (.leaf 0x25ab69b5a55)) (.fork
      (.leaf 0x178f314cbe7) (.leaf 0x4228f223148aea))) (.fork (.fork (.leaf 0x5e3c919)
      (.leaf 0xee435f0aac25100d7)) (.fork (.leaf 0x24713d5cf11)
      (.leaf 0xe873560d1f3438c462e9cba32b88ad829248b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3814159) (.leaf 0xe813460ba62b30a3526848b8)) (.leaf 0x571945e4bd918e355891f)) (.fork
      (.leaf 0x1bf5379cd6d) (.leaf 0xde526b89a8))) (.fork (.fork (.leaf 0x162f2bbca73)
      (.leaf 0xf1a3c60f16)) (.fork (.leaf 0x273742cd08f) (.leaf 0x10993714d18))))))

/-- A part of `db6_5`. -/
def db6_5_222 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49a9) (.leaf 0x2b7b5f3d7a4))
      (.leaf 0x541539d)) (.fork (.leaf 0x24732ca4ad5) (.leaf 0x57b91b635f8947))) (.fork (.fork
      (.fork (.leaf 0x231505640f3) (.leaf 0xe813830dfe2e98b9c27509d226d88d6))
      (.leaf 0x21848071eb47530c73)) (.fork (.leaf 0x2b7737c4ddb) (.leaf
      (words [0x4928c493324a48c9, 0x4bd82ee8bad2e88a, 0xa00d683580c012fe, 0xa40b901c40290003,
      0x2ee4bb1186460103, 0x15be56e14565151]))))) (.fork (.fork (.fork (.fork (.leaf 0x5895621)
      (.leaf 0xd192e70b3b2b1c8b8)) (.leaf 0x2a1991e6453)) (.fork (.leaf 0x25ab316cc47)
      (.leaf 0x3dd0f723da8dec2cf8b3a28ac8bf))) (.fork (.fork (.leaf 0x28c7274c991) (.leaf 0x1d43))
      (.fork (.leaf 0x134941e5001)
      (.leaf 0x108e41d4eaf3a5ce8b3a1cd1f3438bd82ee8ae1293ca2b23848bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x383ce0b) (.leaf 0x40e8c043008c002e708c2)) (.leaf 0x62f58b3)) (.fork
      (.leaf 0x5444bcf) (.leaf 0x194e651193a64c1027))) (.fork (.fork (.fork (.leaf 0x4e8c9cb)
      (.leaf 0x3fdca48)) (.leaf 0x97d25ea97825d641fcc4a)) (.fork (.leaf 0x1d6f3d7cedd)
      (.leaf 0x6efdbb1420906d40f103a)))) (.fork (.fork (.fork (.fork (.leaf 0x2a24a88aa20a87aa1c)
      (.leaf 0x3a04d0f2e989d2)) (.leaf 0xb3deb95)) (.fork (.leaf 0x63d4d59)
      (.leaf 0xe0b2ce8a4f28ec8b8))) (.fork (.fork (.leaf 0x133d2b34a5f)
      (.leaf 0xadd2b7242c109c3d78f543824ded343cc7826e08d7)) (.fork (.leaf 0x8c05071)
      (.leaf 0x5e997a4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be3)
      (.leaf 0x3744d0e)) (.leaf 0x1bb7585d5db)) (.fork (.leaf 0xf0930d4bad) (.leaf 0x8141ee8)))
      (.fork (.fork (.fork (.leaf 0x372498f) (.leaf 0x42a10a6)) (.leaf 0x5ee17ae5e9179a)) (.fork
      (.leaf 0x13a93dc4e95) (.leaf 0x108141dcff5)))) (.fork (.fork (.fork (.fork (.leaf 0x75cdd6d)
      (.leaf 0x97ca5d44208c48)) (.leaf 0x2a139d2e71d)) (.fork (.leaf 0x1097371cd1f)
      (.leaf 0xf072b30aca))) (.fork (.fork (.leaf 0xdf92ca4a3b) (.leaf 0x42d90b442a9095)) (.fork
      (.leaf 0x6315025) (.leaf 0xd4e3528d1f3450bac2e8ca2b24508c9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x423d08d) (.leaf 0x3808d1927588e023588b8)) (.leaf 0x973e2ff)) (.fork
      (.leaf 0x1a513104bfb) (.leaf 0x9c98f233c80e873194c543148bad))) (.fork (.fork
      (.leaf 0x1c17274c937) (.leaf 0xd65)) (.fork (.leaf 0xa2ecf6b)
      (.leaf 0x4238d1f2bb0aea2b88ad52b38a49)))) (.fork (.fork (.fork (.fork (.leaf 0x14af03fc091)
      (.leaf 0x2b90a8a0f763dd0f7038389d6)) (.leaf 0x3000bf62fb0be22e98a2b)) (.fork
      (.leaf 0x8c7ce09) (.leaf 0x27563c9ce87376c98f))) (.fork (.fork (.leaf 0x64e4b29)
      (.leaf 0x58e163658d1630)) (.fork (.leaf 0xb3850b5) (.leaf 0x1eca3d4ceef))))))

/-- A part of `db6_5`. -/
def db6_5_223 : Bank ℕ :=
  .fork db6_5_221 db6_5_222

/-- A part of `db6_5`. -/
def db6_5_224 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926) (.leaf 0x1902378cd61))
      (.leaf 0x21a748bd1cb)) (.fork (.leaf 0x21b32cccac7) (.leaf 0xa842a0ea832a0a))) (.fork (.fork
      (.fork (.leaf 0x1d4d04c40cb) (.leaf 0x2b7a42d10953dd0f723838e0c3438c7d2cb89a1))
      (.leaf 0x3bf8ef43ba8ee03a18ba7)) (.fork (.leaf 0x28c3382cdc5)
      (.leaf 0xe813464ba628d4a2a27288e123088bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14bc52e94b852d94b4) (.leaf
      (words [0xf73650d623560d19, 0xe0e3834e0837f8d, 0x8f192e64b18d6635, 0xe75b1a966a51a3e6,
      0x219]))) (.leaf 0x9cbe461)) (.fork (.leaf 0x22fb31fcc39)
      (.leaf 0x24723830e023464c5230d4ba3))) (.fork (.fork (.leaf 0x265498b) (.leaf 0x1785)) (.fork
      (.leaf 0x11f94254ff9) (.leaf 0x59a166653f4b2829dca67))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3724dc7) (.leaf 0x3dc8e80383ca3428ac8b8)) (.leaf 0x68e58d1)) (.fork
      (.leaf 0x133d30d4bc7) (.leaf 0x2ceaae0aa1aa2c8f5d))) (.fork (.fork (.fork (.leaf 0x489c9b9)
      (.leaf 0xf722cf0b3829248e1)) (.leaf 0x5f817d65f317c2406cbe2)) (.fork (.leaf 0x699cf27)
      (.leaf 0x6f18e8035a8d58347cc342fecbf62e98ba32b50a4928d48bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9ca6727) (.leaf 0x2e748d6230c8b8)) (.leaf 0xb3d6a1d)) (.fork (.leaf 0x5e3cd4d)
      (.leaf 0x10a0422106a3dc8f6a3808df0376cc52275c98b23988c2))) (.fork (.fork (.leaf 0x47e4a59)
      (.leaf 0x376c99f)) (.fork (.leaf 0x7ad50a7)
      (.leaf 0x103a40bd027408101d4058ff43a88a562950a3528c4932239c8b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2cf8b3c2ce8b38) (.leaf 0x2b14a2a)) (.leaf 0x53f54f3)) (.fork
      (.leaf 0x312cba3) (.leaf 0x3bf8ee03a18ba7))) (.fork (.fork (.fork (.leaf 0xc0724cc8c9)
      (.leaf 0x41a8c37)) (.leaf 0x274c979247c8c50e03)) (.fork (.leaf 0x47fce91)
      (.leaf 0x58b8c57311cbde2f68bbb)))) (.fork (.fork (.fork (.fork (.leaf 0x6acdab1)
      (.leaf 0x28c4a2fa8af599522d37dcde2274c8e023088b9)) (.leaf 0x9cd6711)) (.fork
      (.leaf 0x3794d15) (.leaf 0x429d06e3c24e87376cc34))) (.fork (.fork (.leaf 0xc532bbca31)
      (.leaf 0x2759)) (.fork (.leaf 0x177d41d501b) (.leaf 0x9769668599961f420c9d426d88e1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x407d01d) (.leaf 0x2039)) (.leaf 0x75e5d65))
      (.fork (.leaf 0x18ed3124bed) (.leaf 0x2a2a4250e09376c9d7))) (.fork (.fork (.leaf 0x6954927)
      (.leaf 0x8f)) (.fork (.leaf 0x9cd4f27)
      (.leaf 0xe8735b8d6c3588d58347cd0f2eb4ba32bb0aea2b88ad82924a2b23708bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x120d04c407b) (.leaf 0xf583a04d182c94a48)) (.leaf 0x58a14c04d611f0)) (.fork
      (.leaf 0x204d380cd8b) (.leaf 0xe0c3828e02376cd19292498f))) (.fork (.fork (.leaf 0x5e54aef)
      (.leaf 0x4c893204c7131a)) (.fork (.leaf 0xa31d097) (.leaf 0x2b8ca34))))))

/-- A part of `db6_5`. -/
def db6_5_225 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2954a53) (.leaf 0xf5726dc8d6))
      (.leaf 0x18f94d652f5)) (.fork (.leaf 0x273d2c84aef) (.leaf 0x35b8d503450a35))) (.fork (.fork
      (.fork (.leaf 0x28ab053c11b) (.leaf 0x3a04c782e988e0)) (.leaf 0x47c11e647711d2)) (.fork
      (.leaf 0x2cfd383cde5) (.leaf 0x4669198461918040c8ff33530be92f04914)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17c85f197c45f097c0) (.leaf 0x3460ba62e74b392924a3426d48b8))
      (.leaf 0x91f647b)) (.fork (.leaf 0x273331fcc57)
      (.leaf 0x3dd0f703da8f563d48e863820df437a8d142e708dc))) (.fork (.fork (.leaf 0x2b7b26f49a3)
      (.leaf 0x2185)) (.fork (.leaf 0x14dd42a5007)
      (.leaf 0x47a50753fd0f192f60bc42ee8b9c2cc8b282974a5929508e1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3bcceef) (.leaf 0x42310823ffcc5030c8bc72e98b9c28a88c3)) (.leaf 0x6ed5a4d))
      (.fork (.leaf 0x59c4bdb) (.leaf 0x2a1ca8490a1))) (.fork (.fork (.fork (.leaf 0x574c92b)
      (.leaf 0xb3b)) (.leaf 0xb3e2ceeb392cda42c4c78)) (.fork (.leaf 0x8ba4f09) (.leaf
      (words [0xe22b5ca4924c08dd, 0xcc4930d0bad2bb0a, 0xc98f043a1cd6b343, 0x65dc15c4465d0823,
      0x78e5e297885df977, 0x1a425e51]))))) (.fork (.fork (.fork (.fork (.leaf 0xb3fecfd)
      (.leaf 0x3798d613460d0e28d4929)) (.leaf 0xb3feceb)) (.fork (.leaf 0x1a8b378cd61)
      (.leaf 0x10b6376cd1f275c98e23848b8))) (.fork (.fork (.leaf 0x14c32baca69)
      (.leaf 0x9a2268099e)) (.fork (.leaf 0x25b3427d07f) (.leaf 0x317cba6)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x314cc51) (.leaf 0xff92954a48)) (.leaf 0x631d75f)) (.fork
      (.leaf 0x41c4c37) (.leaf 0x96aa442372498a))) (.fork (.fork (.fork (.leaf 0x26648dd)
      (.leaf 0x5ef97a0)) (.leaf 0xb36ab72a82a8a23d54b1a)) (.fork (.leaf 0x575ceab)
      (.leaf 0x6928f083a00d6c3560d152e98a352458914)))) (.fork (.fork (.fork (.fork
      (.leaf 0x22e08b7a2dc8b6a2d8) (.leaf 0x2e74a49)) (.leaf 0xa8768b9)) (.fork (.leaf 0x48fce0f)
      (.leaf 0xb3610b537889d7))) (.fork (.fork (.leaf 0x3d84b29) (.leaf
      (words [0x4928ac9d224f48bf, 0x8b1e2b10aa8297ca, 0xa64e872f64b3c2ce, 0xa4c490103becea93,
      0x21b]))) (.fork (.leaf 0x1a5541fd031) (.leaf 0x42050772eb4ba228c48c9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11ce47311ca47211c6)
      (.leaf 0x7b2cf673d7cf553bf0ef23ba0ede3824df73464b9c)) (.leaf 0x8bfe2e1)) (.fork
      (.leaf 0x1ba930e4c05) (.leaf 0x3dc8e09376c9d726b88e1235c8b9))) (.fork (.fork
      (.leaf 0x21b1272495b) (.leaf 0x11c9)) (.fork (.leaf 0xb364f55)
      (.leaf 0x3dc4e873830ba228ac8bf)))) (.fork (.fork (.fork (.fork (.leaf 0x1753035c0a3)
      (.leaf 0xe813838e0c2e989b826d08e0)) (.leaf 0x57715d257215be3ab0a73)) (.fork (.leaf 0x975cdf1)
      (.leaf 0xd1f343cb9c28eca2a23088bf))) (.fork (.fork (.leaf 0x6e04aa5)
      (.leaf 0x6921a466911a42)) (.fork (.leaf 0x5155185) (.leaf 0x1ecb3dc4eef))))))

/-- A part of `db6_5`. -/
def db6_5_226 : Bank ℕ :=
  .fork db6_5_224 db6_5_225

/-- A part of `db6_5`. -/
def db6_5_227 : Bank ℕ :=
  .fork db6_5_223 db6_5_226

/-- A part of `db6_5`. -/
def db6_5_228 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x588160) (.leaf 0x69fd7a5))
      (.leaf 0x1a4d4775197)) (.fork (.leaf 0x2b04ab7) (.leaf 0x97625d697525d2))) (.fork (.fork
      (.fork (.leaf 0x1bb303fc0c1) (.leaf 0x4270f763dd0f703d58f543a04e0e37b0c7831909d626d08e0))
      (.leaf 0x7071ab465317e43dd0b3b)) (.fork (.leaf 0x28a737c4dc7) (.leaf 0xf6b37f89c6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4eb53a9) (.leaf 0xe003464b3b29248b8)) (.leaf 0x8c9e313)) (.fork
      (.leaf 0x21b7) (.leaf 0x8b790a742590823c10e8137d4ddb370cc6830f0c342b50acc28a88e7))) (.fork
      (.fork (.leaf 0x9c4498d) (.leaf 0x11f1)) (.fork (.leaf 0x46a4ff9)
      (.leaf 0xe87347ca4924508b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd6d)
      (.leaf 0x760dd6c)) (.leaf 0x2b755f157b1)) (.fork (.leaf 0x4884bc1)
      (.leaf 0x246691724529120f0f))) (.fork (.fork (.fork (.leaf 0x4604915) (.leaf 0x4098bf1))
      (.leaf 0x490123648b12223fdcbba)) (.fork (.leaf 0x63b4f1b)
      (.leaf 0x178e420903a40a101e3588d5830f4c343014bf62e8cad42924a3524c88bf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x97565d3) (.leaf 0x10a03a04d0f26f08d7)) (.leaf 0xadcea0b)) (.fork
      (.leaf 0x59bcdff) (.leaf
      (words [0x3127208d623208b8, 0x8c5030c8bad2e74a, 0x1e106e4050df5314, 0x491ba46c42310824,
      0x9d3a73e9ce25d])))) (.fork (.fork (.leaf 0x467ca59) (.leaf 0x14e84e00de026b09aa)) (.fork
      (.leaf 0x705503d)
      (.leaf 0x57495d057215c651b146a40f103840c90284048a3524d09302464916239c8b9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2bbcaed) (.leaf 0x2f4c8c2)) (.leaf 0x1a4552a546d))
      (.fork (.leaf 0xd4f2f9cba3) (.leaf 0x6a4992a3d48b21))) (.fork (.fork (.fork
      (.leaf 0xb33272c8bf) (.leaf 0xf773dace0a3808dec3464c5030c8b9c2cec9d2))
      (.leaf 0x9cda5ce919a2fe37849ae)) (.fork (.leaf 0x463ce8d) (.leaf 0x3ab0ea83a1cbdb2eb4a31))))
      (.fork (.fork (.fork (.fork (.leaf 0x6975a5b)
      (.leaf 0x3fe4ff63fc8f743dc8eae3a30bde2ef0a5c28d0a2b274c8b9)) (.leaf 0x97765d3)) (.fork
      (.leaf 0x3aa4d0f) (.leaf 0x9d5908d3c88aea))) (.fork (.fork (.leaf 0xbd329aca31)
      (.leaf 0x2ce3)) (.fork (.leaf 0x59a5017)
      (.leaf 0x108e3a1cd1e3454ba7293ca3528ac91423848bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3fe4ff7) (.leaf 0xb3deb90)) (.leaf 0x6f1dbc1)) (.fork (.leaf 0x5f7cbe5)
      (.leaf 0xaddcf563d50dee37b0ddb))) (.fork (.fork (.leaf 0x24cc91f)
      (.leaf 0xf5437b0b1c26d0143)) (.fork (.leaf 0x25e73d9cf17)
      (.leaf 0x3a1cd1f343cba62e8ca4928d4a2b24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x42b4131) (.leaf 0x9d027189bc26c88c2)) (.leaf 0x57b94864c791b635f8947)) (.fork
      (.leaf 0x1d6937b4d79) (.leaf 0x27568c78e8737d4d0f2bb0aea2b38acc2924a3126f88dc))) (.fork
      (.fork (.leaf 0x5d6cab1) (.leaf 0x47111c247011be)) (.fork (.leaf 0x42dd099)
      (.leaf 0xdc93174b9c))))))

/-- A part of `db6_5`. -/
def db6_5_229 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27249c7) (.leaf 0x103f35acd18))
      (.leaf 0x583533d)) (.fork (.leaf 0x25dd2c94adf) (.leaf 0x165848809b7))) (.fork (.fork (.fork
      (.leaf 0x25d1050c109) (.leaf 0x425ce813830c782e988e1)) (.leaf 0xc523120c3e30d0b9d)) (.fork
      (.leaf 0x2b93382cdd9) (.leaf 0xe872e98a4928a891423088b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e0577d) (.leaf 0xb3b28ac8b8)) (.leaf 0x2b919236455)) (.fork (.leaf 0x976cc4b)
      (.leaf 0x2b96ae42b7542a4f743da8dec31c09a1))) (.fork (.fork (.leaf 0x2a1f271c995)
      (.leaf 0x22f9)) (.fork (.leaf 0x146340a500b) (.leaf 0xff43a30c3f2b5ca5428d48bf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3a8ce9f) (.leaf 0x423ce803148a48)) (.leaf 0x63e58e3))
      (.fork (.leaf 0x57fcbdb) (.leaf 0x922a46c41d4c3e))) (.fork (.fork (.fork (.leaf 0x14bf)
      (.leaf 0xe022ca09be23808d7)) (.leaf 0xa3128baa2c28a64254c5e)) (.fork (.leaf 0x21a13d64efb)
      (.leaf
      (words [0xec2b5ca4924d0930, 0x4c343018c002c68a, 0x5acd1f343cc4630e, 0xe4070f703d48f043,
      0x7875e0d77e5dd901, 0xc1bae69197de5f01, 0x6e]))))) (.fork (.fork (.fork (.fork
      (.leaf 0xae36b8b) (.leaf 0xd182e9ca3523088b8)) (.leaf 0xae5eb85)) (.fork
      (.leaf 0x1a3f365cd61) (.leaf 0x28c24265094382ce013718dc2347cc6026e09b6264498c))) (.fork
      (.fork (.leaf 0x515ca6b) (.leaf 0x42d8e09376c9d7)) (.fork (.leaf 0x2455429d077)
      (.leaf 0x7ba9ecb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3014c03)
      (.leaf 0x1033358cd18)) (.leaf 0x247f59bd615)) (.fork (.leaf 0x3fe4bbf)
      (.leaf 0x5e1977c3544912))) (.fork (.fork (.fork (.leaf 0x3a648dd) (.leaf 0x10164051012))
      (.leaf 0x919a45c914a4483c34ada)) (.fork (.leaf 0x14c73c9cea1)
      (.leaf 0x585d5be56e12ea3c30eab347cba32b40acc24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x80e6035) (.leaf 0xf553834d192e74a49)) (.leaf 0x2cff9d76735)) (.fork
      (.leaf 0x467cd6b) (.leaf 0x274937dcddb275c98a))) (.fork (.fork (.leaf 0x3ba4ab1)
      (.leaf 0x4e74b3029608bf)) (.fork (.leaf 0x64ed029) (.leaf 0x3768dc6343c99123748b9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x42d50b3) (.leaf 0x2ceca3523848b8)) (.leaf 0x9cf6305))
      (.fork (.leaf 0x1a7b31a4bfb) (.leaf 0x109c3190999))) (.fork (.fork (.leaf 0x1ecb26cc945)
      (.leaf 0xd5)) (.fork (.leaf 0xa88cf6b)
      (.leaf 0x1789515945447a51964619180406d00a2fa4ae12b54a56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15f50384099) (.leaf 0x3a04e0c3808df82c80b1c)) (.leaf 0x468119646311823a28a53))
      (.fork (.leaf 0x91ecdf9) (.leaf 0x8b722d84264f092eb4acc))) (.fork (.fork (.leaf 0x692cad5)
      (.leaf 0x63098c062f18ba)) (.fork (.leaf 0x4bfd197) (.leaf 0x29c8a5428d48b8))))))

/-- A part of `db6_5`. -/
def db6_5_230 : Bank ℕ :=
  .fork db6_5_228 db6_5_229

/-- A part of `db6_5`. -/
def db6_5_231 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x263498b) (.leaf 0x649d902))
      (.leaf 0x48e5225)) (.fork (.leaf 0x23072c7cad1) (.leaf 0x3ab8e9034508dd))) (.fork (.fork
      (.fork (.leaf 0x204905640e1) (.leaf 0xb3d90953ddcf723d58e81383c9d6))
      (.leaf 0x17665d717525d20be7)) (.fork (.leaf 0x2a1337d4dd1)
      (.leaf 0x3a18ba62938a2a24dc91f24548c2)))) (.fork (.fork (.fork (.fork (.leaf 0x57255c5)
      (.leaf 0x301cc023000b9c24d093023808c2)) (.leaf 0x9156447)) (.fork (.leaf 0x244d3194c3d)
      (.leaf 0x429ce87376cdc33150c352eb49d7))) (.fork (.fork (.leaf 0x28af26fc98d) (.leaf 0x2009))
      (.fork (.leaf 0x12f14084fff) (.leaf 0x40f10323018bf02e9cba328ac914))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37bcded) (.leaf 0x3d80e813808dfe37e0dee37b0dea3464d0e27509ca))
      (.leaf 0x6eed8e3)) (.fork (.leaf 0x51fcbd3) (.leaf 0x13ae4e9139a4e40fff))) (.fork (.fork
      (.fork (.leaf 0x4c6493f) (.leaf 0xc5f)) (.leaf 0x7619d7c75c9d68)) (.fork (.leaf 0x6f1cf25)
      (.leaf 0xe873560d1f2fd8ba62e8ca35230c8b8)))) (.fork (.fork (.fork (.fork (.leaf 0xa2c68ad)
      (.leaf 0x3a04d6e343ca49)) (.leaf 0xa8a6a13)) (.fork (.leaf 0x35acd57) (.leaf
      (words [0xc826fc9b5264098c, 0x8c3e30d09d7272c9, 0x1a8e0b37d4dc2315, 0x69ce23168c110884,
      0x274])))) (.fork (.fork (.leaf 0x123f2ceca59) (.leaf
      (words [0x1f3190c3927508dc, 0x8f733d64e09376cd, 0x2322d84259094422, 0x29d027389c765f49,
      0x2b94a8a68c]))) (.fork (.leaf 0x22d9426506d) (.leaf 0x130e4c112fa4bc0a60)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f04bbf) (.leaf 0x10b3379cd18)) (.leaf 0x573d5c5))
      (.fork (.leaf 0xe8d2f04bad) (.leaf 0x1a2c6888bfb))) (.fork (.fork (.fork (.leaf 0xc7b26bc8c9)
      (.leaf 0x2cf7)) (.leaf 0x31e0c6e3190c5a2eb4a2a)) (.fork (.leaf 0x13173b84e99) (.leaf
      (words [0x5528c4914230c8bf, 0xcd142eb4ba3297ca, 0xaace8a35a0d4a347, 0x856f93084ba8ff43,
      0x15dc57495c]))))) (.fork (.fork (.fork (.fork (.leaf 0x1bce6f31bca6f21bc6)
      (.leaf 0xb9d28d48b8)) (.leaf 0x28c79d7e715)) (.fork (.leaf 0x101f353cd1f)
      (.leaf 0x25aa9108dc6370898a))) (.fork (.fork (.leaf 0xd812ac4a3b) (.leaf 0x1941)) (.fork
      (.leaf 0x17bf42dd01d) (.leaf 0xf193a1cd1f311cbda2e9ca4f28d48c9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x41c106e41b106a) (.leaf 0x3dccb3b29248b8)) (.leaf 0x91b6301)) (.fork
      (.leaf 0x191b31ccbf1) (.leaf 0xae46b73a3168a9923a46d4255078376cb1d2b60a49))) (.fork (.fork
      (.leaf 0x6edc933) (.leaf 0xd5b)) (.fork (.leaf 0x27533dacf27) (.leaf
      (words [0xa72b7cad729d08d7, 0xbd82f20bbe2ee8b, 0xc38e873438c402f7, 0x6460101b40290003,
      0x45651512ee4bb118, 0x1bb657395be56e1]))))) (.fork (.fork (.fork (.fork (.leaf 0x13510424087)
      (.leaf 0x3a04a2b)) (.leaf 0x59994fe4e5922e37d89bf)) (.fork (.leaf 0x8b84dc7)
      (.leaf 0xf733a1ce0d343caea2b308dc))) (.fork (.fork (.leaf 0x635cac5)
      (.leaf 0x53194c453094c0)) (.fork (.leaf 0xa8bd0a1) (.leaf 0x29ac8b8))))))

/-- A part of `db6_5`. -/
def db6_5_232 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca75) (.leaf 0x3a8c8d6))
      (.leaf 0x4d1533b)) (.fork (.leaf 0xa844b21) (.leaf 0x57395c43aa0a73))) (.fork (.fork (.fork
      (.leaf 0x2cf90584139) (.leaf 0xf733d60f56)) (.leaf 0x63f98f463a98e03554922)) (.fork
      (.leaf 0xffd3a54e81) (.leaf 0xe873530d153008be82f70bd22f20bc12eb4b9d2924a3124548e6235c8bf))))
      (.fork (.fork (.fork (.fork (.leaf 0x18fe63f18fa63e18f6) (.leaf 0x1eca37b4bc02e98b9d28a88c2))
      (.leaf 0x972e5ad)) (.fork (.leaf 0xa2ccc61) (.leaf 0x3828ddb370cc5731489d7))) (.fork (.fork
      (.leaf 0x2ce526f49a9) (.leaf 0x219b)) (.fork (.leaf 0x15c54095011) (.leaf
      (words [0x2b24a08e123748bf, 0xcb9c2b58a4f28d4a, 0x564c352f60bba2e9, 0x93c40eaa3aa0e873,
      0x8b420507541c4f1, 0x1])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c64f17)
      (.leaf 0x10783464c392e708c3)) (.leaf 0x6935a43)) (.fork (.leaf 0x177130e4be7)
      (.leaf 0x4058eae2f78a76))) (.fork (.fork (.leaf 0x59dc9d7) (.leaf 0x3a00d1829208e0)) (.fork
      (.leaf 0x23193da4f05) (.leaf 0x1bc72bb0aea)))) (.fork (.fork (.fork (.fork (.leaf 0x2cd4159)
      (.leaf 0x96ba5ac424d0823184c4930d8c322e98acc)) (.leaf 0xeaa3a80e963a308d7)) (.fork
      (.leaf 0x6ee4d6f) (.leaf 0x10b73dd8f723788ddb347cc7a2e70b2f275c9cb26288bf))) (.fork (.fork
      (.leaf 0x56fca77) (.leaf 0xc4a3120c46)) (.fork (.leaf 0x97d5083) (.leaf 0xe0b37c0d18))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d0c7231c0c6e) (.leaf 0x1eca3dccef1))
      (.leaf 0x692d781)) (.fork (.leaf 0x2f7cbc1) (.leaf 0x274a978a47a8c48df7))) (.fork (.fork
      (.fork (.leaf 0x40048e7) (.leaf 0x3fd8d0f2f60bbc2ee8ba629208c2))
      (.leaf 0xb3e2b90a8a28c03dc4b38)) (.fork (.leaf 0x16613d54eaf) (.leaf 0x1a5441fd0292b80a49))))
      (.fork (.fork (.fork (.fork (.leaf 0x8c9e325) (.leaf 0xe813788dd63708d182e70a2a26b88b9))
      (.leaf 0xae168b7)) (.fork (.leaf 0x4eace0b) (.leaf 0xa2963068c122e1))) (.fork (.fork
      (.leaf 0x40a4a4f) (.leaf 0x13123b78d0e2e70a5f2938a3428c493e235c8bf)) (.fork (.leaf 0x6e0503b)
      (.leaf 0x42310783438c4830e0c322e8ca34))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x123c48e923848d9234) (.leaf 0x3d54e803838e0037b0d192e98a3427589d226d08e123588c2))
      (.leaf 0x2a2b8c8e2e7)) (.fork (.leaf 0x1bcd315cc05)
      (.leaf 0x2cff915631e42dd0a741a8f733a00dfe376cd1831c4ad829208dc))) (.fork (.fork
      (.leaf 0x8c7c9d3) (.leaf 0x1491)) (.fork (.leaf 0x3da4f55)
      (.leaf 0x1bcd6f0578d58555dc57595b84c28f052bacae12b548bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18c903840af) (.leaf 0x109842590943dc8e8131e09b8)) (.leaf 0x6ed1a4c639177c3c30ad7))
      (.fork (.leaf 0x9c5cdc7) (.leaf 0x38209d5))) (.fork (.fork (.leaf 0x6f1caeb)
      (.leaf 0x7001bfe6ff1bf8)) (.fork (.leaf 0x5415237) (.leaf 0x75f5d6d))))))

/-- A part of `db6_5`. -/
def db6_5_233 : Bank ℕ :=
  .fork db6_5_231 db6_5_232

/-- A part of `db6_5`. -/
def db6_5_234 : Bank ℕ :=
  .fork db6_5_230 db6_5_233

/-- A part of `db6_5`. -/
def db6_5_235 : Bank ℕ :=
  .fork db6_5_227 db6_5_234

/-- A part of `db6_5`. -/
def db6_5_236 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0x2b756ff57a4))
      (.leaf 0x469d193)) (.fork (.leaf 0x7aacaad) (.leaf 0x919a464918a460))) (.fork (.fork (.fork
      (.leaf 0x1a9f053c0b9) (.leaf 0x42710943dd0f733d58e8137b8c5c27589b626d08e1))
      (.leaf 0x7019a9e64d97ce3d78b25)) (.fork (.leaf 0x3764dc5)
      (.leaf 0x139a4e6123248c0e032e748c9)))) (.fork (.fork (.fork (.fork (.leaf 0x4d6d359)
      (.leaf 0xf673d7cd192e98b9c2cecac728ac8b8)) (.leaf 0x8c76301)) (.fork (.leaf 0x1edd)
      (.leaf 0x24898c790a73dc8e87382cddb370cd1f2ce88dc))) (.fork (.fork (.leaf 0x973c9af)
      (.leaf 0x177b)) (.fork (.leaf 0x11a740fcff5) (.leaf 0x41b0f073c10c34))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3590d623580d5e) (.leaf 0x8675d6c)) (.leaf 0x230f5f3d775))
      (.fork (.leaf 0x11e93124bbd) (.leaf 0x201c8048ef3))) (.fork (.fork (.fork
      (.leaf 0x10b326bc8e7) (.leaf 0xd0e2e9cb9c28d48c2)) (.leaf 0x3dc0f663d70f523a04ba6)) (.fork
      (.leaf 0x62ecee5) (.leaf 0x6f190283560d1f30d0c072fd8ba32b50a4928d4a2b24c88bf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x96c65ab)
      (.leaf 0x2cd8ae14de33460c7231789d727489c726f09b526408d7)) (.leaf 0xa2fe8a1)) (.fork
      (.leaf 0x57dcd87) (.leaf
      (words [0xd72720990239c8c8, 0xcc523140c322c809, 0x1b8e0b37c4ddb347, 0x89c765d491b10a04,
      0x2a0ca28273])))) (.fork (.fork (.leaf 0x4604a55) (.leaf 0x3ab0a7429a8a55235c8b9)) (.fork
      (.leaf 0x6fe5039) (.leaf 0x119e3a1ca57293ca3a28c48b9)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b90ae22b80ade) (.leaf 0x312cb9c)) (.leaf 0x59c5505)) (.fork
      (.leaf 0x2cbcb25) (.leaf 0x1bc65e38aed))) (.fork (.fork (.fork (.leaf 0x262c8b9)
      (.leaf 0x9d10e033150c503128c352e98a2a)) (.leaf 0x9c7a5b6913a2e63734996)) (.fork
      (.leaf 0x3d84e87) (.leaf 0x3a1cbc12e98b9d28c48c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x691da45) (.leaf 0x3fe0e8137b4d192f68ba72e74b3e)) (.leaf 0x2b9197d65bd)) (.fork
      (.leaf 0xb3acc7f) (.leaf 0x96fe3263dc8e0a376c9d7))) (.fork (.fork (.leaf 0xb9d28d4a2b)
      (.leaf 0x203f)) (.fork (.leaf 0x16214205013)
      (.leaf 0xff43ab8eaa3a30e873478c472f60a4f28d4a2b23848bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3ddcf71) (.leaf 0xe0c3808d0e2e9ca4827509d023588b8)) (.leaf 0x6f15bb1)) (.fork
      (.leaf 0x17b131c4be5) (.leaf 0x3d50dec2c709b4))) (.fork (.fork (.leaf 0x17cd26f4913)
      (.leaf 0x108a3c88c522ba8111)) (.fork (.leaf 0x3c84f17)
      (.leaf 0xf203c08e87347cd152e98ba328d491424488bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3db4159) (.leaf 0xe8134608b8)) (.leaf 0x15d651b93064678935)) (.fork
      (.leaf 0x1c1b382cd6b) (.leaf 0xb3bace442d90b03a1cddb))) (.fork (.fork (.leaf 0x16592c84a73)
      (.leaf 0x1082420107e)) (.fork (.leaf 0x9d4d08f) (.leaf 0xc7e3180a2b))))))

/-- A part of `db6_5`. -/
def db6_5_237 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b5) (.leaf 0x17a53764d4d))
      (.leaf 0x572d2fb)) (.fork (.leaf 0x248b2cecad7) (.leaf 0x5329362370898b))) (.fork (.fork
      (.fork (.leaf 0x2477053c0ff) (.leaf 0x10973d70e813830c782e98b9d27508e1))
      (.leaf 0x86fa0567bb9d86)) (.fork (.leaf 0x2b8337e4ddb)
      (.leaf 0x56f95b851592ee461918040290003534d1f2fa4bd82eb4ba228a891423088b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x59c566f) (.leaf 0xd192cec9d2272c8b8)) (.leaf 0x2b7391be455)) (.fork
      (.leaf 0x25bd31bcc49) (.leaf 0x59b96644050bd8))) (.fork (.fork (.leaf 0x2a132704995)
      (.leaf 0x1219)) (.fork (.leaf 0x4e8d001) (.leaf
      (words [0x3528ac8e123748bf, 0x4bd82e9cb9c293ca, 0xa1ce0c3808d1530d, 0x83fd0eae3aa8ea13,
      0x423107])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a44e8d)
      (.leaf 0x382cb3c2cbc9d7272c8b8)) (.leaf 0x21af64fd8d1)) (.fork (.leaf 0x15d12fe4bdb)
      (.leaf 0x7039c0440fcc00))) (.fork (.fork (.fork (.leaf 0x51fc93f) (.leaf 0x59c12383800dfe))
      (.leaf 0x9d727529d2273e422cc54)) (.fork (.leaf 0x1ecd3d54ee7)
      (.leaf 0x699d79556f95b83c3ce8d3580929)))) (.fork (.fork (.fork (.fork (.leaf 0xadd6b73)
      (.leaf 0xdff3708d183438ba62e70acc28a89c1268899826588e1)) (.leaf 0xae36b7b)) (.fork
      (.leaf 0x1923378cd57) (.leaf 0x25bd376cdc5347cc713140c322eb4ba328c498a))) (.fork (.fork
      (.leaf 0x13912c84a5f) (.leaf
      (words [0xec2b38a4f26e08d7, 0x4dee376cc782e98a, 0xda4f563a04e09380, 0x242cd0a74230f733,
      0xae42b7aadd2b7]))) (.fork (.leaf 0x41fd075) (.leaf 0x6f717a4)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ff0bfa2fe0bf6) (.leaf 0x2c7ca48)) (.leaf 0x1d7959c55e5))
      (.fork (.leaf 0x317cbad) (.leaf 0x4239070347c8e6))) (.fork (.fork (.fork (.leaf 0x37c49b7)
      (.leaf 0x2924a35)) (.leaf 0x202680720128020ef3)) (.fork (.leaf 0x14833b94ea1)
      (.leaf 0x5e21617423d07f41dce8d3a1cd6a30f4c022b30a732964a4f28d4a31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7b45ecd) (.leaf 0xf743dc0f5c3d54e812e98a49)) (.leaf 0x2b879d3e727)) (.fork
      (.leaf 0x10b7378cd1f) (.leaf 0x28c2a2fa71696ba4468c9ce0f371498e))) (.fork (.fork
      (.leaf 0x3a64a61) (.leaf 0xb3eace142a9095)) (.fork (.leaf 0x18ed41fd029)
      (.leaf 0x9ae26408be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x428509d)
      (.leaf 0xe813438ba723848d623088b8)) (.leaf 0x9c462e1)) (.fork (.leaf 0x1a63314cbf9)
      (.leaf 0x2b7a42dcf61343c9aa))) (.fork (.fork (.leaf 0x1d6f26fc93d) (.leaf 0x11ab)) (.fork
      (.leaf 0xa83cf59) (.leaf 0x18ef479d1963c5ca56)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15090564091) (.leaf
      (words [0x813708b3a2cb8998, 0xcf743da8f583d58e, 0x8aea28a892a22a87, 0xab3dacf4b3cab90a,
      0x2cf]))) (.leaf 0x35b8d643568d503450a35)) (.fork (.leaf 0x916cddb)
      (.leaf 0x245141d4ddb31f098f))) (.fork (.fork (.leaf 0x68ccabb) (.leaf 0x5e097805df977c))
      (.fork (.leaf 0xb3dd0b3) (.leaf 0x3bf8ee03a04ba7))))))

/-- A part of `db6_5`. -/
def db6_5_238 : Bank ℕ :=
  .fork db6_5_236 db6_5_237

/-- A part of `db6_5`. -/
def db6_5_239 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0x19033174bf9))
      (.leaf 0x25e748dd1e7)) (.fork (.leaf 0x8b64acf) (.leaf 0xb382cdeb372cd8))) (.fork (.fork
      (.fork (.leaf 0x1ed7053c0d7) (.leaf 0x10953dd8f6b3a04df637b0c782c709d723848d6))
      (.leaf 0x132e4c9131a4c40bc9)) (.fork (.leaf 0x378cdcf)
      (.leaf 0x4080e863460ba7293ca3a28c48e123248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0xf673828e003464ba62cec8b8)) (.leaf 0x9d16473)) (.fork
      (.leaf 0x8c7cc35) (.leaf 0x96f4f1a))) (.fork (.fork (.leaf 0x28a126e498f) (.leaf 0x11fb))
      (.fork (.leaf 0x48ecff9) (.leaf 0x178e40f10323540c353018ba72e8ca2b2470914))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x378cde1) (.leaf 0x3a04ba62920a3528a88e123088b8))
      (.leaf 0x6e5d8c5)) (.fork (.leaf 0x4e74bc5) (.leaf 0xae42a283dc4b38))) (.fork (.fork (.fork
      (.leaf 0x49149d7) (.leaf 0xba728ac8c3)) (.leaf 0x6ac9aa86a79a9440c4bf8)) (.fork
      (.leaf 0x6e5ceef) (.leaf 0x407ce803588ba628d491f24508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27549d4a7509d3a74c) (.leaf 0x103d3a04dc935b8d0f29248c3)) (.leaf 0xa876a0b)) (.fork
      (.leaf 0x17c937c4d4d) (.leaf 0x274e9cfa73891f9671597d237477d07f41dd06d3fd8e0127209c6)))
      (.fork (.fork (.leaf 0x12252c84a59) (.leaf 0xae1e5e53da4f063c08e87376cc6f2e8ca31)) (.fork
      (.leaf 0x859d08b) (.leaf 0x103840690173a88e982960a56293ca3528c48b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2e8cb9d) (.leaf 0xf6b380cd0e)) (.leaf 0x57555c1)) (.fork
      (.leaf 0xdd731bcb9d) (.leaf 0x15fe5780bdd))) (.fork (.fork (.fork (.leaf 0xc5d26448c9)
      (.leaf 0x10a1)) (.leaf 0x9aa268099626308d7)) (.fork (.leaf 0x12453ddce8f)
      (.leaf 0x3fc8bbf)))) (.fork (.fork (.fork (.fork (.leaf 0x6eddbb5) (.leaf
      (words [0xc62e9ca3423808c2, 0xcdf437b4dda3740d, 0xc90e81383ce0837d, 0xa599522d3dc8f583,
      0x25d]))) (.leaf 0x28a99cf6719)) (.fork (.leaf 0xf6b380cd15)
      (.leaf 0x248e3dc8e0c3820df430f4ad727489d0))) (.fork (.fork (.leaf 0x29c4a35) (.leaf 0xb35))
      (.fork (.leaf 0x1797422d021)
      (.leaf 0x47a50753fd0f192f60bc42ee8b9c2cc8b2829cca602950a3a23848b9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x40c502f) (.leaf 0x402cf732ceca49274c8b8)) (.leaf 0x86c619d)) (.fork
      (.leaf 0x18fb314cbef) (.leaf 0x2ce6a8ae4553824ddb373cdc82ccc9d7263898a))) (.fork (.fork
      (.leaf 0x1a9526d4929) (.leaf 0x1183)) (.fork (.leaf 0x27413d54f27)
      (.leaf 0x18e257391963c98f243c80f103a1cd573104bec2b8491e23708bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12f702bc087) (.leaf 0x4264dc431708e0)) (.leaf 0x59414e84e0121837809a9))
      (.fork (.leaf 0x21b13804d93) (.leaf 0xadf2b7a37e4ddb))) (.fork (.fork (.leaf 0x62dcaa9)
      (.leaf 0x51614565151452)) (.fork (.leaf 0xa84d09f) (.leaf 0x42dcde231e88e0))))))

/-- A part of `db6_5`. -/
def db6_5_240 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66)
      (.leaf 0x3a04d0f2e9c8d7)) (.leaf 0x1d874ead319)) (.fork (.leaf 0xa284b1d)
      (.leaf 0x130e4c112fa4bc0a5d))) (.fork (.fork (.fork (.leaf 0x4e412f)
      (.leaf 0x3a04e0d2e9c9b5)) (.leaf 0x5e5978c5e09778352c918)) (.fork (.leaf 0x383cdf1)
      (.leaf 0x3fd4e87347cd0e2f78b9d2924a3124548e723248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18d663518d263418ce) (.leaf 0x3d50d18343cba62cf0a4928d09d6230c8b8))
      (.leaf 0x9d165dd)) (.fork (.leaf 0x9d5cc57) (.leaf 0x2756976a3228c7a30e3830e0837d09bd)))
      (.fork (.fork (.leaf 0x2b93274c9a1) (.leaf 0x1389)) (.fork (.leaf 0x15bd4075013)
      (.leaf 0x3a1cd1f343891423748b8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3c24f03)
      (.leaf 0x35b0d4e3460ba72e70a3428ac8c2)) (.leaf 0x6f9da7f)) (.fork (.leaf 0x5d24be9)
      (.leaf 0xb3bace442ccc78))) (.fork (.fork (.fork (.leaf 0x59649b3) (.leaf 0xb3c))
      (.leaf 0x23988dc23208be)) (.fork (.leaf 0x23013d54f07) (.leaf
      (words [0xd82b38a4923748bf, 0x8c3f2e98ba32b84a, 0x560d4e347cd0f314, 0x23c20e8735b0d623,
      0xf2]))))) (.fork (.fork (.fork (.fork (.leaf 0x2734159) (.leaf 0xd613460d0e28d4929))
      (.leaf 0x29d8a6c2988a5828e88bf)) (.fork (.leaf 0x1ab3382cd61)
      (.leaf 0x27108b610b73788ddb3708d1f2e8c9ae26288b9))) (.fork (.fork (.leaf 0x14fb2c94a69)
      (.leaf 0xae22b80ade)) (.fork (.leaf 0x25cf42dd081) (.leaf 0x41e4d18)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3184c5b) (.leaf 0x1eca53d548d)) (.leaf 0x64d57cd))
      (.fork (.leaf 0x4264c5f) (.leaf 0x272e8bd8de5))) (.fork (.fork (.fork (.leaf 0xf6127048dd)
      (.leaf 0x10172f68a48)) (.leaf 0xb3aab82a86a8b23d7cb2a)) (.fork (.leaf 0x16213c64eab)
      (.leaf 0x3a1cd583454c4a30f4bf72e98a3524508bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x23088c1a3048c0a300) (.leaf 0xb3eacd83d98f583a04df53790dc4343cba6275c9b5264098f))
      (.leaf 0xadd68a5)) (.fork (.leaf 0x4dacdcd)
      (.leaf 0xa2fa75e4230f723d48f263a1ce0b376cc46275c9b426388d7))) (.fork (.fork
      (.leaf 0xff92954a4f) (.leaf 0x48fcb3f2960a56)) (.fork (.leaf 0x1a7b4285033)
      (.leaf 0x420cc392e8c8c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11f647d11f247c11ee)
      (.leaf 0xd1928d0a2a23848b8)) (.leaf 0x28c58c9e2df)) (.fork (.leaf 0x1bb93104c07)
      (.leaf 0x3824ddb31849d726388e1))) (.fork (.fork (.leaf 0x8bbc99f) (.leaf 0xdf)) (.fork
      (.leaf 0xb3d4f6b) (.leaf 0x3c3ce87347cc022b54a4924c891423208b8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17b904e40a3) (.leaf 0xa2bd0943dace8131e0c643170ba623848c2))
      (.leaf 0x6e81a3863417683be0ac3)) (.fork (.leaf 0x97ace03)
      (.leaf 0xdff37e0d192e749d4274c8e1))) (.fork (.fork (.leaf 0x6ebcacf)
      (.leaf 0x6ab1aaa6a99aa4)) (.fork (.leaf 0x51f51ad) (.leaf 0x1eca3824d7d))))))

/-- A part of `db6_5`. -/
def db6_5_241 : Bank ℕ :=
  .fork db6_5_239 db6_5_240

/-- A part of `db6_5`. -/
def db6_5_242 : Bank ℕ :=
  .fork db6_5_238 db6_5_241

/-- A part of `db6_5`. -/
def db6_5_243 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x239c8e1) (.leaf 0x17a5265c933))
      (.leaf 0x1bc147a51a3)) (.fork (.leaf 0x20512ce4ab7) (.leaf 0x9d0273e9cf2738))) (.fork (.fork
      (.fork (.leaf 0x1c1905840c1) (.leaf 0xe81235c8c3)) (.leaf 0x2b18abc2ac8aa82938a2b)) (.fork
      (.leaf 0x28b337dcdc9) (.leaf 0x3fd8ff23a1ca59293ca31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x51cd471) (.leaf 0xe0c3800d192e98b9d2cec8b8)) (.leaf 0x97c6489)) (.fork
      (.leaf 0x22e13174c39) (.leaf 0x10b542a109e3a04de23720c7c31e89a226608d7))) (.fork (.fork
      (.leaf 0x9ce49b5) (.leaf 0x107)) (.fork (.leaf 0x11d941b4ff9)
      (.leaf 0x58850813aa8e902f60bba2e70ae1293ca3528ac8e1230c8bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x365cd93) (.leaf 0x80f5d6c)) (.leaf 0x5f5d7cd)) (.fork (.leaf 0x12eb2f8cbc5)
      (.leaf 0x272e9c40f25))) (.fork (.fork (.fork (.leaf 0x4694937) (.leaf 0xd0e2e9c8c3))
      (.leaf 0x545950c54094f84024bd4)) (.fork (.leaf 0x68b4eef)
      (.leaf 0x1bc15e0d61757715d656e11a44678ad729d0a70)))) (.fork (.fork (.fork (.fork
      (.leaf 0x97de5f1) (.leaf 0xe81343c8d7)) (.leaf 0xb366a0b)) (.fork (.leaf 0x5dc4d4d)
      (.leaf 0x27529d3a7419748f603804ddb3148c5030d4ba3275c9cb262c8d6))) (.fork (.fork
      (.leaf 0x11dd2b54a53) (.leaf 0x123648b0bba)) (.fork (.leaf 0x744506d)
      (.leaf 0x3a04a56293ca3528c48e723708b9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ca8b282c98b24) (.leaf 0x40548e0)) (.leaf 0x21b15415499)) (.fork
      (.leaf 0xd6d3014ba3) (.leaf 0x1c165f78b3d))) (.fork (.fork (.fork (.leaf 0x2f748c9)
      (.leaf 0xb3f2cf6ade2a2ca8aa8c4a2fa8a03dac9d127249b726a098c26288d6))
      (.leaf 0x9d2a5e291ea31237d49c2)) (.fork (.leaf 0x11d93c24e8d) (.leaf
      (words [0x6928c4914230c8bf, 0xbe42f44bad2e8ca, 0xc98f083a80d4a345, 0xe464118e3ffcff33,
      0x51492f2469119]))))) (.fork (.fork (.fork (.fork (.leaf 0x6a2da89) (.leaf 0xded2e98b9d))
      (.leaf 0x97ce5e5)) (.fork (.leaf 0xeff364cd15) (.leaf 0x2b84ade90b73dd0f563a04d0f31a08e7)))
      (.fork (.fork (.leaf 0x2ac4a31) (.leaf 0x1947)) (.fork (.leaf 0x40fd021)
      (.leaf 0xf19311cbbb2b84a56293ca2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x40590144049010) (.leaf 0x1a71)) (.leaf 0x706dc07)) (.fork (.leaf 0x18df30e4bf1)
      (.leaf 0x2b78a31d0943d80e09376c9d7))) (.fork (.fork (.leaf 0x192126a491d) (.leaf 0x85))
      (.fork (.leaf 0x9c5cf27) (.leaf 0x41e0e873100bad2ba8ae22b54a4928ac8dc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x11ab032c07b) (.leaf 0x101e4068be22e7091923808c2))
      (.leaf 0x58014984cc11c8364095b)) (.fork (.leaf 0x1ecb37acd7d)
      (.leaf 0x275c9d5a5f497ca3248c78f773d7ce87380cd0f2bb0aea2b30a4928c48dc))) (.fork (.fork
      (.leaf 0x5e04ad9) (.leaf 0x48c923048b922c)) (.fork (.leaf 0xa2cd097) (.leaf 0xc352b44a2a))))))

/-- A part of `db6_5`. -/
def db6_5_244 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x275c9d5) (.leaf 0xd6b301cb9c))
      (.leaf 0x4bd52eb)) (.fork (.leaf 0x9c44aed) (.leaf 0x54413a838209d1))) (.fork (.fork (.fork
      (.leaf 0x273b050c111) (.leaf 0x28bf425cf563a04e0c31fcb9c2c708e0))
      (.leaf 0x3c98f1c3c48f08343c8dc)) (.fork (.leaf 0x2ce737dcde3)
      (.leaf 0x118c40a501a3a38e873530d4a3008c002f94b9d28c48e123248bf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17965e517925e4178e) (.leaf 0xf773d50df53460ba62e74a4928d08b8))
      (.leaf 0x91ce46f)) (.fork (.leaf 0x2717317cc57)
      (.leaf 0x3dd0f6a3da4e8737c0dec376cdc330e4c342e709d7))) (.fork (.fork (.leaf 0x2a2d275c999)
      (.leaf 0xddd)) (.fork (.leaf 0x520d007)
      (.leaf 0x41fd07741b4ea93a1ce0c3808d15314cba72e70ad7293ca3528ac8e123748bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b80ede3b70eda) (.leaf 0x4040eaf3a00bda2f60a48))
      (.leaf 0x64d592b)) (.fork (.leaf 0x16253124bdf) (.leaf 0x9d3a7444224c50))) (.fork (.fork
      (.fork (.leaf 0x542c9cb) (.leaf 0x59c560457f95fa57e15e65780ffe37dcbc7))
      (.leaf 0xa8aaa20a85aa0c4284c66)) (.fork (.leaf 0x3c34f03) (.leaf
      (words [0x3c2b84ace24c08dd, 0xd6b343cc5230fcc, 0xe4f223c58f0c3c1, 0x65df95c4465d0784,
      0xbbe6981a44690978, 0x1]))))) (.fork (.fork (.fork (.fork (.leaf 0xb39ece5)
      (.leaf 0xe813460ba62cfca4828d49d224c88b8)) (.leaf 0xb3decdf)) (.fork (.leaf 0x6954d61)
      (.leaf 0x272e8bd90b64250f763a04ddb347cc7e2ce8b32275c99526388e1))) (.fork (.fork
      (.leaf 0x147d2a94a69) (.leaf 0x9d590a73a1cddb2c84aec2bacae8293ca31)) (.fork (.leaf 0x91cd077)
      (.leaf 0x272c8e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30e4c37)
      (.leaf 0xedd25048d6)) (.leaf 0x2ce7599564f)) (.fork (.leaf 0x4084be7) (.leaf 0x1a546928d63)))
      (.fork (.fork (.fork (.leaf 0xee525148d7) (.leaf 0x429cdd7)) (.leaf 0x25c696f25b296a0f1b))
      (.fork (.leaf 0x15073d9ce9f) (.leaf 0x3dc0f52301cbf72f90be22c68a49)))) (.fork (.fork (.fork
      (.fork (.leaf 0x869e1a5) (.leaf 0x4871216482120647f91f842a90984258ff93464d0f2f04a4928d08e0))
      (.leaf 0x9d3e745)) (.fork (.leaf 0x485cde3) (.leaf 0xf733a1cdf4376c9d7))) (.fork (.fork
      (.leaf 0x3c44ad9) (.leaf 0xd9435d8d193454a4e28ac8bf)) (.fork (.leaf 0x1a4541b5031)
      (.leaf 0x3fd0bc12eb4a31))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x119c46691984659194)
      (.leaf 0x1ecb3bf0ef23ba0e803830df82cec9c626e48e0235c8b8)) (.leaf 0x8ba62d9)) (.fork
      (.leaf 0x6ac4bf7) (.leaf 0xe09376c9d726d0995))) (.fork (.fork (.leaf 0x2047271c94f)
      (.leaf 0x1487)) (.fork (.leaf 0xae04f61)
      (.leaf 0x6eb9bac6ea106d3c68d1f30e4c343018acc24d893424c88c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x165b050c099) (.leaf 0xdc5343899826388d7)) (.leaf 0x4c393044be92f03a68a5f)) (.fork
      (.leaf 0x96c4dc7) (.leaf 0x10b737888e723748c2))) (.fork (.fork (.leaf 0x6994aed)
      (.leaf 0x191c6469916)) (.fork (.leaf 0x4dad20b) (.leaf 0x3658d783464b9c))))))

/-- A part of `db6_5`. -/
def db6_5_245 : Bank ℕ :=
  .fork db6_5_243 db6_5_244

/-- A part of `db6_5`. -/
def db6_5_246 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2664995) (.leaf 0x190242c5025))
      (.leaf 0x5195305)) (.fork (.leaf 0x2b7cad5) (.leaf 0x57411983580927))) (.fork (.fork (.fork
      (.leaf 0x4240f5) (.leaf 0x9d5a7409cfa31e41e0f6b3a04e0c3808dfe37e0ba623848b9))
      (.leaf 0x1b9e6e51b8a6e00c05)) (.fork (.leaf 0x2a293824dcd)
      (.leaf 0x103e40e8e872e98a4928eca2a24508e123088bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1606581160258015fe) (.leaf 0xd192e9cb9c2ceca2b24508b8)) (.leaf 0x28c59236447))
      (.fork (.leaf 0x246731fcc3f) (.leaf 0x41b906a3c14e873148aea))) (.fork (.fork
      (.leaf 0x28c7275c98d) (.leaf 0xc6b)) (.fork (.leaf 0x130940e4ffd)
      (.leaf 0x108141d4eaa3a40e8c2f60bba2e70ae1293ca3528ac8e1230c8bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3804dff) (.leaf 0xe0d3438b9d28d09ca)) (.leaf 0x6f2d8fb)) (.fork
      (.leaf 0x14b13104bd3) (.leaf 0x16765961015))) (.fork (.fork (.fork (.leaf 0x4e3c9b7)
      (.leaf 0xb39)) (.leaf 0x8c823168c3230241c4c32)) (.fork (.leaf 0x3b94edb)
      (.leaf 0xf223c20e873454c382e98aec2b78ace28d48b8)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa3168c3) (.leaf 0x3744d632660933)) (.leaf 0xb366b75)) (.fork (.leaf 0x6384d59)
      (.leaf 0x10b63788ddb3738d1f31e89aa26408e7))) (.fork (.fork (.leaf 0x4c14a61)
      (.leaf 0x22f18bb90a93dcce813824c6f30d0bad)) (.fork (.leaf 0x22f142a506d)
      (.leaf 0x409cde43718d57347cba328d491f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f6cbd9) (.leaf 0x402c8e0)) (.leaf 0x18ef587d5c5)) (.fork (.leaf 0x2f8cba7)
      (.leaf 0x216674b8c55))) (.fork (.fork (.fork (.leaf 0x35b4937)
      (.leaf 0xba72e70a3423808d723088b9)) (.leaf 0x10b242a109e4250e81)) (.fork
      (.leaf 0x135f3c9ce97) (.leaf
      (words [0xde2f68bbc24548bf, 0xea23a1cd563528b, 0x70ff43ab0eaa3aa, 0xa5e01472422d0754,
      0x1a445e5178]))))) (.fork (.fork (.fork (.fork (.leaf 0x1c006ff9bfc6fe9bf8)
      (.leaf 0xd19343cba628a88c2)) (.leaf 0x9cbe71d)) (.fork (.leaf 0x35ccd19)
      (.leaf 0x9d2a7483828df4376c9d7))) (.fork (.fork (.leaf 0x2bb4a3b) (.leaf 0x274d)) (.fork
      (.leaf 0x5f9501f) (.leaf 0x106d40f1032347cc4930e4ba72e70a3428ac8c9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4211082420107e) (.leaf 0x3fd8ff23a00e002cc4a592920a3527248b8))
      (.leaf 0x96ce2e5)) (.fork (.leaf 0x1a4530d4bf9) (.leaf 0x27489c827049b4))) (.fork (.fork
      (.leaf 0x1bfd26d4933) (.leaf 0x11a1)) (.fork (.leaf 0xa284f53)
      (.leaf 0x5e20f273c40f063c08e87347cc40301cba72ba8ae12b5c93724c891f239c8c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1451028c091) (.leaf 0xae168a4424cf6b3d64e812ce8b1c))
      (.leaf 0x59e15104ea124038209d1)) (.fork (.leaf 0x8c04df1) (.leaf 0xe873828ddb2cec98f)))
      (.fork (.fork (.leaf 0x63ccae3) (.leaf 0x57295c857195c4)) (.fork (.leaf 0xae150a7)
      (.leaf 0xb3b275c8b8))))))

/-- A part of `db6_5`. -/
def db6_5_247 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ac4aad) (.leaf 0xf73275c8d6))
      (.leaf 0x4e75393)) (.fork (.leaf 0xae14b2f) (.leaf 0x68e18d03be0ac3))) (.fork (.fork (.fork
      (.leaf 0x295c8bf) (.leaf 0x2b84a3150963dccf613a04e0a3820dc42e709d62750995))
      (.leaf 0x6991a5a6941a46358492a)) (.fork (.leaf 0x40e4e81)
      (.leaf 0x1474469119e40f903a301cc022f78b9d28c493223248bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x648d921) (.leaf 0x37b4ba72e748c3)) (.leaf 0x96f65b9)) (.fork (.leaf 0xa82cc65)
      (.leaf 0x423ce87376cc6f3148a31))) (.fork (.fork (.leaf 0x2cf527249af) (.leaf 0x2cdb)) (.fork
      (.leaf 0x15db40ed013) (.leaf 0x3a1cd1f34388b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d60f563d50f52) (.leaf 0x10002f00bbc2e98b9d28a88c3)) (.leaf 0x696da4b)) (.fork
      (.leaf 0x1787311cbe3) (.leaf 0x3b80d782aa0940))) (.fork (.fork (.leaf 0x1757251c915)
      (.leaf 0x101c3530be424500a3)) (.fork (.leaf 0x3c5cf0d)
      (.leaf 0x6f39bcc6ef9081315cc49301cc002e8c8c9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x31d4131) (.leaf 0x42a4dd93460c712e98b9c28a89a0)) (.leaf 0x405900c4008ff834788e7))
      (.fork (.leaf 0x6f34d6f) (.leaf 0xb3b90b63798de2376cdc831e89d726388c9))) (.fork (.fork
      (.leaf 0x15fd2ae4a77) (.leaf 0xdda3760dd6)) (.fork (.leaf 0x2723427d08f)
      (.leaf 0x3d5ce80)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x31fcc7b)
      (.leaf 0x1eca2c6cab7)) (.leaf 0x6a957d7)) (.fork (.leaf 0x119d2fe4bc1)
      (.leaf 0x26b8990235c8be))) (.fork (.fork (.fork (.leaf 0x103924c48e1)
      (.leaf 0x5f917de5f5d7d05f397a43d48d0e31988d6)) (.leaf 0x27409c626f09b223848c2)) (.fork
      (.leaf 0x5d9ceff) (.leaf 0x638cd58)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24669192462918245e) (.leaf 0xa8750a0)) (.leaf 0xb3668a1)) (.fork (.leaf 0x534cdcd)
      (.leaf 0x2b94a2a28a09d2a7409ce0e8737b0ddb3718dc530d0ba3275c990))) (.fork (.fork
      (.leaf 0x10752b54a49) (.leaf 0x57f95e04c48ffe3fd0e9e3a1cd0e2f38bc72e98b9c29dca4e28c48bf))
      (.fork (.leaf 0x1bb141b503f) (.leaf 0x364cac72ab4a2b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x130e4c3130a4c21306) (.leaf 0xe003464b9c2cec8e123588b8)) (.leaf 0x2b878c5e2ef))
      (.fork (.leaf 0x1bf731fcc03)
      (.leaf 0xb3f2cf642c90983a1ce0f3788ddb370cc7c3190ba62b309d726608dc))) (.fork (.fork
      (.leaf 0x91549a3) (.leaf 0x11d3)) (.fork (.leaf 0x404cff5)
      (.leaf 0x69818e06378f243c20f063c10d55343cc543128c3830c8bf12e74aeb2b30920)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1929050c0af) (.leaf 0x3a04e0b27589d3)) (.leaf 0x1bbc69518ec5e10ae3))
      (.fork (.leaf 0x9cd4de7) (.leaf 0x123c48e923637d8b9d26fc8c9))) (.fork (.fork
      (.leaf 0x702cb29) (.leaf 0x1ee47b89ede)) (.fork (.leaf 0x58bd1f7) (.leaf 0x86edd6d))))))

/-- A part of `db6_5`. -/
def db6_5_248 : Bank ℕ :=
  .fork db6_5_246 db6_5_247

/-- A part of `db6_5`. -/
def db6_5_249 : Bank ℕ :=
  .fork db6_5_245 db6_5_248

/-- A part of `db6_5`. -/
def db6_5_250 : Bank ℕ :=
  .fork db6_5_242 db6_5_249

/-- A part of `db6_5`. -/
def db6_5_251 : Bank ℕ :=
  .fork db6_5_235 db6_5_250

/-- A part of `db6_5`. -/
def db6_5_252 : Bank ℕ :=
  .fork db6_5_220 db6_5_251

/-- A part of `db6_5`. -/
def db6_5_253 : Bank ℕ :=
  .fork db6_5_189 db6_5_252

/-- A part of `db6_5`. -/
def db6_5_254 : Bank ℕ :=
  .fork db6_5_126 db6_5_253

/-- The clauses of the refutation of the board 6_5. -/
def db6_5 : Bank ℕ :=
  db6_5_254

end RACatalog.S4N0.RA2963
