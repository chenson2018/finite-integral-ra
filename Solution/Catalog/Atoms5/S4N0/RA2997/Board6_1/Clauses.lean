/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_1 of $2997_{3013}$

The board of the chart 1 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_1.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_1. -/
def board6_1 : Board :=
  ⟨34,
    (words [0x2842108410842101, 0xc2218c2218c2218c, 0x820a086110c2218, 0x7bdef7ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bdeb5ad, 0x3def7bdef7bdef7b,
        0x7ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bdeb5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef7ad6b, 0xf7bdef7bdef7bde,
        0x8320c6306d6b5ad, 0xbdef7bdef7bde421, 0x5ad6b43def18c6f7, 0x423def78c831826b,
        0x631bdef7bdef7908, 0xc131ad6b5ad0f7bc, 0x108f7bdef7bde418, 0x40c637bdef7bde42,
        0xf7906098c6b5ad6b, 0x8423def7bdef7bde, 0xd6b5ad0318def790, 0x8c6318c6304c6422,
        0x2108f7bdef7bde31, 0x420c6b5ad6b43def, 0x631bdef7bdef7826, 0xc24211ef78c6318c,
        0x8c1f1bdef23def7b, 0xffffffffffffff31, 0xf7bdef1bffffffff, 0xfffcc609bc6f7bc8,
        0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffff304c6f1, 0xf13fffffffffffff,
        0x631bc6f7bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc2ffffffff, 0x18c1ffffff1bde47,
        0xfffffffffffffff3, 0x6f791ef7bdef1bff, 0xffffcc609bfffffc, 0xbc6fffffffffffff,
        0xfffff1bde47bdef7, 0xffffffffff304c6f, 0xef7bdef13fffffff, 0x2631bfffffc6f791,
        0xfffffffffffffffc, 0x7bc8f7bdef7bc2ff, 0x318c1ffffffffff3, 0xef1bffffffffffff,
        0xffffcdef23def7bd, 0xfffffcc609bfffff, 0x7bdef7bc6fffffff, 0xffffffffff37bc8f,
        0xfffffffffff304c6, 0xdef23def7bdef13f, 0xc2631bfffffffffc, 0x7bc2ffffffffffff,
        0xfffff3791ef7bdef, 0xf318c1ffffffffff, 0xdef7bdef1bffffff, 0xffffffffffcde47b,
        0xffffffcc609bffff, 0x3791ef7bdef7bc6f, 0x6fffffffffffffff, 0xdef13fffffff304c,
        0xfffffcde47bdef7b, 0xfc2631bfffffffff, 0x31bdef7bc2ffffff, 0xffffffffffff23de,
        0xfff98c1fffffffff, 0xfc8f78c6f7bdef1b, 0xffffffffffffffff, 0xf7bc4fffe609bfff,
        0xfffffff23de31bde, 0xc6ffffffffffffff, 0xbdef7bdef0bfff84, 0xfffffffffffd1e31,
        0x3183ffffffffffff, 0xf478c6f7bdef7bc6, 0xffffffffffffffff, 0xbdef10c137ffffff,
        0xffffffd1e31bdef7, 0xffffffffffffffff, 0x98df]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3d00000000000, 0x0, 0x0, 0xf0400000, 0x0, 0x0, 0x3c02, 0x0, 0xf00080000000000,
        0x0, 0x0, 0x1c000030000, 0x0, 0x3000000000000000, 0x380000])⟩

/-- A part of `db6_1`. -/
def db6_1_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x226184460dd)) (.fork
      (.leaf 0x27cf251c91d) (.leaf 0x29109ef0fbb3a60a9329a4915))) (.fork (.fork (.leaf 0x99e6675)
      (.leaf 0x3a68e903a18db9)) (.fork (.leaf 0x9444d27) (.leaf 0xa4767c63a40e8e2a3893a)))) (.fork
      (.fork (.fork (.leaf 0x2f2cbc9) (.leaf 0x2bcd9f3e7cd)) (.fork (.leaf 0xd112ef4aff)
      (.leaf 0x29239ef26723f1cfc4))) (.fork (.fork (.leaf 0xa9bc143) (.leaf 0x23998914fad)) (.fork
      (.leaf 0xa4a4e99) (.leaf 0xa9a))))) (.fork (.fork (.fork (.fork (.leaf 0x29c8a70)
      (.leaf 0x2a6f99c666b)) (.fork (.leaf 0x3a6ca9d) (.leaf 0x27d39ef0fc73eec143))) (.fork (.fork
      (.leaf 0xa4ae925) (.leaf 0x29109ef0e812a10930)) (.fork (.leaf 0x99c4e91)
      (.leaf 0xe8f2a78a9c)))) (.fork (.fork (.fork (.leaf 0x3a1ce85)
      (.leaf 0xa4427bc99a0e852a10930)) (.fork (.leaf 0x27c52f8cbc7)
      (.leaf 0x2923a4467c69ece6723f3cfba3a44bba2a3893a))) (.fork (.fork (.leaf 0xd2524a4857)
      (.leaf 0x29239f0a7bc9ece67d99c8fcf3f0cd1e2f28937)) (.fork (.leaf 0x9eecfc3)
      (.leaf 0xa494945)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc935)
      (.leaf 0x27c599d6655)) (.fork (.leaf 0xbef2a6c9a1) (.leaf 0x99fe6663eec913))) (.fork (.fork
      (.leaf 0x9f367c9) (.leaf 0x9f4a7c89ef8fc33468bc6)) (.fork (.leaf 0x291d34e4d25)
      (.leaf 0x27bc3a38e85)))) (.fork (.fork (.fork (.leaf 0x3478d1c3468d18)
      (.leaf 0x2f50bca2f00b09)) (.fork (.leaf 0x3f3cbd3) (.leaf
      (words [0x9c2a50a90250093c, 0x4bd42f48bba2a78a, 0xee8e903a38d252f9, 0x3a4829119f527ce3,
      0x292])))) (.fork (.fork (.leaf 0xa9b251c843) (.leaf 0x94824f8934)) (.fork
      (.leaf 0x25093f2cfaf) (.leaf 0x27cf9f20145))))) (.fork (.fork (.fork (.fork (.leaf 0x2a74a9b)
      (.leaf 0x29239f567b3)) (.fork (.leaf 0x267f2a6ca69) (.leaf 0x291a9f1a6723a40e8e2a3893a)))
      (.fork (.fork (.leaf 0x9954125) (.leaf 0x2922a460fcf)) (.fork (.leaf 0x9f3ce95)
      (.leaf 0xaf3667f99d4d11)))) (.fork (.fork (.fork (.leaf 0x83a20e6)
      (.leaf 0xa4aa7d69a08e952a7894a)) (.fork (.leaf 0x2bcd2fb4be3) (.leaf 0x9ef0fce3a44d27)))
      (.fork (.fork (.leaf 0x266724c4915) (.leaf 0xa48a7bc3f10fbb3474937)) (.leaf 0xa454fcf))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2450912) (.leaf 0x29139456509)) (.fork
      (.leaf 0xafd26a499f) (.leaf 0xa4767bc3eecbc92eeca9a29a494624d8915))) (.fork (.fork
      (.leaf 0x9efe7bd) (.leaf 0x9a0a67899b8fb93450bc0)) (.fork (.leaf 0x27c534dcd1b)
      (.leaf 0x29139f267bc3a38145)))) (.fork (.fork (.fork (.leaf 0x2fb8bec) (.leaf 0x2bcda48e91d))
      (.fork (.leaf 0xd412fb4afd) (.leaf 0x292a9a0a67e3a60e872a4893e))) (.fork (.fork
      (.leaf 0xa712474841) (.leaf 0x29133f2cd27)) (.fork (.leaf 0x223d3e94f9b) (.leaf 0x2681)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2a50a922a40a8e) (.leaf 0x29119ef67b3)) (.fork
      (.leaf 0x26712a4ca67) (.leaf 0xe98251c936))) (.fork (.fork (.leaf 0x223d04240ff)
      (.leaf 0x27d299f8e992a68946)) (.fork (.leaf 0x9f04e85) (.leaf 0xa9e2a70a9a)))) (.fork (.fork
      (.fork (.leaf 0x3eb8fac) (.leaf 0xa4827cc99e0e8d2a50940)) (.fork (.leaf 0x291b2f8cbcf)
      (.leaf 0x29123f38fc53a44e852a68946))) (.fork (.fork (.leaf 0x3a4493f)
      (.leaf 0x9efa6719954fc33468bc6)) (.leaf 0x9f34fc5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2524945) (.leaf 0x291999d665f)) (.fork (.leaf 0x3a14a89) (.leaf 0x27bc999e655)))
      (.fork (.fork (.leaf 0xa45e911) (.leaf 0xa4aa920a458fcb34a0bd4)) (.fork (.leaf 0x999ce81)
      (.leaf 0x27bf)))) (.fork (.fork (.fork (.leaf 0x349cd25) (.leaf 0x3f40fc63ef0dbb)) (.fork
      (.leaf 0x26752f94bbd) (.leaf 0xa45a914a44a910))) (.fork (.fork (.leaf 0xbe324ec84b)
      (.leaf 0x267c99c8fba349cbba)) (.fork (.leaf 0x99c4fb9) (.leaf 0x2a70))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2efcbbd) (.leaf 0x2a799f467bd)) (.fork (.leaf 0x27d12a64a71)
      (.leaf 0x268299e266e3ef0fba3450bc0))) (.fork (.fork (.leaf 0x27c7050c125)
      (.leaf 0xbd42f28bc0)) (.fork (.leaf 0xa464e8b) (.leaf 0x9f527ce9f2267c3a3c145)))) (.fork
      (.fork (.fork (.leaf 0x995a654) (.leaf 0x252894024d8869)) (.fork (.leaf 0x3f3cd27)
      (.leaf 0x251c93d))) (.fork (.fork (.leaf 0x267d2514913) (.leaf 0x99fcfbb3444143))
      (.leaf 0xa48cfcd))))))

/-- A part of `db6_1`. -/
def db6_1_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2108840) (.leaf 0x250b843e0f1)) (.fork
      (.leaf 0x291d24f4929) (.leaf 0x27bc999ce852f24bbb2a20a6924d8915))) (.fork (.fork
      (.leaf 0x9a0e67f) (.leaf 0x99fa67499a8fb73440bbc)) (.fork (.leaf 0x267f350cd11)
      (.leaf 0x9f14d192a3c93b)))) (.fork (.fork (.fork (.leaf 0x2f54bd1) (.leaf 0x2a7ba48e911))
      (.fork (.leaf 0xd2d2f64afd) (.leaf 0x2925a444d23))) (.fork (.fork (.leaf 0x9a92154841)
      (.leaf 0x223d837c0ff)) (.fork (.leaf 0x20f13eb4f8f) (.leaf 0xe8f))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a2ca85) (.leaf 0x2a7b99fe66b)) (.fork (.leaf 0x26672a14a69)
      (.leaf 0xa48a7d39ef0fc43eeca67))) (.fork (.fork (.leaf 0x83740fd)
      (.leaf 0x29109ef0e872a10930)) (.fork (.leaf 0x9a0ce99) (.leaf 0xa488a9e2a70a99)))) (.fork
      (.fork (.fork (.leaf 0x3a6ce99) (.leaf 0xa4727c899d0e8b2a4093c)) (.fork (.leaf 0x27d12fb4bc5)
      (.leaf 0xa49691299a8fc53ee8d13))) (.fork (.fork (.leaf 0x3a14937)
      (.leaf 0x9f0a7bc99c8fc33474bca24dc127)) (.fork (.leaf 0x9f04fc7) (.leaf 0x2922)))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0x27cf99f6657)) (.fork
      (.leaf 0xd2529f49ab) (.leaf 0x26753444bbd))) (.fork (.fork (.leaf 0x9f5e7d1)
      (.leaf 0x9f427c69ef0fc73460bc4)) (.fork (.leaf 0x2a793504d2d) (.leaf 0x27cf9f1cfc52a6c947))))
      (.fork (.fork (.fork (.leaf 0x347cd1b) (.leaf 0x34a0d1e3450c5d)) (.fork (.leaf 0x26672f64bbd)
      (.leaf 0x292aa4a291199c0e8f2f8cbd42f48bc9))) (.fork (.fork (.leaf 0xbbd245484d)
      (.leaf 0x99f0fbb2fbcbba)) (.fork (.leaf 0x99bcfbb) (.leaf 0x145))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2c20b06) (.leaf 0x29239f467b5)) (.fork (.leaf 0x27bf2a1ca73)
      (.leaf 0x2920a4727c73a40e8e2a50a90250093c))) (.fork (.fork (.leaf 0x267b)
      (.leaf 0xd283478d14)) (.fork (.leaf 0x9f54e9b) (.leaf 0xa4667c8)))) (.fork (.fork (.fork
      (.leaf 0x891a244) (.leaf 0xa48a7ce99e8e99)) (.fork (.leaf 0x3ef4d13) (.leaf 0x27bc3f38e91)))
      (.fork (.fork (.leaf 0x267124ec915) (.leaf 0x99fe66b3eecbba)) (.leaf 0xa47cfcf)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4931) (.leaf 0x27bf999e655)) (.fork
      (.leaf 0xbc729cc9a1) (.leaf 0xa4427bc3eeca6924d8915))) (.fork (.fork (.leaf 0x9f1e7c5)
      (.leaf 0x9f427c69ef0fc13460bc4)) (.fork (.leaf 0x291134b4d23) (.leaf 0xe993a4093e)))) (.fork
      (.fork (.fork (.leaf 0x3454d0f) (.leaf 0x25148f0226c8460d2f)) (.fork (.leaf 0x3ef4bbf)
      (.leaf 0x29109ef0e842a50a92))) (.fork (.fork (.leaf 0xa8524c4841) (.leaf 0xfd03f18fbc))
      (.fork (.leaf 0x22613f2cf9b) (.leaf 0x27c5))))) (.fork (.fork (.fork (.fork (.leaf 0x2a54a91)
      (.leaf 0x29199f367b3)) (.fork (.leaf 0x26712a4ca69) (.leaf 0xa48a7bc3f10fbb))) (.fork (.fork
      (.leaf 0x89b40fd) (.leaf 0x26709998fbb)) (.fork (.leaf 0x9f14e8d) (.leaf 0xe9a3a3ca9c))))
      (.fork (.fork (.fork (.leaf 0x3f1cfc5) (.leaf 0xa46a7c699c8e912a3893a)) (.fork
      (.leaf 0x29232fb4bd1) (.leaf 0x9f427c69ef27bb2a14931))) (.fork (.fork (.leaf 0x2657247c915)
      (.leaf 0x9f4e7bc3f04d182f10143)) (.leaf 0x9f54fc5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x268099e) (.leaf 0x292599f665f)) (.fork (.leaf 0x3a3ca95)
      (.leaf 0x27d39ef0fc63f10d182f10143))) (.fork (.fork (.leaf 0xa47691b)
      (.leaf 0xa48a918a438fcf)) (.fork (.leaf 0x99b4e87) (.leaf 0x126)))) (.fork (.fork (.fork
      (.leaf 0x34e0d36) (.leaf 0xa4427bc99a0e832a10930)) (.fork (.leaf 0x27bf2f6cbc7)
      (.leaf 0x27bc3f10be5))) (.fork (.fork (.leaf 0xd0f244c855) (.leaf 0x27b3997c927)) (.fork
      (.leaf 0x99dcfbd) (.leaf 0xa48cd43))))) (.fork (.fork (.fork (.fork (.leaf 0x2f24bc5)
      (.leaf 0x2bcd9f5e7c5)) (.fork (.leaf 0x29232a6ca7b) (.leaf 0x2a6c9a12514843))) (.fork (.fork
      (.leaf 0x290f) (.leaf 0xfd13f38dbb3448bc8)) (.fork (.leaf 0xa484e8f) (.leaf 0x2919)))) (.fork
      (.fork (.fork (.leaf 0x267899da67499ca670) (.leaf 0x2a78a942a289bd)) (.fork (.leaf 0x8454d27)
      (.leaf 0x27c79ef267e99acfbd))) (.fork (.fork (.leaf 0x27bb24c491f) (.leaf 0x29139efca87))
      (.leaf 0xa4a4fd1))))))

/-- A part of `db6_1`. -/
def db6_1_2 : Bank ℕ :=
  .fork db6_1_0 db6_1_1

/-- A part of `db6_1`. -/
def db6_1_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x239983c60e7)) (.fork
      (.leaf 0x291324cc929) (.leaf 0xa474fbb3a60a8929a4915))) (.fork (.fork (.leaf 0x99fe67d)
      (.leaf 0x3a68e903a18dbb)) (.fork (.leaf 0x267534e4d11) (.leaf 0xe903a14a92)))) (.fork (.fork
      (.fork (.leaf 0x2f4cbcf) (.leaf 0x2a6fa466913)) (.fork (.leaf 0xd1b2f1caff)
      (.leaf 0x26732a3c93b))) (.fork (.fork (.leaf 0x99f212c841) (.leaf 0x25143eb4d2f)) (.fork
      (.leaf 0x20df3e6cf91) (.leaf 0xa9f))))) (.fork (.fork (.fork (.fork (.leaf 0x2a28a882a18a84)
      (.leaf 0x2a7199c666f)) (.fork (.leaf 0x265f29eca67) (.leaf 0x27d39ef0fc43eec143))) (.fork
      (.fork (.leaf 0xa9eaa78) (.leaf 0x27ba9998e85)) (.fork (.leaf 0x99e4e8f)
      (.leaf 0x29223a38a9e2a64a89)))) (.fork (.fork (.fork (.leaf 0x3a44e8f)
      (.leaf 0xa44a7be99a8e872a18932)) (.fork (.leaf 0x27c52f8cbc9) (.leaf 0x9ef0fc4))) (.fork
      (.fork (.leaf 0xd43251c857) (.leaf 0x27c29ef267d99c8fc33474bca24dc127)) (.fork
      (.leaf 0x9f0cfc5) (.leaf 0x27cf)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x24fc93b)
      (.leaf 0x27c799c6657)) (.fork (.leaf 0xd1929c49a9) (.leaf 0x99fcfbb299c143))) (.fork (.fork
      (.leaf 0x9f4e7cf) (.leaf 0x9f3a7c49ee8fc5)) (.fork (.leaf 0x29233504d25)
      (.leaf 0x346ca73247c841)))) (.fork (.fork (.fork (.leaf 0x347cd19) (.leaf 0x34a0d1e3450c5b))
      (.fork (.leaf 0x3f44bd3) (.leaf 0x291a9ef0fc42a50a93))) (.fork (.fork (.leaf 0xaff215c84d)
      (.leaf 0x99d4fbb34e4be5)) (.fork (.leaf 0x999cfb9) (.leaf 0x9f2267d))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a7ca9d) (.leaf 0x29299f3e7b3)) (.fork (.leaf 0x27b529f4a73)
      (.leaf 0xaf3e9239ef0fc73f10a93))) (.fork (.fork (.leaf 0x99c4145) (.leaf 0xe983a38e84))
      (.fork (.leaf 0x9f3ce9b) (.leaf 0x99fce983a38a9c)))) (.fork (.fork (.fork
      (.leaf 0x2114844a110843a10c) (.leaf 0xa49a7d299f8e972a68946)) (.fork (.leaf 0x3eecd13)
      (.leaf 0x27c69ef267e3f38e91))) (.fork (.fork (.leaf 0x266b24cc915)
      (.leaf 0x291d99c666b3eece9a3a60a9a2a50a92251894024f8915)) (.leaf 0xa464fcb)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a0926) (.leaf 0x27b59986657)) (.fork
      (.leaf 0xbbb299c99f) (.leaf 0x29109ef0fbb2a24a6924d8915))) (.fork (.fork (.leaf 0x9f0e7bf)
      (.leaf 0x99f267299a0fbd3438bba)) (.fork (.leaf 0x27d13504d19)
      (.leaf 0xa4729139ef26743a3893c)))) (.fork (.fork (.fork (.leaf 0x3450d123440d0e)
      (.leaf 0x2bcfa9eea71)) (.fork (.leaf 0x3eecbbf) (.leaf 0xe992a50a92))) (.fork (.fork
      (.leaf 0xa7b249c841) (.leaf 0x2bcfa9c4d39)) (.fork (.leaf 0x22473ebcf9b) (.leaf 0x2929)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2a54a8f) (.leaf 0x29139efe7b5)) (.fork
      (.leaf 0x26732a3ca67) (.leaf 0x3a60a9b))) (.fork (.fork (.leaf 0x89840fd)
      (.leaf 0x267c99c8fb73438bba)) (.fork (.leaf 0x9f0ce85) (.leaf 0xa9e667f3eece9a2a70143))))
      (.fork (.fork (.fork (.leaf 0x3ef4fbb) (.leaf 0xa46a7c699c8e8f2a3893a)) (.fork
      (.leaf 0x291d2f94bd1) (.leaf 0x291399aca87))) (.fork (.fork (.leaf 0x3a6494b)
      (.leaf 0xa48a7bc3f0cfbb3474937)) (.leaf 0x9f3cfc1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x252c947) (.leaf 0x291d99c665f)) (.fork (.leaf 0x3a1ca89)
      (.leaf 0x291ca448fce3eecd24))) (.fork (.fork (.leaf 0x2920a47a91ca46a918)
      (.leaf 0xa49a91ca448fcd3490bd0)) (.fork (.leaf 0x999ce87) (.leaf 0x125)))) (.fork (.fork
      (.fork (.leaf 0x34a4d27) (.leaf 0xa44a7be99a8e812a18932)) (.fork (.leaf 0x267f2fbcbbd)
      (.leaf 0x350cbef2bf4a9b))) (.fork (.fork (.leaf 0xbed251484b) (.leaf 0x27d29f227be3474bc6))
      (.fork (.leaf 0x99e4fbb) (.leaf 0x267c))))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbf)
      (.leaf 0x2a799f3e7bf)) (.fork (.leaf 0x29192a3ca7d) (.leaf 0xa9e6a6f))) (.fork (.fork
      (.leaf 0x27c90514127) (.leaf 0x291ca448fce36e4bd3)) (.fork (.leaf 0xa464e91)
      (.leaf 0x2a70a9a)))) (.fork (.fork (.fork (.leaf 0x266e99b266a99a2666)
      (.leaf 0x252894024d886b)) (.fork (.leaf 0x3f44d27) (.leaf 0x27c79ef267e99d266b3ef4a9a)))
      (.fork (.fork (.leaf 0x27b3249c91d) (.leaf 0x27bc99fe6703f40fbb3a68e9824d8143))
      (.leaf 0xa4acfcf))))))

/-- A part of `db6_1`. -/
def db6_1_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2158854) (.leaf 0x250b898e245)) (.fork
      (.leaf 0x29252514927) (.leaf 0x291d99c4fbb2a68a8829a494624d8915))) (.fork (.fork
      (.leaf 0x27c29f027be9ef27ba) (.leaf 0x99f267299a0fb93438bba)) (.fork (.leaf 0x27bf34bcd1b)
      (.leaf 0x27bc3ef4a92)))) (.fork (.fork (.fork (.leaf 0x2f68bd8) (.leaf 0x2bcda48e919)) (.fork
      (.leaf 0xd372f8cafd) (.leaf 0x9ef0fc73f10a89))) (.fork (.fork (.leaf 0xa67244c841)
      (.leaf 0x942e2453f2cd27)) (.fork (.leaf 0x210f3f2cf8f) (.leaf 0x949))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a2ca87) (.leaf 0x2bcd99f6673)) (.fork (.leaf 0x26672a2ca69)
      (.leaf 0x29229ef0fc43eeca67))) (.fork (.fork (.leaf 0x210d) (.leaf 0x27d299f8e972a68946))
      (.fork (.leaf 0x9eece83) (.leaf 0xa48cd1d)))) (.fork (.fork (.fork (.leaf 0x3e68f98)
      (.leaf 0xa46a7c699c8e8d2a3893a)) (.fork (.leaf 0x29112f64bcf) (.leaf 0x27bc3a64e91))) (.fork
      (.fork (.leaf 0x3a3c93f) (.leaf 0x343cbbb2bfc913)) (.leaf 0x9f14fc3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x250493f) (.leaf 0x2913999e65f)) (.fork (.leaf 0xd392a449ab)
      (.leaf 0xa48a91c99d6667997ca6726ac9a1))) (.fork (.fork (.leaf 0x2916a452912a44290e)
      (.leaf 0xa49291aa440fcb3488bce)) (.fork (.leaf 0x2bcd3504d37) (.leaf 0x27bc)))) (.fork (.fork
      (.fork (.leaf 0x34a0d263490d22) (.leaf 0x3f40fc63ef0db9)) (.fork (.leaf 0x26712f94bbb)
      (.leaf 0x99ba66c99aa666))) (.fork (.fork (.leaf 0xbc7247c84d)
      (.leaf 0x99f26723f40d283474bba)) (.fork (.leaf 0x99b4fbd) (.leaf 0x2673))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2efcbbb) (.leaf 0x2a719f1e7bb)) (.fork (.leaf 0x27c92a44a73)
      (.leaf 0x9f2267899d0e912a4093c))) (.fork (.fork (.leaf 0x9ef4125)
      (.leaf 0xa4729123f38fbb36e4bd3)) (.fork (.leaf 0xa454e85) (.leaf 0x9f14d1b2f1ca91)))) (.fork
      (.fork (.fork (.leaf 0x8e6a398) (.leaf 0xa49a7d299f8e9b2a68946)) (.fork (.leaf 0x3f14d1f)
      (.leaf 0x9f4e7c79ef2674))) (.fork (.fork (.leaf 0x26712504915) (.leaf 0x29229ef0fc43eec937))
      (.leaf 0xa464fd1)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4933)
      (.leaf 0x27bd999e657)) (.fork (.leaf 0xbe32a3c99f) (.leaf 0x9eecbc9))) (.fork (.fork
      (.leaf 0x9f267c7) (.leaf 0x9f5a7cc9f08fc13478bca)) (.fork (.leaf 0x291b34dcd23)
      (.leaf 0x29109ef0e99)))) (.fork (.fork (.fork (.leaf 0x3454d11) (.leaf 0x2f50bca2f00b07))
      (.fork (.leaf 0x3f14bcb) (.leaf 0x27bc3f10a942a48a90))) (.fork (.fork (.leaf 0xa9124f4843)
      (.leaf 0x3f44d28)) (.fork (.leaf 0x239b3ebcfa5) (.leaf 0x291c9f22673))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2a78a9c2a68a98) (.leaf 0x291d9f167b3)) (.fork (.leaf 0x26752a44a69)
      (.leaf 0x9f4ce9929a4945))) (.fork (.fork (.leaf 0x8f04107) (.leaf 0x291ca448fcb3490bd0))
      (.fork (.leaf 0x9f2ce8f) (.leaf 0x267f3a14143)))) (.fork (.fork (.fork (.leaf 0x3f44fcf)
      (.leaf 0xa4927d099f0e952a60944)) (.fork (.leaf 0x2a792fb4bd9)
      (.leaf 0xa47291aa4427bc997cfd03f34fba3a44d222a14931))) (.fork (.fork (.leaf 0x266124a4915)
      (.leaf 0xd0f2eec913)) (.leaf 0x9f3cfc7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26f89bc) (.leaf 0x2a7199c6667)) (.fork (.leaf 0x3a64a9d)
      (.leaf 0xa46a7bc99fa670997cfd13f10fbb3a60d432f8cbc429f49ab212c143))) (.fork (.fork
      (.leaf 0xa48691d) (.leaf 0x94523c089b0d2d)) (.fork (.leaf 0x99c4e8b) (.leaf 0x27d3)))) (.fork
      (.fork (.fork (.leaf 0x36e8db8) (.leaf 0xa45a7c299b8e832a28936)) (.fork (.leaf 0x27bb2f6cbc9)
      (.leaf 0x27bc3f10a99))) (.fork (.fork (.leaf 0xd192474855) (.leaf 0xa9c691ba444d23)) (.fork
      (.leaf 0x9a0cfbb) (.leaf 0xfcf))))) (.fork (.fork (.fork (.fork (.leaf 0x2f24bc7)
      (.leaf 0x2bcd9f3e7c9)) (.fork (.leaf 0x29232a64a7d) (.leaf 0x9ece65f995ca7b))) (.fork (.fork
      (.leaf 0xa474145) (.leaf 0xa4ae91aa440fd03488bce)) (.fork (.leaf 0xa48ce97)
      (.leaf 0x27ce9f10a9a)))) (.fork (.fork (.fork (.leaf 0x99d6673) (.leaf 0x2a78a942a289bf))
      (.fork (.leaf 0x89a4d27) (.leaf 0x9f1e7bc99f8fbd))) (.fork (.fork (.leaf 0x27c524ec91f)
      (.leaf 0x9ef267f3f40fbb24d8145)) (.leaf 0x224583c60dd))))))

/-- A part of `db6_1`. -/
def db6_1_5 : Bank ℕ :=
  .fork db6_1_3 db6_1_4

/-- A part of `db6_1`. -/
def db6_1_6 : Bank ℕ :=
  .fork db6_1_2 db6_1_5

/-- A part of `db6_1`. -/
def db6_1_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x226584460df)) (.fork
      (.leaf 0x27d1251491d) (.leaf 0xa4427bc3eece982a70a692520915))) (.fork (.fork
      (.leaf 0x26829a0267e99f267a) (.leaf 0x3a60e8e3a10dbb)) (.fork (.leaf 0x267134dcd11)
      (.leaf 0x9ef267e3ef4a93)))) (.fork (.fork (.fork (.leaf 0x2f50bd22f40bce)
      (.leaf 0x2a71a466911)) (.fork (.leaf 0xd192f14afd) (.leaf 0xa48e7bc3f1cfc4))) (.fork (.fork
      (.leaf 0xaf3c145) (.leaf 0x8914fad)) (.fork (.leaf 0xa4ace99) (.leaf 0xa9d))))) (.fork (.fork
      (.fork (.fork (.leaf 0x29f0a7a) (.leaf 0x2a7199d666b)) (.fork (.leaf 0x265729cca69)
      (.leaf 0xa48a7bc3f10fbb2ef4a67))) (.fork (.fork (.leaf 0xa9c2a6e)
      (.leaf 0x29109ef0e832a10930)) (.fork (.leaf 0x99dce91) (.leaf 0x3f14bbb)))) (.fork (.fork
      (.fork (.leaf 0x3a40e8e3a30e8a) (.leaf 0xa4427bc99a0e872a10930)) (.fork (.leaf 0x27c92f94bc7)
      (.leaf 0xa48e920a47a918a444d283498be32f50bd22a6c145))) (.fork (.fork (.leaf 0xd3924f4857)
      (.leaf 0x9f0a7bc99f66723f3cfc33478bca24dc127)) (.fork (.leaf 0x9f04fc5) (.leaf 0xfc5))))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0x27c999c6655)) (.fork
      (.leaf 0xd0f299c9a9) (.leaf 0x9ef267f3f44fbb29a4936))) (.fork (.fork
      (.leaf 0x27d69f527d29f427ce) (.leaf 0x9f5a7cc9f08fc33478bca)) (.fork (.leaf 0x29253504d23)
      (.leaf 0x292599f4a99)))) (.fork (.fork (.fork (.leaf 0x3474d19) (.leaf 0x3498d1c3448c5b))
      (.fork (.leaf 0x3f3cbd5)
      (.leaf 0x2923a4827d49f38fba3a40e8e3494be32f44bba2a78a9c2a50a90250093c))) (.fork (.fork
      (.leaf 0xafd215484b) (.leaf 0xa9e2a50a8a)) (.fork (.leaf 0x999cfb7) (.leaf 0xa48e7c8)))))
      (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b) (.leaf 0x29239f5e7b3)) (.fork
      (.leaf 0x27b329eca71) (.leaf 0x267e99d266a3ef0fba3440bbc))) (.fork (.fork (.leaf 0x2669)
      (.leaf 0x291ca448fd13490bd0)) (.fork (.leaf 0x9f3ce97) (.leaf 0xa44e7c83f10a7b24d8934))))
      (.fork (.fork (.fork (.leaf 0x83ca0f0) (.leaf 0xa4927d099f0e972a60944)) (.fork
      (.leaf 0x2bcf2fbcbe5) (.leaf 0x267599b8fbc3ee8d142f00bba))) (.fork (.fork
      (.leaf 0x266724d4915) (.leaf 0xa474a9124f4927)) (.leaf 0xa45cfcf)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x247891c) (.leaf 0x27b3997e655)) (.fork (.leaf 0xaff26ac9a1)
      (.leaf 0xa4767bc99fcfbb2f24a6924d8915))) (.fork (.fork (.leaf 0x9f0e7bd)
      (.leaf 0x99ea6709998fbb)) (.fork (.leaf 0x27c934e4d1b) (.leaf 0x29109ef0a91)))) (.fork (.fork
      (.fork (.leaf 0x3170c5a) (.leaf 0x2bcda9e6a6f)) (.fork (.leaf 0xd432fbcaff)
      (.leaf 0xa48a7ce3f3cfba3a10d392f94bba2a48a8f))) (.fork (.fork (.leaf 0xa73247c843)
      (.leaf 0x9f24d373464bca2f20afd)) (.fork (.leaf 0x22453eb4f99) (.leaf 0x2683))))) (.fork
      (.fork (.fork (.fork (.leaf 0x2a4ca8f) (.leaf 0x29119eee7b5)) (.fork (.leaf 0x26712a54a67)
      (.leaf 0x3a14a9b))) (.fork (.fork (.leaf 0x891c0ff) (.leaf 0x27d299f8e9b2a68946)) (.fork
      (.leaf 0x9f04e87) (.leaf 0xa48ce98)))) (.fork (.fork (.fork (.leaf 0x3ef0fba3ee0fb6)
      (.leaf 0xa4627c499c0e8f)) (.fork (.leaf 0x29192f8cbd1)
      (.leaf 0x291da45a9103f40fcd34a0d222f50bce))) (.fork (.fork (.leaf 0x3a64949)
      (.leaf 0x267c99c4fc63f0cfbb3a10913)) (.leaf 0x9f14fc7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2524947) (.leaf 0x291b99ce65f)) (.fork (.leaf 0x3a14a8b)
      (.leaf 0xa4729123f40fce3eecd24))) (.fork (.fork (.leaf 0xa45e913)
      (.leaf 0xa49291aa440fcd3488bce)) (.fork (.leaf 0x999ce83) (.leaf 0x27c3)))) (.fork (.fork
      (.fork (.leaf 0x34a4d25) (.leaf 0xa4427bc99a0e812a10930)) (.fork (.leaf 0x267d2fb4bbb)
      (.leaf 0xa4aa928a492922))) (.fork (.fork (.leaf 0xbe524f484d) (.leaf 0x99f26723ee8bba))
      (.fork (.leaf 0x99dcfbb) (.leaf 0x99f0fba))))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbd)
      (.leaf 0x2a7b9f3e7bd)) (.fork (.leaf 0x29132a1ca7d) (.leaf 0x29129efa66a3a18e842a18932)))
      (.fork (.fork (.leaf 0x27c5050c127) (.leaf 0x291ca448fce3eecdb9)) (.fork (.leaf 0xa464e8d)
      (.leaf 0x27d49f3a7c899fce983a3ca89)))) (.fork (.fork (.fork (.leaf 0x998265e)
      (.leaf 0x252093e24d086b)) (.fork (.leaf 0x3f3cd29) (.leaf 0xa4727c79ef26743ef4947))) (.fork
      (.fork (.leaf 0x267f251c915) (.leaf 0x99fcfbb2ee8143)) (.leaf 0xa4a4fcf))))))

/-- A part of `db6_1`. -/
def db6_1_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213084a) (.leaf 0x2399891623b)) (.fork
      (.leaf 0x2923251c927) (.leaf 0xa9c691a9ef26723eece852f24bbb2a20a6924d8915))) (.fork (.fork
      (.leaf 0x9ed27b2) (.leaf 0x9a0a67899b8fb73450bc0)) (.fork (.leaf 0x27bd34b4d19)
      (.leaf 0x291d99d493d)))) (.fork (.fork (.fork (.leaf 0x2f54bd3) (.leaf 0x2a79a48e913)) (.fork
      (.leaf 0xd2f2f6caff) (.leaf 0x34e4be52bf4a91))) (.fork (.fork (.leaf 0x9ab215c843)
      (.leaf 0x250b8914fcb349c0ff)) (.fork (.leaf 0x20f33ebcf91) (.leaf 0xe9b))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2a24a87) (.leaf 0x2bcd99fe671)) (.fork (.leaf 0x26672a24a69)
      (.leaf 0x9f4a67e2a68946))) (.fork (.fork (.leaf 0x839c107) (.leaf 0x27d299f8e952a68946))
      (.fork (.leaf 0x9eece81) (.leaf 0xa48cfbb)))) (.fork (.fork (.fork (.leaf 0x3e40f8e)
      (.leaf 0xa4827cc99e0e8b2a50940)) (.fork (.leaf 0x27d32fbcbc7)
      (.leaf 0xa4aa916a448fce3f14d27))) (.fork (.fork (.leaf 0x3a1c935)
      (.leaf 0x27c29f027bc99ca66b3f0cd1d2f28937)) (.fork (.leaf 0x9f14fc1) (.leaf 0x0)))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x250493d) (.leaf 0x27d399fe657)) (.fork
      (.leaf 0xd372a3c9a9) (.leaf 0xd0f299c913))) (.fork (.fork (.leaf 0x9f5e7d3)
      (.leaf 0x9f4a7c89ef8fc73468bc6)) (.fork (.leaf 0x2a7b350cd2f) (.leaf 0x9ef0e8e)))) (.fork
      (.fork (.fork (.leaf 0x347cd1d) (.leaf 0x3f38fc43ee8db9)) (.fork (.leaf 0x266b2f6cbbd)
      (.leaf 0x27bc3f10a94))) (.fork (.fork (.leaf 0xbc5247484b) (.leaf 0xe9a3a40e86)) (.fork
      (.leaf 0x999cfbd) (.leaf 0x142))))) (.fork (.fork (.fork (.fork (.leaf 0x2f00bbe2ef0bba)
      (.leaf 0x2a719f167bb)) (.fork (.leaf 0x27c52a3ca73) (.leaf 0x29239ef0fc73f10a93))) (.fork
      (.fork (.leaf 0x9ed4127) (.leaf 0xbd22f20bbe)) (.fork (.leaf 0x9f5ce99) (.leaf 0x9f44d19))))
      (.fork (.fork (.fork (.leaf 0x2268899a264898a260) (.leaf 0xa49a7d299f8e992a68946)) (.fork
      (.leaf 0x3f14d1d) (.leaf 0x3f3cfc5))) (.fork (.fork (.leaf 0x267124fc915)
      (.leaf 0x9f4e7bc3f1cd182f10143)) (.leaf 0xa484fcf)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x24dc931) (.leaf 0x27bb999e657)) (.fork (.leaf 0xbd129f49a1)
      (.leaf 0x27bc99fcfd13eeca6924d8915))) (.fork (.fork (.leaf 0x9f267c5)
      (.leaf 0x9f4a7c89ef8fc13468bc6)) (.fork (.leaf 0x291934e4d23) (.leaf 0xe903a3893e)))) (.fork
      (.fork (.fork (.leaf 0x344cd11) (.leaf 0x2f48bc82ef8b07)) (.fork (.leaf 0x3f14bc9)
      (.leaf 0x2922a4467ce3f3cfba3a10bba2a48a8f))) (.fork (.fork (.leaf 0xa8f24ec841)
      (.leaf 0xfce34a0d1d)) (.fork (.leaf 0x23993eb4fa3) (.leaf 0xa4727c899d0e90))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2a54a93) (.leaf 0x291b9f1e7b3)) (.fork (.leaf 0x26712a54a69)
      (.leaf 0x27bc3f10fbb))) (.fork (.fork (.leaf 0x8e6c109) (.leaf 0x267c99c8fbd3438bba)) (.fork
      (.leaf 0x9f14e91) (.leaf 0xe9a3a60a9c)))) (.fork (.fork (.fork (.leaf 0x3f40fce3f30fca)
      (.leaf 0xa4727c899d0e912a4093c)) (.fork (.leaf 0x2a712f94bdb) (.leaf 0x291399ac933))) (.fork
      (.fork (.leaf 0x265f249c913) (.leaf 0x29249f4267c3a68e982a60944)) (.leaf 0x9f5cfc5)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x26a89a8) (.leaf 0x292399f6661)) (.fork
      (.leaf 0x3a44a93) (.leaf 0x27d299f8e982a68946))) (.fork (.fork (.leaf 0xa48691b)
      (.leaf 0xa49a91ca448fd13490bd0)) (.fork (.leaf 0x99bce85) (.leaf 0x27b5)))) (.fork (.fork
      (.fork (.leaf 0x3508d40) (.leaf 0xa44a7be99a8e832a18932)) (.fork (.leaf 0x27bb2f64bc9)
      (.leaf 0x9f4e7bc3f10a99))) (.fork (.fork (.leaf 0xd112454857) (.leaf 0xd252f44929)) (.fork
      (.leaf 0x9a04fbb) (.leaf 0xa48e913))))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc5)
      (.leaf 0x2bcd9f467c7)) (.fork (.leaf 0x29252a64a7b)
      (.leaf 0x2bcda48e918a4467d49f3a7c799f4fcf))) (.fork (.fork (.leaf 0xa464143)
      (.leaf 0xa4729123f40fce3490bd0)) (.fork (.leaf 0xa48ce95) (.leaf 0x27c43a3ca9a)))) (.fork
      (.fork (.fork (.leaf 0x99ce671) (.leaf 0x2a70a922a209bf)) (.fork (.leaf 0x899cd27)
      (.leaf 0x27c49ef0fbd3a3ce84))) (.fork (.fork (.leaf 0x27bf24cc91f) (.leaf 0x343ca67244c843))
      (.leaf 0x223d83a60df))))))

/-- A part of `db6_1`. -/
def db6_1_9 : Bank ℕ :=
  .fork db6_1_7 db6_1_8

/-- A part of `db6_1`. -/
def db6_1_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x239b83ce0e9)) (.fork
      (.leaf 0x291924f4927) (.leaf 0xa48a7bc99fcfd03eec936))) (.fork (.fork (.leaf 0x9a0e67d)
      (.leaf 0x99f267299a0fb73438bba)) (.fork (.leaf 0x267d3504d0f) (.leaf 0x291d99d4a91)))) (.fork
      (.fork (.fork (.leaf 0x2f4cbd1) (.leaf 0x2a79a496911)) (.fork (.leaf 0xd252f44aff)
      (.leaf 0x2925a444bcf))) (.fork (.fork (.leaf 0x9a12134843) (.leaf 0x250b843cfcb)) (.fork
      (.leaf 0x20e93e94f91) (.leaf 0xe98))))) (.fork (.fork (.fork (.fork (.leaf 0x2a24a85)
      (.leaf 0x2a7999fe667)) (.fork (.leaf 0x266129f4a69) (.leaf 0xbbb299c913))) (.fork (.fork
      (.leaf 0xaf3abcc) (.leaf 0x29109ef0e852a10930)) (.fork (.leaf 0x9a04e99)
      (.leaf 0x9f326733a40e8e2a50a90)))) (.fork (.fork (.fork (.leaf 0x3a68e983a58e94)
      (.leaf 0xa46a7c699c8e8b2a3893a)) (.fork (.leaf 0x27c52f94bc9) (.leaf 0x9eec935))) (.fork
      (.fork (.leaf 0x3a14935) (.leaf 0x99f26723f18fc33a10bba)) (.fork (.leaf 0x9eecfc7)
      (.leaf 0xfba)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493b)
      (.leaf 0x27d199f6655)) (.fork (.leaf 0xd1b29cc9ab) (.leaf 0x29229ef267f3eec936))) (.fork
      (.fork (.leaf 0x9f4e7d1) (.leaf 0x9f427c69ef0fc53460bc4)) (.fork (.leaf 0x2a7134e4d2f)
      (.leaf 0x2f1ca73247c841)))) (.fork (.fork (.fork (.leaf 0x3474d1b) (.leaf 0x3498d1c3448c5d))
      (.fork (.leaf 0x26672f6cbbb) (.leaf 0x9ef0fc42a50a90))) (.fork (.fork (.leaf 0xbbb244c84b)
      (.leaf 0xd392f9493d)) (.fork (.leaf 0x99b4fbb) (.leaf 0x27c8))))) (.fork (.fork (.fork (.fork
      (.leaf 0x2bf8afc) (.leaf 0x292b9f3e7b3)) (.fork (.leaf 0x27bb2a14a73)
      (.leaf 0x29209f326783a40e8e2a50940))) (.fork (.fork (.leaf 0x99cc143) (.leaf 0xd263470d12))
      (.fork (.leaf 0x9f54e99) (.leaf 0x29199f20d1d)))) (.fork (.fork (.fork (.leaf 0x88f223a)
      (.leaf 0xa4aa7d69a08e972a7894a)) (.fork (.leaf 0x3eecd15)
      (.leaf 0x267f99b8fbc3ee8d142f00bba))) (.fork (.fork (.leaf 0x267324ec913)
      (.leaf 0x2eeca67244c843)) (.leaf 0xa464fcd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24d893424c8930) (.leaf 0x27bb999e655)) (.fork (.leaf 0xbc529c499f)
      (.leaf 0x26712a20a6924d8915))) (.fork (.fork (.leaf 0x27cc9f2a7c89f1a7c4)
      (.leaf 0x99fa67499a8fbd3440bbc)) (.fork (.leaf 0x27d3350cd1b) (.leaf 0x29109ef0e8f)))) (.fork
      (.fork (.fork (.leaf 0x344cd0f) (.leaf 0x25148f0226c8460d2d)) (.fork (.leaf 0x3eecbc1)
      (.leaf 0x29109ef0e872a50a92250093e))) (.fork (.fork (.leaf 0xa7d24a4843)
      (.leaf 0xfce3f10fba)) (.fork (.leaf 0x22633f2cf99) (.leaf 0x292b))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a4ca91) (.leaf 0x29199f267b3)) (.fork (.leaf 0x26712a3ca69)
      (.leaf 0xa4727bc999cfd13eeca69))) (.fork (.fork (.leaf 0x89940ff)
      (.leaf 0x267c99c8fb93438bba)) (.fork (.leaf 0x9f14e8b) (.leaf 0x3a60947)))) (.fork (.fork
      (.fork (.leaf 0x3f18fc43f08fc0) (.leaf 0xa4727c899d0e8f2a4093c)) (.fork (.leaf 0x29252fb4bcf)
      (.leaf 0x2f14a712474843))) (.fork (.fork (.leaf 0x3a6c949) (.leaf 0x9f4a67e3a68e982a68946))
      (.leaf 0x9f3cfc3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c949)
      (.leaf 0x291d99d6661)) (.fork (.leaf 0x3a3ca93) (.leaf 0xa46a65f3a38be329f499f212c143)))
      (.fork (.fork (.leaf 0xa476919) (.leaf 0xa4aa920a458fcd34a0bd4)) (.fork (.leaf 0x99b4e85)
      (.leaf 0x2911)))) (.fork (.fork (.fork (.leaf 0x34b8d2c) (.leaf 0xa45a7c299b8e812a28936))
      (.fork (.leaf 0x27bd2f64bc5) (.leaf 0x27d12a64945))) (.fork (.fork (.leaf 0xbef251c84d)
      (.leaf 0x94a2500936)) (.fork (.leaf 0x99c4fbd) (.leaf 0xa48cbef))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2f28bc82f18bc4) (.leaf 0x2a7b9f4e7bf)) (.fork (.leaf 0x291d2a44a7d)
      (.leaf 0xa48e9119f1a7bc99ca65f3f3cfc73a44a8e))) (.fork (.fork (.leaf 0x9f4c127)
      (.leaf 0xa4729123f38db9)) (.fork (.leaf 0xa47ce8f) (.leaf 0x9f126713a3ca9a)))) (.fork (.fork
      (.fork (.leaf 0x99be66b) (.leaf 0x2a70a922a209bd)) (.fork (.leaf 0x844cd27)
      (.leaf 0x27bc349ca9b))) (.fork (.fork (.leaf 0x27bd24c491d)
      (.leaf 0x9ef267f3f40fbb3a68e9824d8143)) (.leaf 0xa48cfd1))))))

/-- A part of `db6_1`. -/
def db6_1_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21a8868) (.leaf 0x250b8986247)) (.fork
      (.leaf 0x29232514929) (.leaf 0x291d9ef0fbb2f24bbb2a68a8829a494624d8915))) (.fork (.fork
      (.leaf 0x9ef67bb) (.leaf 0x99fa67499a8fb93440bbc)) (.fork (.leaf 0x27c734dcd19)
      (.leaf 0x9ef0fbd)))) (.fork (.fork (.fork (.leaf 0x2f90be2) (.leaf 0x2bcfa48e91b)) (.fork
      (.leaf 0xd392f94aff) (.leaf 0x27bc3f1cfc4))) (.fork (.fork (.leaf 0xa692454843)
      (.leaf 0x250b3f2cd27)) (.fork (.leaf 0x223b3e8cf99) (.leaf 0x94b))))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a2ca89) (.leaf 0x2bcf99fe675)) (.fork (.leaf 0x266b2a1ca69)
      (.leaf 0x9f3cfc4))) (.fork (.fork (.leaf 0x2119) (.leaf 0x29229f38e99)) (.fork
      (.leaf 0x9eece87) (.leaf 0xa9e2a70a99)))) (.fork (.fork (.fork (.leaf 0x3e90fa2)
      (.leaf 0xa4727c899d0e8d2a4093c)) (.fork (.leaf 0x29192f94bcf)
      (.leaf 0xa448fc53a44d132a68a8e251893a))) (.fork (.fork (.leaf 0x3a3c941)
      (.leaf 0x2661995c915)) (.leaf 0x9f2cfc5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x25289482518944) (.leaf 0x291399ae661)) (.fork (.leaf 0xd432a6c9ab)
      (.leaf 0x29229ef267d3eecbbd299c145))) (.fork (.fork (.leaf 0xa44e911)
      (.leaf 0xa49a91ca448fcb3490bd0)) (.fork (.leaf 0x2bcf350cd39) (.leaf 0x27bb)))) (.fork (.fork
      (.fork (.leaf 0x349cd23) (.leaf 0x3f38fc43ee8dbb)) (.fork (.leaf 0x26712f8cbbd)
      (.leaf 0x9a0a68099fa67c))) (.fork (.fork (.leaf 0xbd124a484d) (.leaf 0x267c99c8fba344cbba))
      (.fork (.leaf 0x99c4fb7) (.leaf 0x2a6f))))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbb)
      (.leaf 0x2a719f267bf)) (.fork (.leaf 0x27cf2a6ca71) (.leaf 0xa4427bc3a18e842a10930))) (.fork
      (.fork (.leaf 0x9eec127) (.leaf 0xa4467bd)) (.fork (.leaf 0xa45ce85) (.leaf 0x9f44bc5))))
      (.fork (.fork (.fork (.leaf 0x2510943a50c942a508) (.leaf 0x252093e24d0869)) (.fork
      (.leaf 0x3f1cd1d) (.leaf 0x291c9f226743a40e8e2a4093c))) (.fork (.fork (.leaf 0x267524f4915)
      (.leaf 0xa9c667f99c4d11)) (.leaf 0xa48cfcb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24dc933) (.leaf 0x27bf99ae657)) (.fork (.leaf 0xbe52a449a1)
      (.leaf 0xa44e7bc9eea6672a20a69))) (.fork (.fork (.leaf 0x9f367c7)
      (.leaf 0x9f427c69ef0fc33460bc4)) (.fork (.leaf 0x291934dcd25) (.leaf 0xa44e7bc)))) (.fork
      (.fork (.fork (.leaf 0x3454d13) (.leaf 0x2f48bc82ef8b09)) (.fork (.leaf 0x3f1cbc9)
      (.leaf 0x2920a4726733a40e8e2a50a90250093c))) (.fork (.fork (.leaf 0xa992514841)
      (.leaf 0xa9c2a48a88)) (.fork (.leaf 0x250b3f2cfad) (.leaf 0x9f3e67c99ca670))))) (.fork (.fork
      (.fork (.fork (.leaf 0x2a74a99) (.leaf 0x29239f3e7b3)) (.fork (.leaf 0x267d2a64a67)
      (.leaf 0x29239f527ce29a4927))) (.fork (.fork (.leaf 0x250d) (.leaf 0x291ca448fcd3490bd0))
      (.fork (.leaf 0x9f34e8f) (.leaf 0x29ec927)))) (.fork (.fork (.fork (.leaf 0x837a0dc)
      (.leaf 0xa49a7d299f8e952a68946)) (.fork (.leaf 0x2a7b2fbcbdb) (.leaf 0x3464a712474843)))
      (.fork (.fork (.leaf 0x266724cc913) (.leaf 0x2a7999f266b3eecbba)) (.leaf 0x9f54fc7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a0a66) (.leaf 0x2a7199e6667)) (.fork
      (.leaf 0x3a64a9f) (.leaf 0x29229ef26703f10fbb2ef4a67))) (.fork (.fork
      (.leaf 0x292aa4a2926a492922) (.leaf 0x94523c089b0d2f)) (.fork (.leaf 0x99c4e8d)
      (.leaf 0x27b2)))) (.fork (.fork (.fork (.leaf 0x3a18e843a08e80) (.leaf 0xa43a7ba9998e85))
      (.fork (.leaf 0x27c72f8cbc5) (.leaf 0x9f5a7d29f1cfc63f10d1d2f28bc6))) (.fork (.fork
      (.leaf 0xd1b247c857) (.leaf 0xaf36923a4629113f3c929)) (.fork (.leaf 0x9a04fbd)
      (.leaf 0x27cf2f1c947))))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc7)
      (.leaf 0x2bcd9f3e7cb)) (.fork (.leaf 0xd0f2eecafd) (.leaf 0xa9e4d372a6c9472134841))) (.fork
      (.fork (.leaf 0x2927) (.leaf 0x27c9346cbc7)) (.fork (.leaf 0xa48ce9b) (.leaf 0x9f38a9a))))
      (.fork (.fork (.fork (.leaf 0x99e6673) (.leaf 0x3a60e8e3a10db9)) (.fork (.leaf 0x943cd27)
      (.leaf 0x27bc3a64d27))) (.fork (.fork (.leaf 0x27c924f491f) (.leaf 0xd0f2eeca67))
      (.leaf 0x224783ce0df))))))

/-- A part of `db6_1`. -/
def db6_1_12 : Bank ℕ :=
  .fork db6_1_10 db6_1_11

/-- A part of `db6_1`. -/
def db6_1_13 : Bank ℕ :=
  .fork db6_1_9 db6_1_12

/-- A part of `db6_1`. -/
def db6_1_14 : Bank ℕ :=
  .fork db6_1_6 db6_1_13

/-- The clauses of the refutation of the board 6_1. -/
def db6_1 : Bank ℕ :=
  db6_1_14

end RACatalog.S4N0.RA2997
