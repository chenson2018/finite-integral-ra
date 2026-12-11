/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_80 of $2997_{3013}$

The board of the chart 80 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_80.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_80. -/
def board8_80 : Board :=
  ⟨36,
    (words [0x842108410842101, 0x44318443088220a1, 0x82820886110c2218, 0x7ad6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7ad6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7ad6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7ad6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7ad6,
        0xd0f7bdef7bdef7bd, 0x106420c6306d6b5a, 0x18def7bdef7bde42, 0xb5ad031bdef18c63,
        0x8f7908320c609ad6, 0xde318def7bdef790, 0xad6b5ad0318c637b, 0x23def78c8418c131,
        0x318c6f7bdef7bc84, 0x631ad6b5ad0f78c6, 0x1ef7bdef79063182, 0xbdef7bdef7bc8421,
        0x4c6422d6b5ad031, 0xf7bdef78c6318c63, 0xf7bdef7bde4211e, 0xc6098c8322d6b5ad,
        0xbdef7bc631bde318, 0x5ad0f7bdef2108f7, 0xf78c1318c841ad6b, 0xef7bdef7bc6318c6,
        0xd6b5ad0f790847bd, 0x8c63182631906422, 0x7bdef7bc6318def7, 0xf23def7bc2423def,
        0xffffff304de31bde, 0xffffffffffffffff, 0xbdef23def7bc4fff, 0xfffffffff098de31,
        0xffffffffffffffff, 0x6f1bde47bdef7bc2, 0xfffffffffcc1ffcc, 0xbc4fffffffffffff,
        0xfcc6f1bde47bdef7, 0xffffffffffffc26f, 0xef7bc2ffffffffff, 0xfffffc637bc8f7bd,
        0xfffffffffffe6307, 0x7bdef7bc6fffffff, 0x9bfffffc637bc8f, 0xffffffffffffffe6,
        0xc8f7bdef7bc4ffff, 0xfe131bfffffc637b, 0xffffffffffffffff, 0xf791ef7bdef7bc2f,
        0x63183ffffffffcde, 0xc6fffffffffffffe, 0xcdef791ef7bdef7b, 0xffe6304dffffffff,
        0xf7bc6fffffffffff, 0xfffcdef791ef7bde, 0xfffffe6098dfffff, 0xbdef7bc4ffffffff,
        0xffffffcdef791ef7, 0xffffffffe1318dff, 0xe31bdef7bc2fffff, 0xffffffffffdef23d,
        0xffffffff3183ffff, 0x23de31bdef7bc6ff, 0xfffffffffffffdef, 0x4ffffffffff304df,
        0xdef23de31bdef7bc, 0x8dffffffffffffff, 0x7bc2ffffffffff09, 0xfffde47bc6f1bdef,
        0x1fffffffffffffff, 0xdef7bc6ffffff98c, 0xffffffde47bc6f1b, 0x9826ffffffffffff,
        0xf1bdef7bc4ffffff, 0xfffffffffde47bc6, 0xfff84c6fffffffff, 0xbc637bdef7bc2fff,
        0xffffffffffffc8f7, 0xffcc60ffffffffff, 0x8f7bc637bdef7bc6, 0xfffffffffffffffc,
        0xbc4ffcc137ffffff, 0xffc8f7bc637bdef7, 0xffffffffffffffff, 0xef7bc2ffc2637fff,
        0xffffd1ef78de31bd, 0xffffffffffffffff, 0x1bdef7bc4307ffff, 0xfffffffd1ef78de3,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xec00000000000, 0x0, 0x0, 0x33400000000, 0x0, 0x0, 0x1c1800000, 0x0, 0x0,
        0x1e02000, 0x0, 0xc00000000000000, 0xe000, 0x0, 0x1400000000000, 0x70, 0x0,
        0x3800001800000000, 0x0, 0x0, 0xc000002c00000])⟩

/-- A part of `db8_80`. -/
def db8_80_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0)
      (.leaf 0x138242c8f4a3788c7a2c489aa)) (.leaf 0x11f3422cff5)) (.fork (.fork
      (.leaf 0x18f7260c923) (.leaf 0x1d2f6a49a5635d8aa828dc94024f892d23148bb04940c1))
      (.leaf 0x1c055f35741))) (.fork (.fork (.fork (.leaf 0x5f257c5) (.leaf
      (words [0x1227009b4247891c, 0x4bda2f60bc42c70b, 0x7c0dec3518d3d321, 0x553d54e745cce953,
      0x7ba59ad66459815c, 0x2cf064b59205f09]))) (.leaf 0x28b34e6d369)) (.fork (.fork
      (.leaf 0xf5337acd0f) (.leaf 0x2b94ae39c196e158b962a574b4c51247465d031407cedc2a7c93e24dc0c1))
      (.leaf 0x59914fc4e510c43d709c3)))) (.fork (.fork (.fork (.fork (.leaf 0x3d2cf49)
      (.leaf 0x3508d383468d10)) (.leaf 0x15d7468d17d)) (.fork (.fork (.leaf 0x1c0f2cbca99)
      (.leaf 0x2a5093622ec0c1)) (.leaf 0x1d7f6adda1b))) (.fork (.fork (.fork (.leaf 0x6f4c0c1)
      (.leaf
      (words [0x953794a4a26dc91e, 0xd0113d78f4a3ad4e, 0x141381461517f407, 0x85cb566457154635,
      0x17c]))) (.leaf 0x17a3590d5bf)) (.fork (.fork (.leaf 0x2a053794dd1) (.leaf 0x1d61))
      (.leaf 0x14e053594cc401cbd0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec)
      (.leaf 0x29fea2590b5)) (.leaf 0x1aa94345031)) (.fork (.fork (.leaf 0x10bb2c6ca49)
      (.leaf 0x3b2caa92a6ca8f23348bb05140c1)) (.leaf 0x1bf164858a9))) (.fork (.fork (.fork
      (.leaf 0x9d7e75d) (.leaf 0x193b5f357ba53ad449407cf5f3d28e9f3a54c8e2f64b11))
      (.leaf 0x1a9953e546d)) (.fork (.fork (.leaf 0x17a33744d51) (.leaf 0x1a11466502f24c4929))
      (.leaf 0x51e146e5190bd3)))) (.fork (.fork (.fork (.fork (.leaf 0x4c3930c4c29308)
      (.leaf 0x923a48c922a488)) (.leaf 0xbf1d243)) (.fork (.fork (.leaf 0x162d3154bdf)
      (.leaf 0x15d54664a95)) (.leaf 0x2e679d7e741))) (.fork (.fork (.fork (.leaf 0x3d3c9ad)
      (.leaf 0xed535b40c1)) (.leaf 0x1c0d59bd5df)) (.fork (.leaf 0x692cec9)
      (.leaf 0xbf22e60b3e12433280b38)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27209c6) (.leaf 0x147a51c116e4018bd1)) (.leaf 0x5e8501f)) (.fork (.fork
      (.leaf 0x27432704981) (.leaf 0x2a1e6428ed52a3c93124b08cd230c8bb050c12604200c1))
      (.leaf 0x2a095f257a7))) (.fork (.fork (.fork (.leaf 0x1bc46f09bc06ef9bbc)
      (.leaf 0x15c456e945e515144945e11703a80e9529cca6d)) (.leaf 0x17bf539d455)) (.fork (.fork
      (.leaf 0x147f35dcd3d) (.leaf 0x70198a959655df572cbf32a68a98)) (.leaf 0x18b65d393163b78aa3))))
      (.fork (.fork (.fork (.fork (.leaf 0x431d0c5) (.leaf
      (words [0xdf2e98a4b28a8143, 0x4e8337bcd383208b, 0x30501f4044f593ad, 0x148211fe43410c54,
      0x7e25f617d45f255c, 0x2fc2bf02e63b96d]))) (.leaf 0x1aa948e5199)) (.fork (.fork
      (.leaf 0x407cbe7) (.leaf 0x1c0d2a540c1)) (.leaf 0x25a16f25bbf))) (.fork (.fork (.fork
      (.leaf 0xb36c143) (.leaf
      (words [0x38247891c24548eb, 0x8ebf3aace953a2cd, 0x8e55c5539d0113d9, 0x864d57e259ad6475,
      0xb95aa1ea84594]))) (.leaf 0x193b59ad5cb)) (.fork (.fork (.leaf 0x14493aa4e9f) (.leaf 0xedb))
      (.leaf 0x3d88f583d38e8d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36a8da83698da4)
      (.leaf 0x2fcfbf150cb)) (.leaf 0xa8750cf)) (.fork (.fork (.leaf 0x16512c44a71)
      (.leaf 0x2a54937)) (.leaf 0x2b7364ad917))) (.fork (.fork (.fork (.leaf 0x150f)
      (.leaf 0x64d19325f3172d4bad1853af0e953a0c913)) (.leaf 0x2733539d4c7)) (.fork (.fork
      (.leaf 0x1aa537fcd61) (.leaf 0x68751ad465c93d)) (.leaf 0x36e8db03698d0f28d88ce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x53454cd) (.leaf 0x5f394ff4e413823a549ad))
      (.leaf 0x18ab4c2d2f7)) (.fork (.fork (.leaf 0x704cc9d)
      (.leaf 0xc4c5c1965218a9627d5d1466502f407cca52a7ca7224dc8b9)) (.leaf 0x57014584080913)))
      (.fork (.fork (.fork (.leaf 0x539c9ab) (.leaf 0x6f253173b2cdbe36f4a3523148bb050c125041c0c1))
      (.leaf 0x2e5959c565d)) (.fork (.leaf 0x1d7f3dc4ee1) (.leaf 0x7611d7a4c54d762a9893e))))))

/-- A part of `db8_80`. -/
def db8_80_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc931) (.leaf 0x59889c1))
      (.leaf 0x14eb42cd009)) (.fork (.fork (.leaf 0x1b8524f4933) (.leaf 0x698cecb2a44107))
      (.leaf 0x28975efd79d))) (.fork (.fork (.fork (.leaf 0x194e653194a6521946) (.leaf 0xb954c85))
      (.leaf 0x163f535d44b)) (.fork (.fork (.leaf 0x12413824d23)
      (.leaf 0x147651d14694c510313b7094024f80c3)) (.leaf 0x51794544b611703a80a67)))) (.fork (.fork
      (.fork (.fork (.leaf 0x408101e407101a) (.leaf 0x407cd50)) (.leaf 0x17a3482d185)) (.fork
      (.fork (.leaf 0x2e592cc4b1d) (.leaf 0x119722ec0c1)) (.leaf 0x2e596a95a99))) (.fork (.fork
      (.fork (.leaf 0x976c107) (.leaf 0x5f497ce4e5938e4614eb53a54d512fa0be42f60bc427008ed))
      (.leaf 0x17d559c55c1)) (.fork (.fork (.leaf 0x10bb3d4ce81) (.leaf 0x15db))
      (.leaf 0xada2a00a2610b731e09a8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34ecd37)
      (.leaf 0x2e62b3e92433288b3a)) (.leaf 0x9cad08f)) (.fork (.fork (.leaf 0x146f2a6ca6d)
      (.leaf 0x3b7c93623348bb041c0c1)) (.leaf 0x1d7f653d8b3))) (.fork (.fork (.fork
      (.leaf 0xb93ae4c) (.leaf 0x64ad5ba517938d407cc8e2f88bd92f14ba9)) (.leaf 0x1c1b544d473))
      (.fork (.fork (.leaf 0x192d37b4d57) (.leaf 0x70197bb5d19659577d5c12a68a98))
      (.leaf 0x1d406f61a704800c5d)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d383)
      (.leaf 0x3ad4e8d352cd11)) (.leaf 0x16294d652e1)) (.fork (.fork (.leaf 0x18ff315cbf3)
      (.leaf 0x1c175f8573c59e55e956f95bc2f98bdf)) (.leaf 0x2e4fb39ecdd))) (.fork (.fork (.fork
      (.leaf 0x1243274c8ed) (.leaf 0x248990c5bca6ac5a59692d1f23b2cc563150a4b23148bb))
      (.leaf 0x28a15985635)) (.fork (.leaf 0x6f0ced7) (.leaf 0x167a59c12e33508a72)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a9caa5) (.leaf 0x5e417863ad4912))
      (.leaf 0x642d02b)) (.fork (.fork (.leaf 0xd752a94a37) (.leaf 0x7501bd869c1200))
      (.leaf 0x2fc55f6d7d1))) (.fork (.fork (.fork (.leaf 0x7505d3d)
      (.leaf 0x2cdd5f117ba598d38c4e090c042f8f4a3a0cc8d2ea4a732998a2d)) (.leaf 0x191d5395463))
      (.fork (.fork (.leaf 0x1633370cd41) (.leaf 0xbf1)) (.leaf 0x19345f313943d70b27)))) (.fork
      (.fork (.fork (.fork (.leaf 0x468d1a1) (.leaf 0x59d167259c166e)) (.leaf 0x9cfd1f7)) (.fork
      (.fork (.leaf 0x137931c4bc7) (.leaf 0x65011972a540c1)) (.leaf 0x3133706dc11))) (.fork (.fork
      (.fork (.leaf 0xc4925e48c5) (.leaf
      (words [0xaa26a091c24508eb, 0x8a6829989b426b09, 0x56cc842f6cbd02f3, 0x142cd0293ad4e953,
      0x4554e1d24446350c, 0xed72d59455c5518d, 0xadd194864c59235e, 0xb98acdd])))
      (.leaf 0x1aa559bd5d1)) (.fork (.fork (.leaf 0x16633d7cea9) (.leaf 0x11ab))
      (.leaf 0x1a9e6a51a8a4664a90))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a84e9f)
      (.leaf 0x2f78bd4)) (.leaf 0x12ed4615167)) (.fork (.fork (.leaf 0x62c4aa5)
      (.leaf 0x75a1c006a610c0)) (.leaf 0x1c076a7da13))) (.fork (.fork (.fork (.leaf 0x17df)
      (.leaf 0x5f517cf59914634e6938a4bdd17f4328f5e3afceb52f8cbc427009be26f0913))
      (.leaf 0x2e5954154f1)) (.fork (.fork (.leaf 0x1d7137e4d79) (.leaf 0xbdd))
      (.leaf 0x74b9d247468edf)))) (.fork (.fork (.fork (.fork (.leaf 0x163858d963458c9630) (.leaf
      (words [0x182e98a672920a35, 0x8e9e3a54d563530d, 0x8e916e42d10093d4, 0x253ad45c4e693904,
      0xcf0b3b193e64e97d, 0x2]))) (.leaf 0x6ad5305)) (.fork (.fork (.leaf 0x275d329cc55)
      (.leaf 0x62cd5e65781173407caa9)) (.leaf 0x579147c4c510443b7093d))) (.fork (.fork (.fork
      (.leaf 0x598c9bf) (.leaf 0x97ddc0d36cc107)) (.leaf 0x192d5f1572f)) (.fork
      (.leaf 0x2b813d84f45) (.leaf 0xbf22fbe4e54df42c909bc))))))

/-- A part of `db8_80`. -/
def db8_80_2 : Bank ℕ :=
  .fork db8_80_0 db8_80_1

/-- A part of `db8_80`. -/
def db8_80_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912) (.leaf 0x5708921))
      (.leaf 0x138b42ecffd)) (.fork (.fork (.leaf 0x1a1b24ec927) (.leaf 0x75c9c0a6a890ca))
      (.leaf 0x1d3d5e65751))) (.fork (.fork (.fork (.leaf 0x18fe63f18fa63e18f6) (.leaf
      (words [0x1b2c44a7027009b5, 0x8e953234bd82e98b, 0x3e14f6539d17f42f, 0x25ee966459814fc5,
      0xcf164a99225f3d7c, 0x2e5eb962e56b936, 0xbf]))) (.leaf 0xb95538b)) (.fork (.fork
      (.leaf 0x10bd37b4d1b) (.leaf 0x407ced43588a9f24dc0c1)) (.leaf 0xbec2f88bc42e98a2b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d8cf5f) (.leaf 0x166545f4c8d2f6cb25)) (.leaf 0x59a517d))
      (.fork (.fork (.leaf 0x25a12ba4adf) (.leaf 0x2a94a9b250093e24c48bb)) (.leaf 0x272769fda61)))
      (.fork (.fork (.fork (.leaf 0x751c127) (.leaf
      (words [0x6a27009be2314143, 0xcdec2f8cbc72bd0a, 0xd38f4c3cdce953a0, 0xc42d90b43d78f543,
      0x37c4de920145fd0b, 0x5938c4e2d3864e11, 0x53d54e753914e24e, 0x645959650591d635,
      0xa8a45ed17b25e756, 0xade2b76a2b]))) (.leaf 0x17cd59955bb)) (.fork (.fork
      (.leaf 0x2fc13804df7) (.leaf 0x130d)) (.leaf 0x1a7e69d1a6a40bc926))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3270c9a3260c96) (.leaf 0x5f317c24614be2)) (.leaf 0x1c17437d03b))
      (.fork (.fork (.leaf 0x4c34a9d) (.leaf 0xa9525040c1)) (.leaf 0x1d4b642d8b7))) (.fork (.fork
      (.fork (.leaf 0x2a2ea8b2a2aa8a2a26) (.leaf 0x165b2f64a71)) (.leaf 0x1bf3539d477)) (.fork
      (.fork (.leaf 0x18b735dcd5b) (.leaf 0x174d5cf4d6f2a90a74)) (.leaf 0x18b862b98a440a8bef))))
      (.fork (.fork (.fork (.fork (.leaf 0x4d7d359) (.leaf 0x4e610c83d809bd))
      (.leaf 0x14e74e052d9)) (.fork (.fork (.leaf 0x5cfcbe9) (.leaf 0x189f466501f2a389ad))
      (.leaf 0x2e5da2f68a9))) (.fork (.fork (.fork (.leaf 0x432c9c1)
      (.leaf 0x6ac13044c08d5e2a38926)) (.leaf 0x1d7359ad5e9)) (.fork (.leaf 0x1aa33d8cecd)
      (.leaf 0x10da4340ffd3468a4a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a73)
      (.leaf 0x74e9bd247e8c5d)) (.leaf 0x17c94305021)) (.fork (.fork (.leaf 0xbdb29cca2d)
      (.leaf 0x28c36acda685e797985cf54c8519145651412424368f72)) (.leaf 0x2cf15f657bb))) (.fork
      (.fork (.fork (.leaf 0x6ffdbfd) (.leaf 0x191a6451799572d5bf5175013401cbd9))
      (.leaf 0x17e3544d455)) (.fork (.fork (.leaf 0x14e73794d3d) (.leaf 0x7061a13576501f))
      (.leaf 0x19145eb0b0b)))) (.fork (.fork (.fork (.fork (.leaf 0x45cd16f)
      (.leaf 0x52c94b052b94aa)) (.leaf 0x75851ad)) (.fork (.fork (.leaf 0x478cc41)
      (.leaf 0x706dc18703930f490cd682a78a9c2a608b9)) (.leaf 0x2cf57055bf7))) (.fork (.fork (.fork
      (.leaf 0xaa324ec8b9) (.leaf 0x192c64a97c2599138b4bd0ebf3ad49ac248c915))
      (.leaf 0x1a93596d5cf)) (.fork (.fork (.leaf 0x14f53d54ea1) (.leaf 0x1510))
      (.leaf 0x17cc5f097b8460cbe2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37c0dee37b0dea)
      (.leaf 0x9c026d89ac)) (.leaf 0x2cf143450b3)) (.fork (.fork (.leaf 0x5cfca9f)
      (.leaf 0x4c08a9424b08cd22ec0c1)) (.leaf 0x2fc96525935))) (.fork (.fork (.fork (.leaf 0x166d)
      (.leaf 0x165453c1463512539a45cd0ca3d80f5e3afce953a2cbee2f109c227008c5))
      (.leaf 0x2cdb53c54eb)) (.fork (.fork (.leaf 0x1c0d37fcd6b) (.leaf 0x1c1b51c9173329ca98))
      (.leaf 0x18fa63c18e63af491e)))) (.fork (.fork (.fork (.fork (.leaf 0x15ca57215c657115c2)
      (.leaf 0x64512f540a4dc62fb4bc7)) (.leaf 0x1a554d45305)) (.fork (.fork (.leaf 0x75acc8d)
      (.leaf 0x7019bfb64d18a953f9473517d1752fccbd02a68a68)) (.leaf 0x15d251a93023b28927))) (.fork
      (.fork (.fork (.leaf 0x575c931)
      (.leaf 0x275674d1d31692d3163b2ce0b36e8c542e7ca9b28d88c522ec143041c0c1))
      (.leaf 0x2fc959e5665)) (.fork (.leaf 0x9d4cf6d) (.leaf 0x2a26a871371))))))

/-- A part of `db8_80`. -/
def db8_80_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9a9) (.leaf 0x174c4c511ac3b70aa3))
      (.leaf 0x5915011)) (.fork (.fork (.leaf 0x1c172744933) (.leaf 0x1c19684d0313294927))
      (.leaf 0x28c35f8d79d))) (.fork (.fork (.fork (.leaf 0x6a3da8d)
      (.leaf 0x2e56b952cdd5f257be53f54f551750bc37b4d543234c852fccbd92f10ba6))
      (.leaf 0x173951a5455)) (.fork (.fork (.leaf 0x4dc4dd1) (.leaf
      (words [0x902a3c93624d00c3, 0xd773594aa42a88a, 0xc501f3b5ced23b2, 0x48f519745f50d54,
      0x48051b530a4c1530, 0xa9aa4653d5cf572d, 0x6a]))) (.leaf 0x62797364bf91963b18a8f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4235089) (.leaf
      (words [0x4b28a89a824548b8, 0xd0113794c782f68a, 0x70537048210b7407, 0xbb3cea2ca8ad7e15,
      0x2cf]))) (.leaf 0x1a114685197)) (.fork (.fork (.leaf 0xe972f1cba9) (.leaf
      (words [0x72250093e24508b9, 0xf663b70aa82a98a, 0x8e11ad43410cf3da, 0xc75e97d84c5123c4,
      0xc4cdd7]))) (.leaf 0x1d797035b83))) (.fork (.fork (.fork (.leaf 0xa28c143)
      (.leaf 0x1665539cbf3)) (.leaf 0x1917591d5c5)) (.fork (.fork (.leaf 0x12053cd4e8b)
      (.leaf 0x1d7e)) (.leaf 0x2b8ca8928bc433cc9c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3594d5f) (.leaf 0x1d784c54d742a9093c)) (.leaf 0xa2d50d1)) (.fork (.fork
      (.leaf 0x15132ceca69) (.leaf 0x4c5d1972a7c92c23348bb041c0c1)) (.leaf 0x2a0b64ad90d))) (.fork
      (.fork (.fork (.leaf 0x1453) (.leaf 0x14554bb4eb5)) (.leaf 0x1d6353c547d)) (.fork (.fork
      (.leaf 0x1a5d36ccd63) (.leaf 0x705d50851dcd3d)) (.leaf 0x1d626fe9a9242e8c85)))) (.fork (.fork
      (.fork (.fork (.leaf 0x145851594545149450) (.leaf 0x2e595f3938b3238bd82f10ba6))
      (.leaf 0x17434c2d2ed)) (.fork (.fork (.leaf 0x6a94c9d) (.leaf 0x57453044c0ca9224dc929))
      (.leaf 0xa7629b08bb))) (.fork (.fork (.fork (.leaf 0x5144915)
      (.leaf 0x7065ab3684d2464911199)) (.leaf 0x2b71596d64d)) (.fork (.leaf 0x1c173ddced1)
      (.leaf 0x6ac1aa64c14d5e2a38926)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea0ba6) (.leaf 0x53794d4401cbce)) (.leaf 0x193b4325029)) (.fork (.fork
      (.leaf 0x3b7caa9) (.leaf 0x163e58d0bda)) (.leaf 0x1aa564fd8a1))) (.fork (.fork (.fork
      (.leaf 0x7605d7f) (.leaf
      (words [0xee2fb0bd92f10b11, 0x538242d101f3a54b, 0x72d5ba53ad45e517, 0xb64ad7cc5f156635,
      0x2cd]))) (.leaf 0x1949544545d)) (.fork (.fork (.leaf 0x166337d4d47) (.leaf 0x1735))
      (.leaf 0xaa42a68a902928a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5237)
      (.leaf 0x64e993864d1932)) (.leaf 0xaded211)) (.fork (.fork (.leaf 0x14f53214bd1)
      (.leaf 0x1c1e7071c16491924446850db4114ff52aa0aa62a78a9c250093e24cc8b9))
      (.leaf 0x2cfd75fdd5b))) (.fork (.fork (.fork (.leaf 0xd7324ec8cd) (.leaf 0xbd42f40bce))
      (.leaf 0x1bfb59655df)) (.fork (.leaf 0x17c53d54eb5) (.leaf 0xa2aa8a0a2591ff))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b5ced3) (.leaf 0xc4cd23c48e8d252cbca35))
      (.leaf 0x539d16f)) (.fork (.fork (.leaf 0x1a632baca91)
      (.leaf 0x579d5d0466517d2a60a95050c0c1)) (.leaf 0x1d1f692da1b))) (.fork (.fork (.fork
      (.leaf 0x1a4d) (.leaf 0x15bc517117a45b90133a54e8329dca69)) (.leaf 0x1747577d5c1)) (.fork
      (.fork (.leaf 0x272b376cdbd) (.leaf 0x75d9c114c34ecb)) (.leaf 0x3760dce3710d192e788ce))))
      (.fork (.fork (.fork (.fork (.leaf 0x167e59f167a59e1676)
      (.leaf 0x2fc2b95ae54b93d9355f3d7c75efd38143150bd42dcf63326cbe3292c9ae))
      (.leaf 0x1d634e2d313)) (.fork (.fork (.leaf 0x2e63328cc85)
      (.leaf 0x1b83684d8a8576130a4c211973fd4ed535a8d682a68a99292093624a80c1))
      (.leaf 0x59414e84e010b03d209af))) (.fork (.fork (.fork (.leaf 0x17bb26ac915)
      (.leaf 0x130d2a6ca3723348bb)) (.leaf 0x1aa55f6d739)) (.fork (.leaf 0x2e613dc4f53)
      (.leaf 0x45d0d3c2f50a6c))))))

/-- A part of `db8_80`. -/
def db8_80_5 : Bank ℕ :=
  .fork db8_80_3 db8_80_4

/-- A part of `db8_80`. -/
def db8_80_6 : Bank ℕ :=
  .fork db8_80_2 db8_80_5

/-- A part of `db8_80`. -/
def db8_80_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22e88b8) (.leaf 0x48f10d43db0c9c))
      (.leaf 0x12e3404cfff)) (.fork (.fork (.leaf 0x192f26dc923)
      (.leaf 0x1d8075d93184c58d722a8893a)) (.leaf 0x1c1b5f8d743))) (.fork (.fork (.fork
      (.leaf 0x5f8d7e1) (.leaf 0xb3c2cec54254e7)) (.leaf 0x2ce54e55381)) (.fork (.fork
      (.leaf 0x1013350cd1b) (.leaf
      (words [0x9129a093724a80c1, 0xec63578d402a7ca, 0x5f50db407cf703b2, 0x54214684c151974,
      0xd7f75ddc1957515c, 0x1]))) (.leaf 0x167854410d83dc09d3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d64f53) (.leaf 0x652193e355091c)) (.leaf 0x595517f)) (.fork (.fork
      (.leaf 0x1d792cc4aa5) (.leaf 0x1d647568aa4)) (.leaf 0x24836aa5a4b))) (.fork (.fork (.fork
      (.leaf 0x703c0c1) (.leaf
      (words [0xc62f8c91e23a88c5, 0x8eb53a54df837d8d, 0x5fd01f4044f5e3d2, 0x5518d4504bad1854,
      0x64d57c85cb55c]))) (.leaf 0x17c359655bd)) (.fork (.fork (.leaf 0x2b6f3794ddb)
      (.leaf 0x15e1)) (.leaf 0x164858f9634404cbda))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x315cc53) (.leaf 0x2b86a8790d532589c6)) (.leaf 0x6f6d03b)) (.fork (.fork
      (.leaf 0x45cca6d) (.leaf 0x2cf0b3b1c1b704530a43690d0433d03a3da0ed2382cd1a26b4931))
      (.leaf 0x1c0d64fd8ab))) (.fork (.fork (.fork (.leaf 0xa7e29f6)
      (.leaf 0x64b17c453f945f4b64f542fb8bd5)) (.leaf 0x1bf7539d471)) (.fork (.fork
      (.leaf 0x17d137e4d51) (.leaf
      (words [0x9f29c48eb23340c3, 0xf723dc0d4b2ce4a, 0xc2517d43610ce3fd, 0xf5d195dc57594744,
      0x70658a]))) (.leaf 0x57915da574117a4048bdf)))) (.fork (.fork (.fork (.fork (.leaf 0x4c65313)
      (.leaf 0xa31a8c4a30a8c0)) (.leaf 0x14714c252d7)) (.fork (.fork (.leaf 0x16633234bdb)
      (.leaf 0x1a9d648d8a14e6119937b8a9524b492a)) (.leaf 0x2cdda29689b))) (.fork (.fork (.fork
      (.leaf 0x40a4921) (.leaf 0xedf35e0b9f)) (.leaf 0x1d6559655e9)) (.fork (.leaf 0x6954ecd)
      (.leaf 0xca63270bc7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29a4a67)
      (.leaf 0x173e5cd0be7)) (.leaf 0x5ed501f)) (.fork (.fork (.leaf 0x2fc927449bd)
      (.leaf 0x2e5675197c25e896583b5093124b08cd22ec0c1)) (.leaf 0x2a2b5f857a3))) (.fork (.fork
      (.fork (.leaf 0x6fb5be7) (.leaf 0x17bb5e8d4ef51650b5401cbd5)) (.leaf 0x17c353c5459)) (.fork
      (.fork (.leaf 0x14e53774d3d) (.leaf 0x14684c01030407cec8)) (.leaf 0x18fe5e5935e47d8ae9))))
      (.fork (.fork (.fork (.fork (.leaf 0x43550cf) (.leaf 0xbf26e66b98ae5eb9350da43150c1))
      (.leaf 0x1c0d48e51a1)) (.fork (.fork (.leaf 0x4354c9b) (.leaf 0x11974114a9524540c1))
      (.leaf 0x274b702dbcf))) (.fork (.fork (.fork (.leaf 0x2fcb) (.leaf 0x56e92ea3ac88ec))
      (.leaf 0x1a1d57855cf)) (.fork (.fork (.leaf 0x14e73d34e9f) (.leaf 0x1044))
      (.leaf 0x13944e29380459cbc4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3720dc63710dc2)
      (.leaf 0x40a9020)) (.leaf 0xaded0cb)) (.fork (.fork (.leaf 0x166f2cbca71)
      (.leaf 0x75fd7e159fd5d9544d24345ccbe22ce0a98050c0c1)) (.leaf 0x2ced6505927))) (.fork (.fork
      (.fork (.leaf 0x162b) (.leaf 0x4e653904e28bc4)) (.leaf 0x2a0953e54d7)) (.fork (.fork
      (.leaf 0x1bf53794d6d) (.leaf 0x1d877065ab36a9517340bcd642ce8a98274c0c1))
      (.leaf 0x14c052d94ac3a7ca66)))) (.fork (.fork (.fork (.fork (.leaf 0x150254014fe53f14fa)
      (.leaf 0xea93a7ce95)) (.leaf 0x192d4e352f7)) (.fork (.fork (.leaf 0x7484c41)
      (.leaf 0x15d251a930c4bfc927)) (.leaf 0x571145c4bd10243af091f))) (.fork (.fork (.fork
      (.leaf 0x54149c9) (.leaf 0xc4c6fccbf1ae567611d7e75cd94962ccf663258b2e))
      (.leaf 0x2fc559bd663)) (.fork (.leaf 0x9234f77) (.leaf 0x9d727524d64dbc))))))

/-- A part of `db8_80`. -/
def db8_80_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25e0976) (.leaf 0x5140a6b))
      (.leaf 0x14ff431d009)) (.fork (.fork (.leaf 0x1c0726fc933)
      (.leaf 0x74bda92695924735d8aa82a98a8e250093e24c48cd230c8bb04940c1)) (.leaf 0x28af5f35799)))
      (.fork (.fork (.fork (.leaf 0x1a7069b9a6c69a9a68) (.leaf 0x2fbfb3c6ce743510d242cc9c1))
      (.leaf 0x166153c5449)) (.fork (.fork (.leaf 0x4c5cd77) (.leaf 0x15ce4bf902e3b1892a))
      (.leaf 0x57215be45f0a71)))) (.fork (.fork (.fork (.fork (.leaf 0x40ad029)
      (.leaf 0xb2f28d48b9)) (.leaf 0x18b346ad18d)) (.fork (.fork (.leaf 0xdbb314cb9f)
      (.leaf 0x761dc0d46aca9526b40c1)) (.leaf 0x31336ac5aa5))) (.fork (.fork (.fork
      (.leaf 0x9ce4143) (.leaf
      (words [0xb226b491223b48c2, 0x4e8337e8bd126f09, 0x32cf683d70ea13a5, 0x553d53944e2d1674,
      0xb9597cd5f0966]))) (.leaf 0x18b757a55c9)) (.fork (.fork (.leaf 0x11833acce8b) (.leaf 0xd64))
      (.leaf 0xadcaa0aa2890c132089b2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4b)
      (.leaf 0x5f812ed3528912)) (.leaf 0xa2850bb)) (.fork (.fork (.leaf 0x14e72c44a6d)
      (.leaf 0x594d5cf4e193844bfd19742c4ff5)) (.leaf 0x28a164c5905))) (.fork (.fork (.fork
      (.leaf 0xb99ee63) (.leaf 0x16633234bd8)) (.leaf 0x1d5b53ad47d)) (.fork (.fork
      (.leaf 0x1a1135a4d5f) (.leaf 0x6ff57bb45cc937)) (.leaf 0x1d5a6fc9a8a42c8c79)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e693984e59394) (.leaf 0x1917640cbed)) (.leaf 0x16634e552e3)) (.fork
      (.fork (.leaf 0x692cc3d) (.leaf 0x4c08edf)) (.leaf 0x2fc1b966e4f))) (.fork (.fork (.fork
      (.leaf 0x4e149af) (.leaf 0x1bcb6edca9b)) (.leaf 0x2a03594d63f)) (.fork (.leaf 0x1c0b3d8ced7)
      (.leaf 0x194a65012f7355891e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c48b10)
      (.leaf 0x1d287478edd2a9093c)) (.leaf 0x19294305029)) (.fork (.fork (.leaf 0xe012cc4a37)
      (.leaf 0x2fccbf19d877065c05437d0c6)) (.leaf 0x1a6363dd89f))) (.fork (.fork (.fork
      (.leaf 0x7595d63) (.leaf 0xa27289664699145e8d5cb53ad45d5165449401cde53544d472f40bce))
      (.leaf 0x192d53c545d)) (.fork (.fork (.leaf 0x165937c4d43) (.leaf 0xd57))
      (.leaf 0x194a5f892423dc8b39)))) (.fork (.fork (.fork (.fork (.leaf 0x47dd1f5)
      (.leaf 0x5f717da5f617d4)) (.leaf 0xa29d201)) (.fork (.fork (.leaf 0x5194bd5)
      (.leaf 0x15d851c130840e0ed024d8934)) (.leaf 0x274b75cdd37))) (.fork (.fork (.fork
      (.leaf 0xc8f26fc8c5) (.leaf
      (words [0xac26a891c2450912, 0xcbd02f38a6829989, 0x7e0dea356cc8f2f6, 0x340a4f623ad4e953,
      0x39a4e2918d43290b, 0x154f653b14635155, 0x5cb565e595965457, 0x3164b19235f117bb,
      0xae60b936b7465219, 0x2fc6b98]))) (.leaf 0x1bb7585d5db)) (.fork (.leaf 0x17993caceb5)
      (.leaf 0x1d6c7589d5846acaa2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b34ec7)
      (.leaf 0xb252c6ca2b)) (.leaf 0x136347ed165)) (.fork (.fork (.leaf 0x651cb39)
      (.leaf 0x45f50292a5492d)) (.leaf 0x1c156a95a13))) (.fork (.fork (.fork (.leaf 0x642c125)
      (.leaf 0x59915bc518d39a45fcf603d78ebf3a54e8b2fb8bc429a89c026fc8c5)) (.leaf 0x2e6154454f3))
      (.fork (.fork (.leaf 0x7b3cdef) (.leaf 0x146f)) (.leaf 0x9d7a5f69238f73)))) (.fork (.fork
      (.fork (.fork (.leaf 0x594d651) (.leaf 0x43110ba42c0a48)) (.leaf 0x703530f)) (.fork (.fork
      (.leaf 0x2ce7323cc7b) (.leaf 0x5745302465ca9f2a38926)) (.leaf 0x163453313643cb098d))) (.fork
      (.fork (.fork (.leaf 0x174724dc919) (.leaf
      (words [0x3728ac9c924a00c1, 0xb2f2aa4a9a2a40a, 0xbf8f663b2cd69358, 0x370355e657813004,
      0x313]))) (.leaf 0x1a8d5ef573b)) (.fork (.leaf 0x2cfb3dccf4b)
      (.leaf 0xbf2afc04e6cdf62c989be))))))

/-- A part of `db8_80`. -/
def db8_80_9 : Bank ℕ :=
  .fork db8_80_7 db8_80_8

/-- A part of `db8_80`. -/
def db8_80_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b092a24a0926) (.leaf 0x578093f))
      (.leaf 0x147340ed009)) (.fork (.fork (.leaf 0x1a9d26f4927)
      (.leaf 0xae1e72c9c9a72496f0f723db0f6a3da0f443758dbd)) (.leaf 0x1d7f5f8574d))) (.fork (.fork
      (.fork (.leaf 0x649d923) (.leaf 0x192a5f0938e4e3138a37c0dec343cb1b)) (.leaf 0xbf0d39b))
      (.fork (.fork (.leaf 0x11853534d25) (.leaf 0x686d2fe465d02e407cede3b50a91))
      (.leaf 0x409901c3ff8ff43a08a49)))) (.fork (.fork (.fork (.fork (.leaf 0x3ddcf71)
      (.leaf 0x17d34e68d513234bcf2f10ba6)) (.leaf 0x17394665185)) (.fork (.fork
      (.leaf 0x2b692c44b07)
      (.leaf 0xb3eecf0b3b1d5b6aa5a1b5749312468d19743410b640e4f683b68a9526b493d))
      (.leaf 0x2a296ac5a75))) (.fork (.fork (.fork (.leaf 0x90bc107) (.leaf 0x2a0ca82aa0837bcdd1))
      (.leaf 0x17cf598d5bf)) (.fork (.fork (.leaf 0x10093a84e83) (.leaf 0x15dd))
      (.leaf 0x9c9271a9c4108d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x329cca3)
      (.leaf 0x273c9cc91f73148aea)) (.leaf 0x1d7f4365045)) (.fork (.fork (.leaf 0x515ca6d) (.leaf
      (words [0x4024f893105140c1, 0x8a9a2a54a2b274c9, 0xb70ed72f48b392a7, 0x44c29242465d0df3,
      0xa615cf95d252d931, 0xbdc1b6fc9b856ac5, 0x2fccbf19d8774]))) (.leaf 0x1d6d64d58b3))) (.fork
      (.fork (.fork (.leaf 0x2b96ae52b92ae42b8e) (.leaf 0x193464817c44e68f543d20bec))
      (.leaf 0x1bfd53c5477)) (.fork (.fork (.leaf 0x190b3744d5b) (.leaf 0x1a115d34aa429d092a))
      (.leaf 0x74c9bca69891f24228c53)))) (.fork (.fork (.fork (.fork (.leaf 0x4df137a4de1376)
      (.leaf 0x2e5964d17ce53f138b43050b640a4e9534f4c8d2fb8bdf2f60a2d)) (.leaf 0x14f54e352d9))
      (.fork (.fork (.leaf 0x17d5326cbe3) (.leaf 0x18a54664a95)) (.leaf 0x2e5da896a11))) (.fork
      (.fork (.fork (.leaf 0x11f126048eb) (.leaf 0x135a4d41346)) (.leaf 0x1d7f59f55e9)) (.fork
      (.leaf 0x6ecced1) (.leaf 0x124648f1167)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a78a9c2a68a98) (.leaf 0x1d7670392364338c9d)) (.leaf 0x18b1411502b)) (.fork (.fork
      (.leaf 0xc8f2c9ca2d) (.leaf 0x28c36e0dab362cd8ac5e893004660ec82a3c9d124ec93723a80c1))
      (.leaf 0x2e5b5f6d7c7))) (.fork (.fork (.fork (.leaf 0x7045c0f)
      (.leaf 0x64d17cc53f539a4e610ca43210093a84e95)) (.leaf 0x190b535d461)) (.fork (.fork
      (.leaf 0x15c13544d47) (.leaf 0xb3c594140c501f)) (.leaf 0x192c5f1138c3d50b1b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45f517b) (.leaf 0x57295c857115c2)) (.leaf 0x1d7f49151ad)) (.fork
      (.fork (.leaf 0x12d92f44bc7) (.leaf 0x4c051972a540c1)) (.leaf 0x2fbf703dc05))) (.fork (.fork
      (.fork (.leaf 0xb3127248bb) (.leaf 0x53c138a4b849b7)) (.leaf 0x1aa1598d5cf)) (.fork (.fork
      (.leaf 0x15cf3b1cea9) (.leaf 0x166e)) (.leaf 0x193a64c19264634bf2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37e4df7) (.leaf 0x37c09b7)) (.leaf 0x2e6543750c1)) (.fork (.fork
      (.leaf 0x5f04b1d) (.leaf 0x75c9bf0539947b46b51732aa0a49)) (.leaf 0x1bb9692da13))) (.fork
      (.fork (.fork (.leaf 0x179b)
      (.leaf 0x166456f14634e6917f4328f603d78ebf3a54e8b2fb8bc429a89c227008c5))
      (.leaf 0x2cf554354ef)) (.fork (.fork (.leaf 0x1d5f3794d77) (.leaf 0x130345cc937))
      (.leaf 0x6f21bbe6ed0ed32a60930)))) (.fork (.fork (.fork (.fork (.leaf 0x57555d3)
      (.leaf 0x165158fd5c142d101f4044c782f609a8)) (.leaf 0x1a9f4e5d301)) (.fork (.fork
      (.leaf 0x7614ca5) (.leaf 0x18b2574501f)) (.leaf 0x57694724c2903a3b48931))) (.fork (.fork
      (.fork (.leaf 0x579c941) (.leaf
      (words [0xc522ec143041c0c1, 0x8b2e2a4093123a88, 0xb2ce0b36f8d65314, 0xa692d73e4c613163,
      0x75f9d2e74a9bc]))) (.leaf 0x19055e7572f)) (.fork (.leaf 0x28a93d64f31)
      (.leaf 0xb3eacf04e1cde22c489aa))))))

/-- A part of `db8_80`. -/
def db8_80_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b7) (.leaf 0x64813803d20b11))
      (.leaf 0x16634315013)) (.fork (.fork (.leaf 0x1d77271c93b)
      (.leaf 0x3133706db856aa5a134c012fe48f10cf3b2ca8f28d49c72504932233c8c3))
      (.leaf 0x2a0b5f1d7a3))) (.fork (.fork (.fork (.leaf 0x6a85a9d)
      (.leaf 0xb9517c95164ded3234bd92f10ba6)) (.leaf 0x17995345457)) (.fork (.fork
      (.leaf 0x4e64df9) (.leaf
      (words [0xa929b493624d0923, 0x904540e0f723b40a, 0xc6130846b116e433, 0x7703d9485d314734,
      0x1c1]))) (.leaf 0x62a97424c291a23b48a99)))) (.fork (.fork (.fork (.fork (.leaf 0x42dd0b3)
      (.leaf
      (words [0x1c26f09b4247891c, 0xcdf437b0bdf2c90b, 0xe6d38d43410b73d3, 0x659ad65357154eb4,
      0xcdd64d59235f1567, 0xb3c6]))) (.leaf 0x6a1d197)) (.fork (.fork (.leaf 0xf2b316cba7)
      (.leaf 0x1d876fe9bf06f71bd26ac5a9269d1a1b491d197437ca8e24988b9)) (.leaf 0x1d85705db83)))
      (.fork (.fork (.fork (.leaf 0xa87c125) (.leaf 0xa87964757150d132588eb))
      (.leaf 0x192b59655cb)) (.fork (.fork (.leaf 0x12f73afce97) (.leaf 0xf71))
      (.leaf 0x27009b626b08ed))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35bcd6b)
      (.leaf 0x2fc04e54df62c989be)) (.leaf 0xa8250bb)) (.fork (.fork (.leaf 0x15db2a6ca73) (.leaf
      (words [0x34249c8bb05140c1, 0x4a9f2a50a902a3ca, 0xd691973b7cecd35e, 0x55e195dc51d146e4,
      0xcfb74bdc196f25aa, 0x2]))) (.leaf 0x2a2f652590b))) (.fork (.fork (.fork (.leaf 0x14cb)
      (.leaf 0x1926539cd51)) (.leaf 0x1d81544547b)) (.fork (.fork (.leaf 0x1a9737bcd63)
      (.leaf 0x51dd17324dc0c3)) (.leaf 0x1d727029aa24328c8f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x147651d147251c146e) (.leaf 0x2e585f395bd4e2d0293238bcf2f10ba6))
      (.leaf 0x17bb4e0d2ed)) (.fork (.fork (.leaf 0x6eccc3f)
      (.leaf 0xb96992c64ad5cb45f50b6407cf4e3b2cde435b4d47)) (.leaf 0x45e91704598ff43a308eb)))
      (.fork (.fork (.fork (.leaf 0x51bc931)
      (.leaf 0xc4c5d777065a61684d24649111f3382ca982a44a4824b092a23148bb)) (.leaf 0x2cfb59dd651))
      (.fork (.leaf 0x1d553d14ee1) (.leaf 0x1c16703130d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f78bdc2f68bd8) (.leaf 0x69f9a7440bc926)) (.leaf 0x1a1d4115031)) (.fork
      (.fork (.leaf 0x103b2a6ca4b) (.leaf 0xbf3dab16a75676598965857495d03294a95))
      (.leaf 0x1be3642d8a9))) (.fork (.fork (.fork (.leaf 0x25f697d25f297c25ee)
      (.leaf 0x64d19235f455cb56fd4eb407d0073238bd9)) (.leaf 0x1a8f539d46b)) (.fork (.fork
      (.leaf 0x177f369cd4d) (.leaf 0x1a1140bca9e2a70a8f)) (.leaf 0x3b78ed43b28ba9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4bb12ea) (.leaf 0x6ad9ab46ac9ab0)) (.leaf 0xb955239)) (.fork (.fork
      (.leaf 0x15c52fb4bd9) (.leaf 0x75dd94059bd5c857092363dc8f6c3da8d6f2fc0bdf29c892d23a88b9))
      (.leaf 0x2fc97605d6d))) (.fork (.fork (.fork (.leaf 0x3b2c92b) (.leaf 0x43690d03468a4a))
      (.leaf 0x1c05598d5df)) (.fork (.leaf 0x19213d24ebd) (.leaf 0x2fc4b972cf448dcc9c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3cc0f2e3cb0f2a) (.leaf 0x17e03528912))
      (.leaf 0x53c5175)) (.fork (.fork (.leaf 0x1b852a94a9b)
      (.leaf 0xbf32fc6b992e62b97ae4d761dd736ac566257a55d9437d0b6)) (.leaf 0x1d6d6a75a1b))) (.fork
      (.fork (.fork (.leaf 0x1a9b) (.leaf 0xb97938f)) (.leaf 0x179958e55bf)) (.fork (.fork
      (.leaf 0x28a137bcdc5) (.leaf 0x174b51cd30d46ac936)) (.leaf 0x485120a4800ff3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17a05e7979c5e69798) (.leaf
      (words [0xda2f60bc42c6c9c0, 0xcdf037b0d4634f4b, 0xe193834e011733aa, 0x259ad664598165c4,
      0x64a97c]))) (.leaf 0x75fd315)) (.fork (.fork (.leaf 0xeab350cd11) (.leaf 0x5745318407ca9e))
      (.leaf 0x59814f84e410c03d609b9))) (.fork (.fork (.fork (.leaf 0x18a924c491d)
      (.leaf 0xecb28dc8c522ec0c1)) (.leaf 0x1bcf5e5d747)) (.fork (.leaf 0x11653ff4ff3)
      (.leaf 0x4c38ed635b8a9e24d80c1))))))

/-- A part of `db8_80`. -/
def db8_80_12 : Bank ℕ :=
  .fork db8_80_10 db8_80_11

/-- A part of `db8_80`. -/
def db8_80_13 : Bank ℕ :=
  .fork db8_80_9 db8_80_12

/-- A part of `db8_80`. -/
def db8_80_14 : Bank ℕ :=
  .fork db8_80_6 db8_80_13

/-- A part of `db8_80`. -/
def db8_80_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x4e410c03d60df026e0145))
      (.leaf 0x1243436cff5)) (.fork (.fork (.leaf 0x192326ac91f) (.leaf 0x6f99bdc6f48930))
      (.leaf 0x1c195f85741))) (.fork (.fork (.fork (.leaf 0x5f4d7cd)
      (.leaf 0x2e5d598165e59615bc517117a45b90be3d9cf533a54ded3518d4429dca67))
      (.leaf 0x2b694e05377)) (.fork (.fork (.leaf 0xff3348cd19)
      (.leaf 0x407ced43b28d6d3588a9f24dc0c1)) (.leaf 0x166e54190ce3d989c9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3d3cf4d) (.leaf 0x3dccd0e)) (.leaf 0x1641482d17d)) (.fork (.fork
      (.leaf 0x1c1b2ceca9b) (.leaf 0x119745f4a9422ec0c1)) (.leaf 0x24316965a4f))) (.fork (.fork
      (.fork (.leaf 0x1bfb050c0c1) (.leaf 0x648d7bf5cb4de5371c923)) (.leaf 0x17bb594d5bd)) (.fork
      (.fork (.leaf 0x2a0f37bcdd3) (.leaf 0x1751)) (.leaf 0x164658f16324044bd8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3108c4030f8c3c) (.leaf 0x2b7aa8490c9)) (.leaf 0x1b85411503b))
      (.fork (.fork (.leaf 0x10d12cc4a4b) (.leaf
      (words [0x34249c8cd22ec145, 0x4a992a3c94124d89, 0xb20ec63594bdc2aa, 0xa4c012fe3da0ed23,
      0xd8175e5c0d684d30, 0x1]))) (.leaf 0x1c0564d58a9))) (.fork (.fork (.fork
      (.leaf 0x28a8a29a8a4a28a8a0) (.leaf 0x14ff51794544e5d1703d7ca6d)) (.leaf 0x1ab3544d469))
      (.fork (.fork (.leaf 0x17c337acd4b) (.leaf 0x130b468d03b)) (.leaf 0x57895d857391784040bdb))))
      (.fork (.fork (.fork (.fork (.leaf 0x4c3d30b) (.leaf 0x9d7a75c9d62756))
      (.leaf 0x144b4b8d2d9)) (.fork (.fork (.leaf 0x165331ecbdb)
      (.leaf 0x6a75a8a627946c51a53984664f6c37b8aa62a5492d24a8926)) (.leaf 0x2fcf9d76749))) (.fork
      (.fork (.fork (.leaf 0x3d849c1) (.leaf 0x1a586959a5436ccd63)) (.leaf 0x1c1759e55df)) (.fork
      (.leaf 0x6954ec7) (.leaf 0xbf2ae62b3e92473288b3a)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x28dca35) (.leaf 0x15da574117a4048bdb)) (.leaf 0x5ead01f)) (.fork (.fork
      (.leaf 0x2b7526d49a1) (.leaf 0x23348bb050c125041c0c1)) (.leaf 0x2a175f457a3))) (.fork (.fork
      (.fork (.leaf 0x1bd86f59bd46f49bd0) (.leaf 0xc792f64a2b)) (.leaf 0x17bd539d459)) (.fork
      (.fork (.leaf 0x14cf371cd3d) (.leaf 0x407cffd3b50927)) (.leaf 0x18b05d20aa7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x432d0c7) (.leaf 0x5f3901f3234bd82f10ba6)) (.leaf 0x1b8546b51a3))
      (.fork (.fork (.leaf 0x4234c55)
      (.leaf 0xc4c5d777065740576d30849011a0436d0393b40ca52aa0aa62a6ca68274c91c))
      (.leaf 0x27256f9dbcb))) (.fork (.fork (.fork (.leaf 0xb95c143) (.leaf
      (words [0xe72fb891e24708ec, 0xf483afceb53a54d, 0x2d0f683d9cf4e3d3, 0x6539d39646150b64,
      0x64b57d4599165]))) (.leaf 0x1a1157655cf)) (.fork (.fork (.leaf 0x147d3b74ea1)
      (.leaf 0x1c18)) (.leaf 0x10c442e90b03fd4a48))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36d4db3) (.leaf 0x151034d8a66)) (.leaf 0xa89d0df)) (.fork (.fork
      (.leaf 0x165d2c74a73) (.leaf 0x2fc675fdc196edd94663c18ac574517d2a60937050c0c1))
      (.leaf 0x2b97653d91d))) (.fork (.fork (.fork (.leaf 0x575c0c1) (.leaf
      (words [0x262c749be248c914, 0x4e953a0cdee2f10b, 0x2d0f533afceb53aa, 0x84e4138245d50b74,
      0x5cb53ad45d512539, 0x1935648d]))) (.leaf 0x28a553d54cd)) (.fork (.fork (.leaf 0x1bb336a4d6f)
      (.leaf 0x7065ab34c0124649110303b20d602cec9d3)) (.leaf 0x4d6134e4d10e95)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53954e1) (.leaf 0x5cbd2f74bad0293ffcdc62fb4bc4))
      (.leaf 0x19154df52f7)) (.fork (.fork (.leaf 0x705cca7)
      (.leaf 0xb3cacec6ab59415745197407ca8e29d8a72)) (.leaf 0x15b85140917))) (.fork (.fork (.fork
      (.leaf 0x53c49b9) (.leaf 0x1c0d6f2535e4d70dbe315093123148bb)) (.leaf 0x2fbf59c5663)) (.fork
      (.leaf 0x91bcf59) (.leaf 0x92324824d14da8))))))

/-- A part of `db8_80`. -/
def db8_80_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493b) (.leaf 0x54490da3dc89d1))
      (.leaf 0x14f342ed007)) (.fork (.fork (.leaf 0x1bef26b4937) (.leaf 0xaa82a78a94))
      (.leaf 0x28a15f2579d))) (.fork (.fork (.fork (.leaf 0x1a5c6969a586959a54)
      (.leaf 0x3238bd82f10ba6)) (.leaf 0x1651539d44b)) (.fork (.fork (.leaf 0x4c14d63)
      (.leaf 0x192d62855cf572d46d517d19745f4a90)) (.leaf 0x145a5140a6b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x408501f) (.leaf 0x5f497ce4320f5d2700923)) (.leaf 0x17e3490d185)) (.fork
      (.fork (.leaf 0x31332cecb31) (.leaf 0x22ec0c1)) (.leaf 0x2fc16a95aa3))) (.fork (.fork (.fork
      (.leaf 0x9c6c125) (.leaf 0x56e8ebf3ac8913)) (.leaf 0x18a557555cb)) (.fork (.fork
      (.leaf 0x10cf3d9ce81) (.leaf 0x1b82)) (.leaf 0x2b78a8428a842ec9b8))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x350cd41) (.leaf 0x54412d934d8a66)) (.leaf 0xa25d0b1)) (.fork (.fork
      (.leaf 0x14812aa4a6d) (.leaf 0x63e17904d611f0)) (.leaf 0x275d65358fd))) (.fork (.fork (.fork
      (.leaf 0xb976e57) (.leaf 0x15ba407cf543238bd92f14ba9)) (.leaf 0x1d2f530547d)) (.fork (.fork
      (.leaf 0x193537d4d55) (.leaf 0x1a11)) (.leaf 0x1d546fb1a844850c6f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e3d38b) (.leaf
      (words [0xe42f88bcf2e98922, 0x4dfa356cc8d2fb8b, 0xe2d0cb42d90243a5, 0xe59955cb570145c4,
      0x2e595f617c]))) (.leaf 0x165b4e2d2e1)) (.fork (.fork (.leaf 0x192b320cbed)
      (.leaf 0x191540a4a95)) (.leaf 0x2fc9b3e6ce5))) (.fork (.fork (.fork (.leaf 0x4c34937)
      (.leaf 0x1a63693ca91)) (.leaf 0x28bd59d5639)) (.fork (.leaf 0x1bd73cbced7)
      (.leaf 0x17e25f612ed3530914)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ade)
      (.leaf 0x1a606958ec92a38926)) (.leaf 0x645502b)) (.fork (.fork (.leaf 0xde12c44a35)
      (.leaf 0x1d2f6a49a565f096583b7ceca2a7893023348bb049c0c1)) (.leaf 0x1a1362ad8a1))) (.fork
      (.fork (.fork (.leaf 0x756dd59) (.leaf 0x2cdd596165345f4b13)) (.leaf 0x1921539d463)) (.fork
      (.fork (.leaf 0x164b376cd47) (.leaf 0x918)) (.leaf 0x19405f612383da0b2f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x47d91f447c91f0) (.leaf 0x5e8179e5e71798)) (.leaf 0x9d251f7)) (.fork
      (.fork (.leaf 0x1397323cbc7) (.leaf 0x62795cf56f501a3fd4a9524640c1)) (.leaf 0x27157505d2f)))
      (.fork (.fork (.fork (.leaf 0xc6f267c8c3) (.leaf
      (words [0xaa26a091c2450912, 0x8a6829989b426b09, 0x56cc842f6cbd02f3, 0x142cd0293ad4e953,
      0x4554e1d24446350c, 0xed72d59455c5518d, 0xadd194864c59235e, 0xb98acdd])))
      (.leaf 0x1aa559c55d5)) (.fork (.fork (.leaf 0x16713da4eab) (.leaf 0x0))
      (.leaf 0x1c0a7001bf64684a9e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3af8ebc)
      (.leaf 0x37fcb2f271c8bb)) (.leaf 0x13094685165)) (.fork (.fork (.leaf 0x6454b07)
      (.leaf 0x15d5465d17d2a38143)) (.leaf 0x1c0d6ab5a13))) (.fork (.fork (.fork (.leaf 0x18b5)
      (.leaf
      (words [0xbe26f09b2244c143, 0x4df63510be32f109, 0x5fd0c03d4cebf3ad, 0xa4e693904e292f74,
      0x17cf599165]))) (.leaf 0x2e5d54354f9)) (.fork (.fork (.leaf 0x1d7f3824d75) (.leaf 0xbd4))
      (.leaf 0x2736973a4663d249ae)))) (.fork (.fork (.fork (.fork (.leaf 0x58fd63d) (.leaf
      (words [0x672920a3526d091e, 0xd182e98b1c2c48a, 0xa54dee37b0d56353, 0x44024f583d48e9e3,
      0x38b4e0916e42f50b, 0x514ec53ad45c4e41, 0xb37593a648d7d259, 0x2cec]))) (.leaf 0x7035309))
      (.fork (.fork (.leaf 0x2b753214c71)
      (.leaf 0x703d94862bd7d8574546d46ad19745f501f34dcca53258bdc2cb8aa42a88a72))
      (.leaf 0x162e531935e4238983))) (.fork (.fork (.fork (.leaf 0x173924a4915)
      (.leaf 0x692d3163b2ca3523148bb050c125041c0c1)) (.leaf 0x1a1d5d35739)) (.fork
      (.leaf 0x2ce53d74f49) (.leaf 0xbf2afc04e5cdf62c989be))))))

/-- A part of `db8_80`. -/
def db8_80_17 : Bank ℕ :=
  .fork db8_80_15 db8_80_16

/-- A part of `db8_80`. -/
def db8_80_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2488920247891c) (.leaf 0x519092b))
      (.leaf 0x14494045007)) (.fork (.fork (.leaf 0x1a5925e4929) (.leaf 0x3ddcf6d))
      (.leaf 0x1d6d5f3574b))) (.fork (.fork (.fork (.leaf 0x191c64699186459914)
      (.leaf 0x28a25f257a3596d5c143050113208bda2f609b2)) (.leaf 0xb97d38b)) (.fork (.fork
      (.leaf 0x10d13804d1b) (.leaf 0x6fc1aa9684d23746890da43410cf40e901f3da0ed23b2ca9e2a408ba))
      (.leaf 0xd543528d223438a35)))) (.fork (.fork (.fork (.fork (.leaf 0x3db4f67)
      (.leaf 0x17d357154e7516117340a0bee2fb0a4b)) (.leaf 0x1677490d17d)) (.fork (.fork
      (.leaf 0x274f2cbcae9) (.leaf 0xb3ed0b62c4c9ad)) (.leaf 0x27516aa5a63))) (.fork (.fork (.fork
      (.leaf 0x7594145) (.leaf 0x14ff53acbd1)) (.leaf 0x17cd598d5bd)) (.fork (.fork
      (.leaf 0xff53a34e83) (.leaf 0x936)) (.leaf 0x1be66f71bd240ec930))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3274c9b) (.leaf 0x6a71a924664a8e)) (.leaf 0x1d77433d043)) (.fork
      (.fork (.leaf 0x4c64aa7) (.leaf 0x17b7)) (.leaf 0x1d5964858b3))) (.fork (.fork (.fork
      (.leaf 0xaddeb73) (.leaf 0x56e94ff517d01f3238bd92f14ba9)) (.leaf 0x1c0153c5471)) (.fork
      (.fork (.leaf 0x19053714d57) (.leaf 0x1c17703da1162857d83dc8f7035b8d6c24c492a))
      (.leaf 0x7499bbe69591e641f8c4d)))) (.fork (.fork (.fork (.fork (.leaf 0x4da5367)
      (.leaf 0x193064b992c64a138b4e0cbee)) (.leaf 0x14f14e352d7)) (.fork (.fork
      (.leaf 0x17af31bcbe3) (.leaf 0x18a462811992a549ad)) (.leaf 0x2cfba8aea03))) (.fork (.fork
      (.fork (.leaf 0x11a124c48eb) (.leaf 0x74d1bcc699135e47ccdbe3158c54)) (.leaf 0x1d8159e55e3))
      (.fork (.leaf 0x1aad3dacecb) (.leaf 0x10de4350fff)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a44a8f) (.leaf 0x7561bf042c0c7b)) (.leaf 0x18a140c5027)) (.fork (.fork
      (.leaf 0xc7b2c4ca2d) (.leaf
      (words [0x772cbca4b2744941, 0x108e3b84e0137d0d, 0x961398437d0cf432, 0xa75b1d3762e57d25,
      0x75d9d4a7509d125d, 0x3131bf26]))) (.leaf 0x2cf55f757bf))) (.fork (.fork (.fork
      (.leaf 0x702dc05) (.leaf 0x12144829200)) (.leaf 0x18ab51cd45f)) (.fork (.fork
      (.leaf 0x14f137bcd3d) (.leaf 0x684d01f)) (.leaf 0x19205ee13803d20b13)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45d5173) (.leaf 0x150253f94fc)) (.leaf 0x1d7948e51ad)) (.fork (.fork
      (.leaf 0x48ecc9b) (.leaf 0x62955cf572d03140a4bda2f60926)) (.leaf 0x2e577035c01))) (.fork
      (.fork (.fork (.leaf 0xb1b26cc8b9) (.leaf 0x166456e8ebf3ac8923)) (.leaf 0x1a9359655d5))
      (.fork (.fork (.leaf 0x15133dccea1) (.leaf 0x102f)) (.leaf 0x17ce5f117ba4614be4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37c4def) (.leaf 0x59e167059b92e33508d40))
      (.leaf 0x2e5943450bd)) (.fork (.fork (.leaf 0x5e8cafd) (.leaf 0x579d5cf45f4a98050c0c1))
      (.leaf 0x1b856875a13))) (.fork (.fork (.fork (.leaf 0x5d040c1) (.leaf
      (words [0xc429a89c227008c5, 0x8ebf3a54e8b2fb8b, 0xe691734328f603d7, 0x859515bc518d4494,
      0x597965]))) (.leaf 0x2ce753fd4eb)) (.fork (.fork (.leaf 0x1d3536f4d77)
      (.leaf 0x147245cc937)) (.leaf 0x6979a546928ecb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57455cf) (.leaf 0x64994e73544d3d)) (.leaf 0x1a8f4e1d305)) (.fork (.fork
      (.leaf 0x75f4c9b) (.leaf 0x18b262a55d1407ca9f)) (.leaf 0x15cc519092b))) (.fork (.fork (.fork
      (.leaf 0x577c935) (.leaf 0x27576521247)) (.leaf 0x18b35d2d72d)) (.fork (.leaf 0x9d74f77)
      (.leaf 0x2cfeb3d138137989ae))))))

/-- A part of `db8_80`. -/
def db8_80_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d49b3) (.leaf 0x5e4935a47c8ae9))
      (.leaf 0x165b42ed011)) (.fork (.fork (.leaf 0x1d5b26ac93d) (.leaf 0x9d3233c8bb))
      (.leaf 0x2a015efd7a3))) (.fork (.fork (.fork (.leaf 0x6a65a95) (.leaf 0x3558d4c3490d10))
      (.leaf 0x174b51f5451)) (.fork (.fork (.leaf 0x4e14de5)
      (.leaf 0x6875a134661030407cecb2a40a4824d80c3)) (.leaf 0x189c5cd0a93)))) (.fork (.fork (.fork
      (.fork (.leaf 0x42d90b442c90b0) (.leaf
      (words [0xd226a89a824548b8, 0xbda2e98a4b28a89, 0xad4e833794ca231e, 0x7407d0113da0f4f3,
      0x1fe43510d243410b, 0x4d5c153ad3814821, 0x2cf45f857bf59]))) (.leaf 0x1a4b477d197)) (.fork
      (.fork (.leaf 0xeab2f6cba9) (.leaf 0x7034a9524640c1)) (.leaf 0x1d7f706db83))) (.fork (.fork
      (.fork (.leaf 0xa804125) (.leaf 0x65215c53da4ebf247891c)) (.leaf 0x1927595d5cb)) (.fork
      (.fork (.leaf 0x12e33aace97) (.leaf 0xca7)) (.leaf 0xae4aa2aa3090df32889d2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35b8d6c35a8d68) (.leaf 0xa2d1367)) (.leaf 0xa7fd0b1)) (.fork
      (.fork (.leaf 0x15cf2a3ca71)
      (.leaf 0xbf32fc6b935d877591c196a9565c541147451b923745f4d792a7ca4828ac0c1))
      (.leaf 0x2a1f64fd90d))) (.fork (.fork (.fork (.leaf 0x51c40c1) (.leaf 0x5ee94f15164be9))
      (.leaf 0x1d6353c5481)) (.fork (.fork (.leaf 0x1a8d3794d63) (.leaf 0x1c16578d5c051c930d))
      (.leaf 0x1d6e7019a9e4318c8d)))) (.fork (.fork (.fork (.fork (.leaf 0x518d45d)
      (.leaf 0xa25992d5f157bf59855cb40a501137bcde7371cbed2f68bd8)) (.leaf 0x17a34dcd2eb)) (.fork
      (.fork (.leaf 0x6ad4ca5) (.leaf 0x313165212403294b3924708b9)) (.leaf 0xbde2f508c5))) (.fork
      (.fork (.fork (.leaf 0x5194927) (.leaf 0x1ab1465cca5274c927)) (.leaf 0x2cdb596d651)) (.fork
      (.leaf 0x1c173dc4ed7) (.leaf 0x7071c124c24d6c2a70934)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f50bd22f40bce) (.leaf 0x17a25e6101f)) (.leaf 0x194f437d02b)) (.fork (.fork
      (.leaf 0x101329cca4b) (.leaf 0x74f5b85686da1362897a24c4930a46a91a2407ceda3b48aa52a6492d))
      (.leaf 0x1b8362cd8a9))) (.fork (.fork (.fork (.leaf 0x248e923248a9222486)
      (.leaf 0x2cdd64ad7cc5f157bf598d45d4e0901f401ce952f8cbd92f10b11)) (.leaf 0x1a1d51f5469))
      (.fork (.fork (.leaf 0x173d3594d51) (.leaf 0x174f)) (.leaf 0x35e0d6e3590b9d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x491d241) (.leaf 0x69c1a6e69b1a68)) (.leaf 0xb3b523d)) (.fork (.fork
      (.leaf 0x150b326cbd5) (.leaf 0x59c4ff32a54a7729240c1)) (.leaf 0x2e6575fdd69))) (.fork (.fork
      (.fork (.leaf 0xdff271c8cd) (.leaf 0x17c95ee8be9)) (.leaf 0x1c05598d5db)) (.fork
      (.leaf 0x17e33dcceb5) (.leaf 0xa852a0aa80120b3190afc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b84edb) (.leaf 0x1940355891e)) (.leaf 0x539d175)) (.fork (.fork
      (.leaf 0x1aa92cc4a91) (.leaf 0x7605c1b6ac5a132ce4aa82a9894024f893624d08bb))
      (.leaf 0x1d4569d5a1b))) (.fork (.fork (.fork (.leaf 0x1a6b) (.leaf
      (words [0xe534f4bdf26dc91e, 0xd0113ff4e953a0cd, 0x18d38e4e050b0407, 0xf5cb55c553c54eb5,
      0x17b]))) (.leaf 0x175157a55c1)) (.fork (.fork (.leaf 0x289d3794dc7) (.leaf 0x144))
      (.leaf 0xf3e3cd0f2a3a04ba6)))) (.fork (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748)
      (.leaf 0xb98d923594d5c553c54eb4e050d83da0f663aace953788b1229c89aa247891c)) (.leaf 0x75ed317))
      (.fork (.fork (.leaf 0xe8b348cd0f) (.leaf 0x64d1659572cbf3))
      (.leaf 0x59794f64e390be3d589b5))) (.fork (.fork (.fork (.leaf 0x17e12744913)
      (.leaf 0x2ceca3723348bb)) (.leaf 0x1aa55f6573d)) (.fork (.leaf 0x2fc13da4f5f)
      (.leaf 0x40a8d5a2fc8922))))))

/-- A part of `db8_80`. -/
def db8_80_20 : Bank ℕ :=
  .fork db8_80_18 db8_80_19

/-- A part of `db8_80`. -/
def db8_80_21 : Bank ℕ :=
  .fork db8_80_17 db8_80_20

/-- A part of `db8_80`. -/
def db8_80_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23388cc) (.leaf 0x15ba4ba901a3ac8913))
      (.leaf 0x1313410cffd)) (.fork (.fork (.leaf 0x1941272491f)
      (.leaf 0x7061b8362d98b04c3d3083fd4ed535a0a98292c94123a80c1)) (.leaf 0x1d2f5e4574d))) (.fork
      (.fork (.fork (.leaf 0x18ae62b18aa62a18a6) (.leaf
      (words [0x8531e4b1b29a09b5, 0x14f6539ce9534e0c, 0xef5671598165e53e, 0xa5f517cf5f257c25,
      0xe58b95acf064d592, 0xb97a]))) (.leaf 0xb3cd387)) (.fork (.fork (.leaf 0x103b35acd1b)
      (.leaf 0x1d7f7015a1362b9305465d173436d02f407cf723b20d5e2a44a8e)) (.leaf 0x92224608b9))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d7cf5d) (.leaf 0x2ce764d592354094eb5189460))
      (.leaf 0x596517f)) (.fork (.fork (.leaf 0x24312b84ad7) (.leaf 0xa9422ec0c1))
      (.leaf 0x248f6acda4b))) (.fork (.fork (.fork (.leaf 0x1d1b)
      (.leaf 0x5f4972d518d1733794dc72700923)) (.leaf 0x17c559655bf)) (.fork (.fork
      (.leaf 0x2b8137ecddb) (.leaf 0xaa9)) (.leaf 0x5ec17a65e710212f90914))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31e8c78) (.leaf 0x14fc53c91752f38a66)) (.leaf 0x1c0d433d03b)) (.fork
      (.fork (.leaf 0x482cb01) (.leaf
      (words [0xd325048ea05140c1, 0x4aa22a44a7429c09, 0xb20d6f351cd232ce, 0x83fc8f683d98ed53,
      0x1ad466117d45e10d, 0x1242490123848dd, 0x51ed47751a54604c, 0xb05f0974e57a5509,
      0x5d5b6fc9bee62d98, 0xb3eecf0760]))) (.leaf 0x1c1765258af))) (.fork (.fork (.fork
      (.leaf 0xa846a0d) (.leaf 0x517d2f54b5ce95)) (.leaf 0x1bf5539d473)) (.fork (.fork
      (.leaf 0x18ab35acd57) (.leaf 0x31313824b39)) (.leaf 0x5d2173e5cd0be7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4d1d345) (.leaf 0xb3d2cf2b3c2cec)) (.leaf 0x14d74dbd2d9)) (.fork (.fork
      (.leaf 0x16773294bdf) (.leaf 0x192362851992a549c0)) (.leaf 0x2e4fa2be8a5))) (.fork (.fork
      (.fork (.leaf 0x42dc9ad) (.leaf 0x3824a3523348bb)) (.leaf 0x1d6d598d5e7)) (.fork
      (.leaf 0x1a6f3cbcecd) (.leaf 0x3dc0f663a5cd0e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29b4a69) (.leaf 0x1bca69891f24228c53)) (.leaf 0x17c1430501f)) (.fork (.fork
      (.leaf 0xb9f28dca2d) (.leaf
      (words [0x97437d0cf2a38926, 0xda1348f11f647d11, 0x519ab16a49a61686, 0x69d7e724761dd797,
      0xa8aaa1]))) (.leaf 0x2cdd5f057bf))) (.fork (.fork (.fork (.leaf 0x6fddbf1)
      (.leaf 0x4e5d0ca4320f5d3a54e81)) (.leaf 0x17d153fd451)) (.fork (.fork (.leaf 0x14e7379cd3b)
      (.leaf 0x4c34ed5)) (.leaf 0x641979e4d991fe3cb8af5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x437d0d9) (.leaf 0x51614565151450)) (.leaf 0x1c1749151a3)) (.fork (.fork
      (.leaf 0x45ccbd5) (.leaf 0x465ca9524540c1)) (.leaf 0x2b7d7015be7))) (.fork (.fork (.fork
      (.leaf 0xa8f249c8b9) (.leaf 0x64b55ba4bdd2eb407cebf3a2c9ac)) (.leaf 0x1a6d58d55d1)) (.fork
      (.fork (.leaf 0x14f13d54e9f) (.leaf 0x1237)) (.leaf 0x53f94f453a91752f40a68))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x376cdd7) (.leaf 0x17cc5f08be2)) (.leaf 0xae3d0df))
      (.fork (.fork (.leaf 0x5cd4a95) (.leaf 0x7579bf66a390b6)) (.leaf 0x2e5f653d92d))) (.fork
      (.fork (.fork (.leaf 0x164f) (.leaf 0x193a35449c1)) (.leaf 0x2b7753c54df)) (.fork (.fork
      (.leaf 0x1c0137c4d6f) (.leaf 0x6e0d47245ccd6e)) (.leaf 0x162a58816163aaca72)))) (.fork (.fork
      (.fork (.fork (.leaf 0x544d511) (.leaf 0xa2a28a464bd91542ecc8426e09b4))
      (.leaf 0x1a114c252ff)) (.fork (.fork (.leaf 0x74bcc57)
      (.leaf 0x62c931246a8eda2aa0aa6250093e244c8ed)) (.leaf 0x571145c4bd10243af0923))) (.fork
      (.fork (.fork (.leaf 0x570c923)
      (.leaf 0x9d59d7e74d1d31692d3184c58ecb382cd603150c482a6c8c522ec143041c0c1))
      (.leaf 0x2fc959f5663)) (.fork (.leaf 0x97acf6d) (.leaf 0x27569d3135d))))))

/-- A part of `db8_80`. -/
def db8_80_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268099e) (.leaf 0x189e4bf91963b18a8f))
      (.leaf 0x15d140c5013)) (.fork (.fork (.leaf 0x1c112724933)
      (.leaf 0x7065b836ad9ab4684d0de437103135d4a8f23348bb)) (.leaf 0x28b35f3d799))) (.fork (.fork
      (.fork (.leaf 0x6a15a7f) (.leaf 0xbf26fbfb962cf048dce093558d4c3440c9823b48b9))
      (.leaf 0x166353fd449)) (.fork (.fork (.leaf 0x4d54db3) (.leaf
      (words [0xa42a4093624d00c3, 0x501f3b48df835dca, 0x5f50d543290c840c, 0xa4e6130a4c151974,
      0x5cf572d48051b539, 0x89a9e6a7594f6285, 0x2e5a6a]))) (.leaf 0x57295c045f8a73)))) (.fork
      (.fork (.fork (.fork (.leaf 0x40ed039)
      (.leaf 0x2fc2b959935594d4eb43150b72cb8b27292c8eb230c8bb)) (.leaf 0x64cd18d)) (.fork (.fork
      (.leaf 0xdf53234b9d) (.leaf 0x650523724508ec)) (.leaf 0x1d5b6fcdb85))) (.fork (.fork (.fork
      (.leaf 0x275b) (.leaf 0xbf32fc659954fd432cf73)) (.leaf 0x190b58fd5cb)) (.fork (.fork
      (.leaf 0x11973b1ce8b) (.leaf 0xc9b)) (.leaf 0xadfaa16a2b90c732389be))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x356cd55) (.leaf 0x1ab04c04d5e2a38926)) (.leaf 0xa29d0c1)) (.fork
      (.fork (.leaf 0x14ff2c9ca69) (.leaf 0x9c95d346f9dbcc69fda6436f4c54)) (.leaf 0x2a01648590d)))
      (.fork (.fork (.fork (.leaf 0xbf16fc1) (.leaf 0xa85a8ae43210c632389be))
      (.leaf 0x1d59539d481)) (.fork (.fork (.leaf 0x1a4b3694d65) (.leaf 0x75a57cd5eed7502a90aa2))
      (.leaf 0x1d5e6fd9a8e42d8c7b)))) (.fork (.fork (.fork (.fork (.leaf 0x4e65397)
      (.leaf 0x4b5cffd3a84e95)) (.leaf 0x172d4bd52eb)) (.fork (.fork (.leaf 0x6994c55)
      (.leaf 0x573902e24dc929)) (.leaf 0x29c8a6829288b9))) (.fork (.fork (.fork (.leaf 0x4e649c1)
      (.leaf 0x6951a4a3b54dbc35bcd63041c0c1)) (.leaf 0x2a2159c563f)) (.fork (.leaf 0x1c153daced5)
      (.leaf 0x6ac1aa64c04d5e2a38926)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cc0b2e) (.leaf 0x25c69178f4d)) (.leaf 0x1933431d029)) (.fork (.fork
      (.leaf 0x3b2ca95) (.leaf 0x75b1c046a710c4)) (.leaf 0x1a8b648d8a1))) (.fork (.fork (.fork
      (.leaf 0x75cdd6d) (.leaf
      (words [0xc6351cbd02f38bc4, 0xf303cb8e953794d, 0xda10c7401cf623d8, 0xd512539a4e613814,
      0x5cb53f54eb533145, 0x5191064297cf5e65, 0xadb2a04a7f991a64]))) (.leaf 0x192d53c5463)) (.fork
      (.fork (.leaf 0x165937bcd47) (.leaf 0x1457)) (.leaf 0x250093624b08c3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x48292084819204) (.leaf 0x63f98fc63e18f6)) (.leaf 0xa82520b)) (.fork (.fork
      (.leaf 0x14e731ecbcf) (.leaf 0x5d417465cf10202fa0be6)) (.leaf 0x2a2f761dd4b))) (.fork (.fork
      (.fork (.leaf 0xd2523b48cf) (.leaf 0x65217e04900f70)) (.leaf 0x1bfb596d5d9)) (.fork
      (.leaf 0x17a33cd4eb5) (.leaf 0x1d6e7591d5a46b4aa4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b58ed43b48ed0) (.leaf 0x17c259955c8570950254013964e50f5c3a84bdf2c94a67))
      (.leaf 0x1465465d175)) (.fork (.fork (.leaf 0x1a1d2a94a91)
      (.leaf 0x2fccbf19c0d6ac519945f4d792a38143)) (.leaf 0x1c196ac5a11))) (.fork (.fork (.fork
      (.leaf 0x64b4145) (.leaf 0x53f93964318f5e27009be)) (.leaf 0x3133544d509)) (.fork (.fork
      (.leaf 0x8104df9) (.leaf 0xd43)) (.leaf 0x2c20afe2bd0a4928b08ba)))) (.fork (.fork (.fork
      (.fork (.leaf 0x166a59a16665991662)
      (.leaf 0xb3759205efd664598165a570538d407d01131e0bdf2f60b11)) (.leaf 0x707d30d)) (.fork (.fork
      (.leaf 0x2e4d3234c83) (.leaf 0x5745302407caa9)) (.leaf 0x59514ec4e110b43d309a9))) (.fork
      (.fork (.fork (.leaf 0x17912604913) (.leaf 0x1d784c58d772a9093c)) (.leaf 0x1a995f2573d))
      (.fork (.leaf 0x2e573d9cf53) (.leaf 0xbf0aa18a2c25e091e21a88101ed87021aa05f41500))))))

/-- A part of `db8_80`. -/
def db8_80_24 : Bank ℕ :=
  .fork db8_80_22 db8_80_23

/-- A part of `db8_80`. -/
def db8_80_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b492b) (.leaf 0x53989ad))
      (.leaf 0x14e742cd007)) (.fork (.fork (.leaf 0x1aa5271c92d) (.leaf 0x1be86a01210))
      (.leaf 0x28975eed799))) (.fork (.fork (.fork (.leaf 0x64c592d) (.leaf
      (words [0x67292ca2a26d8143, 0xcbdf2f60ba62c44a, 0x790d38326cc822f8, 0x44e30f563a54dec3,
      0x512539d45e517145, 0x97ba59ad6645705, 0x64a99225f517c95f, 0xbf02e63b952cf1])))
      (.leaf 0xbf1d39b)) (.fork (.fork (.leaf 0x11a135a4d23) (.leaf 0x465d02f407ced43b2ca91))
      (.leaf 0x409901c3ff8ff43a08a4b)))) (.fork (.fork (.fork (.fork (.leaf 0x3ff8ffc)
      (.leaf 0x5f4d4583d70d513234bdf2f10ba6)) (.leaf 0x17994805185)) (.fork (.fork
      (.leaf 0x2ce52c94b11) (.leaf 0x2fccbf19c0d6ac54e6465d0df42d8d792a38143))
      (.leaf 0x2cf16aa5a8b))) (.fork (.fork (.fork (.leaf 0x2487)
      (.leaf 0x17cf5991463514139b4bad17f3afceb52f8c9c026f892323b48c5)) (.leaf 0x17d359ad5c1))
      (.fork (.fork (.leaf 0x10393b44e81) (.leaf 0x130f)) (.leaf 0xada2a00a2610b331e09a8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3468d18) (.leaf 0x2fbeb9592393258b2e))
      (.leaf 0x25f7437d085)) (.fork (.fork (.leaf 0x14652a44a6d)
      (.leaf 0x686d8b362918a251ed4695189460)) (.leaf 0x1d7765058b1))) (.fork (.fork (.fork
      (.leaf 0xb3d6cf1) (.leaf 0x16324d88f2a)) (.leaf 0x1c0d542d477)) (.fork (.fork
      (.leaf 0x1915376cd5b) (.leaf 0x75e5a115d2cc9d2aa492a)) (.leaf 0x74c9bca69891f24228c57))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e193844e09380)
      (.leaf 0x65017d85f397c559955c4570138b432ce9537e8c8d2f88bdf2e98919)) (.leaf 0x15cf4bfd2e1))
      (.fork (.fork (.leaf 0x629cbf3) (.leaf 0x760524346b494024f88ed)) (.leaf 0x2fcfae56b7b)))
      (.fork (.fork (.fork (.leaf 0x121126848ed) (.leaf 0x692ceca)) (.leaf 0x288758fd635)) (.fork
      (.leaf 0x6ecced7) (.leaf 0x151254212d934e0a68)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca9d) (.leaf 0x53014b63a84a66)) (.leaf 0x6425029)) (.fork (.fork
      (.leaf 0xd5f2a3ca35) (.leaf 0xed43b2c8cd22ec143041c0c1)) (.leaf 0x2e615f857c3))) (.fork
      (.fork (.fork (.leaf 0x707dc19) (.leaf 0x17cd4e68f6237ecc8d2f10ba6)) (.leaf 0x1917537d45d))
      (.fork (.fork (.leaf 0x15d53594d47) (.leaf 0x1028)) (.leaf 0x19305f213903d60b1d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x463918c) (.leaf 0x58e163658d1632)) (.leaf 0x25a147c51e7))
      (.fork (.fork (.leaf 0x12ed2f94bc7) (.leaf 0x18a157291972a540c1)) (.leaf 0x2fc37035c0b)))
      (.fork (.fork (.fork (.leaf 0xb9f233c8c5) (.leaf 0x2e62b3e99485f812433dc0ca2))
      (.leaf 0x1aa3598d5d3)) (.fork (.fork (.leaf 0x16593d54ea9) (.leaf 0x1671))
      (.leaf 0x1a9c6a49a88465ca8e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a08e80)
      (.leaf 0x29d8a6c)) (.leaf 0x2fc543550cb)) (.fork (.fork (.leaf 0x629ca9b)
      (.leaf 0xbf32fc6761dc19437ca98292ca2b050c0c1)) (.leaf 0x1be769fda11))) (.fork (.fork (.fork
      (.leaf 0x17b9) (.leaf
      (words [0xb424789142308143, 0xba629b0a6a26f89, 0x530c8f320cbcf2f1, 0x537d8df037b8de03,
      0x38c4e0d0c13d50eb, 0xf97b653d54e74e55, 0x64b57d45f3d7c95e, 0x2e5a]))) (.leaf 0x2cff544d4e7))
      (.fork (.fork (.leaf 0x1d6937c4d79) (.leaf 0x1173)) (.leaf 0x74c9d287478edb2a9093c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x577d5db) (.leaf
      (words [0x4c3460a672920a35, 0x4f493a78e953558d, 0x8e916e42d10b2402, 0x5b3c193e53ad45c4,
      0xb3f2cf]))) (.leaf 0x6a95305)) (.fork (.fork (.leaf 0x248f329cc43) (.leaf 0x4c08eca))
      (.leaf 0x57614704c210383b40937))) (.fork (.fork (.fork (.leaf 0x59649b5)
      (.leaf 0x692d3163b2cdb33158a9028d492823148bb050c125041c0c1)) (.leaf 0x19155ec572d)) (.fork
      (.leaf 0x2a033d2cf37) (.leaf 0xb982e564e34dea2c689b2))))))

/-- A part of `db8_80`. -/
def db8_80_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bd) (.leaf 0x64f92363d98b2f))
      (.leaf 0x173940c501d)) (.fork (.fork (.leaf 0x1d7f2744941) (.leaf 0xecb233c8c322ec0c1))
      (.leaf 0x2a0f5f157a3))) (.fork (.fork (.fork (.leaf 0x1ab66ad1ab26ac1aae)
      (.leaf 0x1458407cd47)) (.leaf 0x17a35355459)) (.fork (.fork (.leaf 0x145f355cd39)
      (.leaf 0x46a901f3b50913)) (.leaf 0x18a65cf8a9d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x42fd0bd) (.leaf 0x2e5959754f54340f68)) (.leaf 0x1aa548e5197)) (.fork (.fork
      (.leaf 0xf553214ba9) (.leaf 0x15db40e4aa52a6ca68)) (.leaf 0x24316ef5bb3))) (.fork (.fork
      (.fork (.leaf 0xadd4145) (.leaf 0x2e56652194064d57d8433cf683494c96247891c))
      (.leaf 0x1939598d5c5)) (.fork (.fork (.leaf 0x13833d2ce97) (.leaf 0x10df))
      (.leaf 0xf5c3d48f483a2cba6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35e4d73)
      (.leaf 0x10ca43010b6)) (.leaf 0xa84d0c5)) (.fork (.fork (.leaf 0x15e12a8ca77) (.leaf
      (words [0x8f28d092922e00c1, 0x8d792cc0a9f2a50a, 0x65d17d3d98eda3b1, 0x51d146e4c492fe4,
      0xc196e0daa559714f, 0xb936cf07591]))) (.leaf 0x2b6f649d91d))) (.fork (.fork (.fork
      (.leaf 0x53c4145) (.leaf 0xe953a2ce81)) (.leaf 0x1d7f544d481)) (.fork (.fork
      (.leaf 0x1aa137e4d63) (.leaf 0x1c197031ab66ad17e040bcf703b2cb3b2a94a49))
      (.leaf 0x75f9c166ab8ca5)))) (.fork (.fork (.fork (.fork (.leaf 0x51f547b)
      (.leaf 0xb98e8c4a29a8a059f565d3d64f2c3824dc33504d0f2bd8af429dca35)) (.leaf 0x17cf4e5d2ed))
      (.fork (.fork (.leaf 0x7034c97) (.leaf 0x19485745243407cf723dc0a8f24dc929))
      (.leaf 0x117c45c88ed))) (.fork (.fork (.fork (.leaf 0x51fc941)
      (.leaf 0x1c196ad9ab4698da59684d300491924443790dc3b20e0b358092c24a88cd))
      (.leaf 0x2e4d599565b)) (.fork (.leaf 0x1d733d8cee1) (.leaf 0x7609d784c4cd742a9093c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa0be62f90be2)
      (.leaf 0x271e9c5108b3148982)) (.leaf 0x1aa5434502f)) (.fork (.fork (.leaf 0x10892ba4a49)
      (.leaf 0xb3eecec6a297c2407cecb3804b392aa4a9b2a3c9d324c492805140c1)) (.leaf 0x1bed64558a9)))
      (.fork (.fork (.fork (.leaf 0x27409cfa73c9cea738) (.leaf 0x5f154eb4bb501f3af8eb3))
      (.leaf 0x1a9953c5469)) (.fork (.fork (.leaf 0x17993714d51) (.leaf 0x1c1a6ac9aa5466502f))
      (.leaf 0x4c6130e4c10bc7)))) (.fork (.fork (.fork (.fork (.leaf 0x4c152ff)
      (.leaf 0x75c9d7075b1d6a)) (.leaf 0xb995247)) (.fork (.fork (.leaf 0x5774bdf)
      (.leaf 0x17e1490c9182458914)) (.leaf 0x313375fdd77))) (.fork (.fork (.fork (.leaf 0x3b7c93f)
      (.leaf 0x13183b7cd78)) (.leaf 0x1c0d59bd5db)) (.fork (.leaf 0x193f3d9cebd)
      (.leaf 0xbef2e54b3b123b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ce4f35)
      (.leaf 0x45f1172)) (.leaf 0x5405175)) (.fork (.fork (.leaf 0x1bc92ba4a99)
      (.leaf 0x1d7e23348bb050c0c1)) (.leaf 0x1d7b6a95a1d))) (.fork (.fork (.fork (.leaf 0x6ed40c1)
      (.leaf
      (words [0xee2f68bd82f4091e, 0xd011401cde53544b, 0x9455c153ad45740a, 0x4a7f99235e6572d5,
      0x2a0]))) (.leaf 0x17a358fd5bb)) (.fork (.fork (.leaf 0x28a137bcdc9) (.leaf 0x17ba))
      (.leaf 0x4df13724da0ffd)))) (.fork (.fork (.fork (.fork (.leaf 0x5efd7bb) (.leaf
      (words [0x1227009b4247891c, 0x4bda2f60bc42c70b, 0xa54df037b0d4634f, 0x553d54e74e011733,
      0x7c259ad66459815c, 0xb3c192d6481]))) (.leaf 0x27334e0d35b)) (.fork (.fork
      (.leaf 0xec7357cd0f) (.leaf 0x1ab36a95739357cd252a3c92a24788b9))
      (.leaf 0x59914fc4e510c43d709bf))) (.fork (.fork (.fork (.leaf 0x18b324ec91d)
      (.leaf 0xbf32fc6ae5e75f9cadbed6ac5a9269fda6147d91f4465ca8e)) (.leaf 0x1bf75efd747)) (.fork
      (.leaf 0x11a140e4ff3) (.leaf 0x13183b80d782aa0940))))))

/-- A part of `db8_80`. -/
def db8_80_27 : Bank ℕ :=
  .fork db8_80_25 db8_80_26

/-- A part of `db8_80`. -/
def db8_80_28 : Bank ℕ :=
  .fork db8_80_24 db8_80_27

/-- A part of `db8_80`. -/
def db8_80_29 : Bank ℕ :=
  .fork db8_80_21 db8_80_28

/-- A part of `db8_80`. -/
def db8_80_30 : Bank ℕ :=
  .fork db8_80_14 db8_80_29

/-- A part of `db8_80`. -/
def db8_80_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106)
      (.leaf 0x4e310bc3d50dec3210b1c26d0143)) (.leaf 0x12394344ff5)) (.fork (.fork
      (.leaf 0x190d265491d) (.leaf
      (words [0x393fd4a9824c00c1, 0x51f647d108e42310, 0x65bfa6f71bc96a1, 0xcbf1ab979d7e7247,
      0x2fc]))) (.leaf 0x1c115f65743))) (.fork (.fork (.fork (.leaf 0x5f3d7cd)
      (.leaf 0x1660597965856f145c45e916e3d4ce9e3a54ded3518d443464d1129dca67))
      (.leaf 0x2a0b4e2d36d)) (.fork (.fork (.leaf 0xf5f37dcd11)
      (.leaf 0x193462b98a959c15e257515cf46b51a3407cd792a7c0c1)) (.leaf 0x166e54190ce3d989c7))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d3cf49) (.leaf 0x3dd8f6c)) (.leaf 0x15e146b517f))
      (.fork (.fork (.leaf 0x1c172ceca99) (.leaf 0x574517d35e4a98050c0c1)) (.leaf 0x1d7f6ac5a1d)))
      (.fork (.fork (.fork (.leaf 0x6fa40c3)
      (.leaf 0x5f217bf5cb565157154635141381461517f407d0113ad4e953794bd026dc91e))
      (.leaf 0x17a358fd5c1)) (.fork (.fork (.leaf 0x2a0f37bcdd1) (.leaf 0x174b))
      (.leaf 0x14de53514ca4024bce))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fccbed)
      (.leaf 0x2a16a2b90c532389be)) (.leaf 0x1ab3436d031)) (.fork (.fork (.leaf 0x10c72c9ca4b)
      (.leaf 0x2cf0b3b1ab36aa530043690d0433d0303da0ec8382cd1a26b4927)) (.leaf 0x1bfb64ad8a9)))
      (.fork (.fork (.fork (.leaf 0xa24288e) (.leaf 0x5f1501f3238bd92f14ba9))
      (.leaf 0x1aa95425469)) (.fork (.fork (.leaf 0x17bd3794d51) (.leaf 0x1aa468451992a38929))
      (.leaf 0x57915da574117a4048bd9)))) (.fork (.fork (.fork (.fork (.leaf 0x4c3d309)
      (.leaf 0x9d2a7489d12742)) (.leaf 0xbf35247)) (.fork (.fork (.leaf 0x1633316cbd9)
      (.leaf 0xed635b4a95)) (.leaf 0x2fc99d76743))) (.fork (.fork (.fork (.leaf 0x3d5c9b9)
      (.leaf 0x13023b7cd7835b8b9f)) (.leaf 0x1c1959e55d9)) (.fork (.leaf 0x694cecb)
      (.leaf 0x2fceb99acfe490cca6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28b0a2a)
      (.leaf 0x147a51c116e4018bd5)) (.leaf 0x5e7d021)) (.fork (.fork (.leaf 0x29f7267c995)
      (.leaf 0x93123348bb050c125041c0c1)) (.leaf 0x2a135f3d7a3))) (.fork (.fork (.fork
      (.leaf 0x6f2dbc9) (.leaf 0x401cea13a0cd3c34e8d11)) (.leaf 0x17bf539d457)) (.fork (.fork
      (.leaf 0x14b336acd3d) (.leaf 0x57414684c010303b20940)) (.leaf 0x62d174c4c511ac3b70aa5))))
      (.fork (.fork (.fork (.fork (.leaf 0x432d0c5) (.leaf
      (words [0xa62c48a2a26a8143, 0xcde234e0c822f7cb, 0x44f593ad4e8337b, 0x43150c142cd01f4,
      0x4f5515538b4e0d0d, 0xd966b59755c153fd, 0xbf097e25f517c959]))) (.leaf 0x1ab3490d199)) (.fork
      (.fork (.leaf 0x40a4bf1) (.leaf 0x6521240382cca5274c91c)) (.leaf 0x25cf6fddbc5))) (.fork
      (.fork (.fork (.leaf 0x2cf7) (.leaf
      (words [0x562fb891e24708ec, 0xf483ad4e95379cd, 0x2d90b43d9cf4e3d3, 0x459594e74e591854,
      0x64b57d45cb566]))) (.leaf 0x194959e55c5)) (.fork (.fork (.leaf 0x14553ad4ea1)
      (.leaf 0x1c10)) (.leaf 0x10c642f10b23fcca4a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36acda9) (.leaf 0xb0a2c00af6)) (.leaf 0xa88d0d5)) (.fork (.fork
      (.leaf 0x165b2c6ca71) (.leaf 0x4c0894104240c1)) (.leaf 0x2b956525915))) (.fork (.fork (.fork
      (.leaf 0x15c7) (.leaf 0x5994c8f2f64a71)) (.leaf 0x289b53ad4cd)) (.fork (.fork
      (.leaf 0x1bb936a4d6d) (.leaf 0x6e0da8e576547245ccecb3580937))
      (.leaf 0x36e8db03698d1128d88ce)))) (.fork (.fork (.fork (.fork (.leaf 0x14e453894e053794dc)
      (.leaf 0x138a4b5d17327009ac)) (.leaf 0x19174ddd2f5)) (.fork (.fork (.leaf 0x705cca1)
      (.leaf 0x18b95745196407cecb)) (.leaf 0x56f14544bb101c3ad0915))) (.fork (.fork (.fork
      (.leaf 0x53c49b3) (.leaf 0x6f30ed43b2cdbc35b4d652a70934041c0c1)) (.leaf 0x2e6759f5659))
      (.fork (.leaf 0x1d7f3dd4ee1) (.leaf 0x7601d764c64d722a8893a))))))

/-- A part of `db8_80`. -/
def db8_80_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc935) (.leaf 0x59b90ce3d989c7))
      (.leaf 0x14f142fd007)) (.fork (.fork (.leaf 0x1bc92604931) (.leaf
      (words [0xbb050c12504200c1, 0xc94124cc92723348, 0x5c8d602aa4a992a3, 0x4bf92473b20ec63,
      0xb856aa5a1b4c2930, 0x1d817079c0d6f9d]))) (.leaf 0x289f5efd7a1))) (.fork (.fork (.fork
      (.leaf 0x6871a1a) (.leaf
      (words [0x77299ca4826c8143, 0xc822f68bd82c44a, 0xd4ce9537b4d4434e, 0xf45b90c042e901f3,
      0x66457054e7517117, 0x64897c95ee9]))) (.leaf 0x1653539d449)) (.fork (.fork (.leaf 0x4c0cd63)
      (.leaf
      (words [0x382a88a9a2a600c3, 0xd1ad45f4ca52fccb, 0x77d5cb51cd46d490, 0xf7065c1162a55e75,
      0x1d7]))) (.leaf 0x51714524b5916e3a78a69)))) (.fork (.fork (.fork (.fork (.leaf 0x408501b)
      (.leaf 0x17d340a4bd4)) (.leaf 0x5edd185)) (.fork (.fork (.leaf 0x2fc12cc4b27) (.leaf
      (words [0xa82a90a9528d492d, 0x4d793558d24326ca, 0xd3550453991ab466, 0x16aa593e62817d45,
      0xd8775e5c0d6fc1ab, 0x1]))) (.leaf 0x2e616ac5a93))) (.fork (.fork (.fork (.leaf 0x97cc109)
      (.leaf 0x54094fe53d54e74e5938c42d8f5e3d50dec3234bd42f48a6c29a89bf26d0143))
      (.leaf 0x17e159e55bb)) (.fork (.fork (.leaf 0x10c53d74e81) (.leaf 0x1c0d))
      (.leaf 0xadd2a0ca2910bb32109b4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34f4d39)
      (.leaf 0x2e62b3e92473288b3a)) (.leaf 0x275d437d08d)) (.fork (.fork (.leaf 0x147b2a8ca67)
      (.leaf
      (words [0x982a54a4824c40c1, 0x903a3b48ca62ce4a, 0xc2924147dd17d423, 0x959d946a519135e4,
      0xb3fa75f9cf1bc]))) (.leaf 0x1d7f65258b9))) (.fork (.fork (.fork (.leaf 0xb966e55)
      (.leaf 0x64b54f5517538d)) (.leaf 0x1c175445477)) (.fork (.fork (.leaf 0x192f37bcd5b)
      (.leaf 0xa75)) (.leaf 0x1d4a6f89a7a4828c67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e4138e4e3138a) (.leaf
      (words [0xe42f88bdf2e98919, 0xe9537e8d5b3234b, 0x17138b432d0b6409, 0x85f3966557115c05,
      0x2e5965017d]))) (.leaf 0x16534e0d2e3)) (.fork (.fork (.leaf 0x190d3194bed)
      (.leaf 0x6f69a1164518b762a55d1572d03140a4bda2bd892d)) (.leaf 0x2e63b3eecdd))) (.fork (.fork
      (.fork (.leaf 0x4c0c92d) (.leaf 0x1bcc6f01bbe6ee0ed436ccd6d2a70934)) (.leaf 0x28af598d639))
      (.fork (.leaf 0x6f3ced5) (.leaf 0x17e25f612eb3530914)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2aa4aa7) (.leaf 0x63c18e63afc91e)) (.leaf 0x646d029)) (.fork (.fork
      (.leaf 0xdc32bcca35) (.leaf
      (words [0x3324b48bb049c0c1, 0x4a2b274494024f89, 0x5e4b2f2a64a95292, 0xa4c210d44348ed73,
      0xa6165197c2596130, 0x1dd2f6f51ab16a49, 0xbf32fc676]))) (.leaf 0x31335f8d7d9))) (.fork (.fork
      (.fork (.leaf 0x1d547549d507539d4c)
      (.leaf 0x5f317c45ee965853ad3944e3138a43010be3234bd92f10ba9)) (.leaf 0x1927539d45d)) (.fork
      (.fork (.leaf 0x16413744d47) (.leaf 0x1020)) (.leaf 0x193a5f4939a3d88b27)))) (.fork (.fork
      (.fork (.fork (.leaf 0x46b51ab) (.leaf 0x5cf173a5ce1734)) (.leaf 0x9d0d1f3)) (.fork (.fork
      (.leaf 0x138d3214bc7) (.leaf 0x15d14c113024b8d02f3fd4ea9)) (.leaf 0x25a174c5d27))) (.fork
      (.fork (.fork (.leaf 0xc5d26348c5) (.leaf 0x401ce9f3a0cd37)) (.leaf 0x1aa559bd5d3)) (.fork
      (.fork (.leaf 0x16633d74eab) (.leaf 0x18b2)) (.leaf 0x1c046fe9bf04684a98))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3aacea9) (.leaf 0x313359b8f662cbca7229a08b9))
      (.leaf 0x12ff465d165)) (.fork (.fork (.leaf 0x62dcaa9) (.leaf 0x75f9c1a2a540c1))
      (.leaf 0x1c0d6a95a13))) (.fork (.fork (.fork (.leaf 0x629c0c1)
      (.leaf 0x1664518d39a4e2d17f3a54e832fb89c0)) (.leaf 0x2e5954354f1)) (.fork (.fork
      (.leaf 0x1d7737fcd73) (.leaf 0x1174)) (.leaf 0x9c925bc9150f43)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58e5635) (.leaf
      (words [0x12299ca4828d49b4, 0x8d4c3460ba62c70b, 0xa78e9537b8dec355, 0xd42d10093d60f523,
      0x3904e2d38245b90b, 0x4965453b14eb5171, 0xb3b2cdd64f993a5f, 0x2cf0]))) (.leaf 0x1bcb4d6d30b))
      (.fork (.fork (.leaf 0x289131c4c5d)
      (.leaf 0x1c0f650593464b167157455cb51b545f48f519745f501f3258b2e)) (.leaf 0x15e051e093f)))
      (.fork (.fork (.fork (.leaf 0x59dc9d1) (.leaf 0x35a4a9e2a70a3524d893423348bb))
      (.leaf 0x19495f8572d)) (.fork (.leaf 0x2cdb3d4cf49) (.leaf 0x2fccbf0939537e09c0))))))

/-- A part of `db8_80`. -/
def db8_80_33 : Bank ℕ :=
  .fork db8_80_31 db8_80_32

/-- A part of `db8_80`. -/
def db8_80_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464913) (.leaf 0x15ce4bf902e3b18927))
      (.leaf 0x13954314ffd)) (.fork (.fork (.leaf 0x1a4b25b4929) (.leaf
      (words [0x3e24c48cd22ec0c1, 0x8aa82a98a9a25009, 0xc292464910ed235a, 0xf75ddc1e7071ab14,
      0x1d7]))) (.leaf 0x1d635f0d74b))) (.fork (.fork (.fork (.leaf 0x6415903)
      (.leaf 0x59914e7517138b4e0d17f45b90b13a54bd829c0a67)) (.leaf 0xb955391)) (.fork (.fork
      (.leaf 0x10c737dcd1b) (.leaf 0x407ced42a7c0c1)) (.leaf 0xbec2f88bc42e98a2d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3db0f6a3da0f66) (.leaf 0x2f60bce2f10ba6)) (.leaf 0x598d17f)) (.fork
      (.fork (.leaf 0x27152bd4aeb) (.leaf 0x6aa5239465d0d1)) (.leaf 0x273b6a4da61))) (.fork (.fork
      (.fork (.leaf 0x1d57) (.leaf 0x16644e510c73d70a67292c9c3)) (.leaf 0x17d1598d5bb)) (.fork
      (.fork (.leaf 0x3133382ce01) (.leaf 0x941)) (.leaf 0x1a8069d9a6c40c4928))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3274c97) (.leaf 0x64b1922463cbee)) (.leaf 0x750d043)) (.fork
      (.fork (.leaf 0x4c5caa7) (.leaf 0x706d30d2a6c93623348bb)) (.leaf 0x1d5564558b7))) (.fork
      (.fork (.fork (.leaf 0xadb6b69) (.leaf 0x17d153fd2d7431501f3d74e973238bd9))
      (.leaf 0x1c0153c546f)) (.fork (.fork (.leaf 0x18f736f4d5b) (.leaf 0x35b4aa9))
      (.leaf 0x62d18aa628118e4098bf3)))) (.fork (.fork (.fork (.fork (.leaf 0x4da13664d91362)
      (.leaf 0x2fc2a8628b0978247886a20407b61c086a817d0)) (.leaf 0x14e74e1d2d9)) (.fork (.fork
      (.leaf 0x5d3cbe9) (.leaf 0x18a4627d5cb56ed3003b58ec83590bf02f7ca95)) (.leaf 0x2cdda82e9ff)))
      (.fork (.fork (.fork (.leaf 0x1197249c8eb) (.leaf 0x4c592424368d63329caa828d494023148bb))
      (.leaf 0x1d7759bd5e3)) (.fork (.leaf 0x1aa53db4ec9) (.leaf 0x10d84338fff3460a48)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca75) (.leaf 0x6fa1a804840c71))
      (.leaf 0x17d1432d01f)) (.fork (.fork (.leaf 0xc512ba4a2b) (.leaf
      (words [0x772cbca4b26f0941, 0x108e3b84e0137d0d, 0x961398437d0cf432, 0xa75b1d3762e57d25,
      0x75d9d4a7509d125d, 0x2fc9befa]))) (.leaf 0x2cf35f6d7bd))) (.fork (.fork (.fork
      (.leaf 0x1c0a7021c067011c02) (.leaf
      (words [0xf83544d472f40bce, 0x545d5165449401cd, 0xe8d7a05e795cb53d, 0x664699145ef97b65,
      0xa29a8a2a28289]))) (.leaf 0x18a551b5463)) (.fork (.fork (.leaf 0x14f137acd3d)
      (.leaf 0x4b5d03b407cffe)) (.leaf 0x19225ee93823d28b11)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45cd171) (.leaf 0x53914e253814de)) (.leaf 0x75ad1ad)) (.fork (.fork
      (.leaf 0x47d4c57) (.leaf 0x18a5573d5cb40c5029404cbda2f60926)) (.leaf 0x2e57703dbfb))) (.fork
      (.fork (.fork (.leaf 0xae125e48bb) (.leaf 0x59915ba4e2cebf3ac8923)) (.leaf 0x1a9359655d1))
      (.fork (.fork (.leaf 0x14ff3d7cea1) (.leaf 0xa72)) (.leaf 0x17d25f217be460cbe8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37c4deb) (.leaf 0x4918f76)) (.leaf 0x2cfb436d0b3))
      (.fork (.fork (.leaf 0x5d3caa9) (.leaf 0x13022a508cd22ec0c1)) (.leaf 0x3131652593f))) (.fork
      (.fork (.fork (.leaf 0x1737)
      (.leaf 0x596d5bc53c54eb51713984e5917342c0f603d78e9529a89c026f49ac)) (.leaf 0x2ce553fd4e7))
      (.fork (.fork (.leaf 0x1d2b36ccd77) (.leaf 0x1c1b51c9173)) (.leaf 0x6981a566930ec72a38926))))
      (.fork (.fork (.fork (.fork (.leaf 0x572d5c9) (.leaf 0x17ce3238bd82f10ba6))
      (.leaf 0x1a7f4ddd2ff)) (.fork (.fork (.leaf 0x75ecc9b) (.leaf 0x574502f2a48a7629d0a70))
      (.leaf 0x57414684c010303b20929))) (.fork (.fork (.fork (.leaf 0x575c937)
      (.leaf 0x135f4d19344)) (.leaf 0x313159e566f)) (.fork (.leaf 0x9d5cf73)
      (.leaf 0xb3eacf04e04de22c489aa))))))

/-- A part of `db8_80`. -/
def db8_80_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ad) (.leaf 0x62c0aa7))
      (.leaf 0x165142c5011)) (.fork (.fork (.leaf 0x1d2f260c93b)
      (.leaf 0x74ddbc969851f4468ca982a38927050c0c1)) (.leaf 0x29ff5eed7a3))) (.fork (.fork (.fork
      (.leaf 0x6a55a93) (.leaf 0x5944c7b2f64a71)) (.leaf 0x174351cd455)) (.fork (.fork
      (.leaf 0x4decddb) (.leaf 0x119740b901f3b50ecb3294a90)) (.leaf 0x62797364bf91963b18a91))))
      (.fork (.fork (.fork (.fork (.leaf 0x423d08b) (.leaf 0x59c15084340f68))
      (.leaf 0x1a1b46ad197)) (.fork (.fork (.leaf 0xea12f44ba9) (.leaf 0x1c0d54451732ce8145))
      (.leaf 0x1d797045b85))) (.fork (.fork (.fork (.leaf 0x28b7)
      (.leaf 0x166556e93964bd0ebf3ad49ad)) (.leaf 0x191d59355cb)) (.fork (.fork
      (.leaf 0x12d93a84e97) (.leaf 0xee0)) (.leaf 0xae1aa1ea2d90d532589c6))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3594d61) (.leaf 0x1d784c64d742a9093c)) (.leaf 0xa2ed0d5)) (.fork
      (.fork (.leaf 0x570ca77) (.leaf 0x648d8ae598d5df572cbec2a7c0c1)) (.leaf 0x2a1764e590b)))
      (.fork (.fork (.fork (.leaf 0x1467) (.leaf 0x5ee95c140a49c1)) (.leaf 0x1d6953c547d)) (.fork
      (.fork (.leaf 0x1a5536ccd65) (.leaf 0x51f54724c35173)) (.leaf 0x1d687001a984300c85)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1462518145e517145a)
      (.leaf 0xa2a28a664b591459855cb40a50112fb4bda)) (.leaf 0x17994d952eb)) (.fork (.fork
      (.leaf 0x6aacc9d) (.leaf 0x1c104c14937)) (.leaf 0xbde2f508c3))) (.fork (.fork (.fork
      (.leaf 0x515c919) (.leaf
      (words [0x542a40a4b23148bb, 0xecb36f8d603158c, 0xc0124649110de437, 0x46965a4b684d35e4,
      0xc196f31bca6ad9ab, 0x248e923243174d1]))) (.leaf 0x2b8759bd647)) (.fork (.leaf 0x1c173ddced5)
      (.leaf 0x7061c0e4c24d682a60930)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f18bc4) (.leaf 0x58f96344044bda)) (.leaf 0x194d4375029)) (.fork (.fork
      (.leaf 0x3cbcaf9) (.leaf 0x1d465f0965858f8ed52aa4a8f23340c1)) (.leaf 0x1aa564fd8a5))) (.fork
      (.fork (.fork (.leaf 0x90ea438) (.leaf 0xadd57c55ed17b23214be3)) (.leaf 0x194d545d461))
      (.fork (.fork (.leaf 0x166337e4d47) (.leaf 0x173f)) (.leaf 0x2aa0a9e2a50a2d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x49192444909240) (.leaf 0x6949a506939a4a)) (.leaf 0xb3b5237)) (.fork
      (.fork (.leaf 0x14ff323cbd1) (.leaf 0x6504a9529d80c1)) (.leaf 0x2e5975e5d65))) (.fork (.fork
      (.fork (.leaf 0xdd7267c8cd) (.leaf 0x64c192c407c9c0)) (.leaf 0x1c0559955d9)) (.fork
      (.leaf 0x17cf3d7ceb5) (.leaf 0xa2ba8a4a2692013170af4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b80ede3b70eda) (.leaf 0x64e99306498bf2)) (.leaf 0x53b5173)) (.fork (.fork
      (.leaf 0x1aa52cc4a8f) (.leaf 0x706cd6e35b0a9e2a70a3524d893423348bb)) (.leaf 0x1d316985a1b)))
      (.fork (.fork (.fork (.leaf 0x695c107) (.leaf 0x1011401cffd)) (.leaf 0x174b57855c1)) (.fork
      (.fork (.leaf 0x274b37e4dbd) (.leaf 0x15d051a130040c0ec8)) (.leaf 0x3758dcc3708d1b2e708cc))))
      (.fork (.fork (.fork (.fork (.leaf 0x173c5ce97385cd9734)
      (.leaf 0x2fccbf1acdd59d966b4e350c542f50b74044dec3294bdf2c709b4)) (.leaf 0x1d714e6d317))
      (.fork (.fork (.leaf 0xe813464d0f)
      (.leaf 0x6e0da1362a130a4c21242465d0da3fd4ed535a8d683584ca72a78a91292092a))
      (.leaf 0x59794f64e390be3d589b3))) (.fork (.fork (.fork (.leaf 0x17cf26fc915)
      (.leaf 0x6e15a1b684d03b)) (.leaf 0x1aa95f65739)) (.fork (.leaf 0x2e673ddcf59)
      (.leaf 0x45f8d462f78a76))))))

/-- A part of `db8_80`. -/
def db8_80_36 : Bank ℕ :=
  .fork db8_80_34 db8_80_35

/-- A part of `db8_80`. -/
def db8_80_37 : Bank ℕ :=
  .fork db8_80_33 db8_80_36

/-- A part of `db8_80`. -/
def db8_80_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23108c2)
      (.leaf 0xe0837d0dd636e0d723550d40051012604200c2)) (.leaf 0x130140c4fff)) (.fork (.fork
      (.leaf 0x19392704923) (.leaf 0x1b8362d98b062a494124c48ea)) (.leaf 0x1c175f8d747))) (.fork
      (.fork (.fork (.leaf 0x628589f) (.leaf 0x193e59c55133da0e9534e0d10)) (.leaf 0xb3b5383))
      (.fork (.fork (.leaf 0x102f357cd19) (.leaf
      (words [0x8f29dc93724a40c1, 0x501f3b18d0e2a7ca, 0x65d0de437104540c, 0x36ad9ab459b92fe4,
      0x1c197045b8]))) (.leaf 0x247091223a88b9)))) (.fork (.fork (.fork (.fork (.leaf 0x3d64f57)
      (.leaf 0x15c0516101f)) (.leaf 0x597d17d)) (.fork (.fork (.leaf 0x1d812ce4aa3)
      (.leaf 0x45f4a9422ec0c1)) (.leaf 0x24896acda4b))) (.fork (.fork (.fork (.leaf 0x705c0c1)
      (.leaf 0x15bc517117a45b90133a54e8329b0a6a)) (.leaf 0x17c759655bd)) (.fork (.fork
      (.leaf 0x2b7737c4ddb) (.leaf 0x93f)) (.leaf 0x5eb17a25e6101f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3198c64) (.leaf 0x2a2aa3090df32889d2)) (.leaf 0x1bfb42ed039)) (.fork (.fork
      (.leaf 0x45f4a77) (.leaf 0x2aa4a8f23348bb05140c1)) (.leaf 0x1c1965258a9))) (.fork (.fork
      (.fork (.leaf 0xa816a01) (.leaf 0x15c451712f44bb50243acc923)) (.leaf 0x1bf1539d473)) (.fork
      (.fork (.leaf 0x17e13824d4b) (.leaf 0x5f8d65854454544904ca22ce89b7))
      (.leaf 0x17505d1973c4080be3)))) (.fork (.fork (.fork (.fork (.leaf 0x4c65315)
      (.leaf 0xae0ab80adf2b7a)) (.leaf 0x147d4c552d9)) (.fork (.fork (.leaf 0x16633234bdf)
      (.leaf 0x4e649b7)) (.leaf 0x2cf3a2ee89f))) (.fork (.fork (.fork (.leaf 0x42d49ad)
      (.leaf 0x4c0cecb)) (.leaf 0x1d71598d5e3)) (.fork (.leaf 0x699cecb)
      (.leaf 0x3dc8f683a54d10)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a67)
      (.leaf 0x18aa628118e4098bf3)) (.leaf 0x17bd42dd01f)) (.fork (.fork (.leaf 0x3133274c9c9)
      (.leaf 0x1a1b684ca9a2a64a902924a2b250093e24c48bb)) (.leaf 0x2b7d5f357af))) (.fork (.fork
      (.fork (.leaf 0x1bf66fd1bf26fc1bee) (.leaf 0x594138445f50b442c90b03d30f4a3d20de231e8b12))
      (.leaf 0x17c753c5459)) (.fork (.fork (.leaf 0x14e7379cd39)
      (.leaf 0x147d4c31308410d01f3ff40c3)) (.leaf 0x18fa5e4935a47c8aeb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43790dc43690d8) (.leaf
      (words [0x8d2f7cbd828b4143, 0x4f493a54e833788c, 0x3190c142d90293d6, 0x553fd4f04e2d0ca4,
      0xb9659345f357c]))) (.leaf 0x1c1949051a1)) (.fork (.fork (.leaf 0x437cca5)
      (.leaf 0x189f4bfd197)) (.leaf 0x27597065bc9))) (.fork (.fork (.fork (.leaf 0xa3523348b9)
      (.leaf 0x56e8ebf3ac89ad)) (.leaf 0x1a4f585d5d1)) (.fork (.fork (.leaf 0x14e73d24ea1)
      (.leaf 0x10cf)) (.leaf 0x53e94f05399173))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3744dcd) (.leaf 0x64e97d24e68f62)) (.leaf 0xae3d0d9)) (.fork (.fork
      (.leaf 0x16792ce4a71) (.leaf
      (words [0x2c24a88cd22ec0c1, 0xca8f292c94024f89, 0x5d4d602aa0aa62a7, 0x23dc0edc3b20dab3,
      0x3144c39300465cf7, 0x65a4b4d713464d11, 0x248c75fdd7770]))) (.leaf 0x2e5564fd92d))) (.fork
      (.fork (.fork (.leaf 0x58fc127) (.leaf 0x19354bad1753afceb53aa4be32700913))
      (.leaf 0x2a1753fd4d7)) (.fork (.fork (.leaf 0x1bf7379cd6f)
      (.leaf 0x761dc196acdaa545cd02f3590b3a2a600c1)) (.leaf 0x162858796143aa4a70)))) (.fork (.fork
      (.fork (.fork (.leaf 0x150c54295085419504) (.leaf 0x4e5138a4e00bc4)) (.leaf 0x19354e552f5))
      (.fork (.fork (.leaf 0x74bcc51)
      (.leaf 0x7045a1b684d8a959e15d851ed47649091a14361038407cf66355ca6824f4937))
      (.leaf 0x572946240a891f))) (.fork (.fork (.fork (.leaf 0x570c91d)
      (.leaf 0x2756968648e65358f83dd0ca7315cc4a3120bf32ce4a2b248c8bb)) (.leaf 0x2fbf59bd665))
      (.fork (.leaf 0x975cf59) (.leaf 0x9d727524d6cdbc))))))

/-- A part of `db8_80`. -/
def db8_80_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x263098a) (.leaf 0x5708a75))
      (.leaf 0x1513436d009)) (.fork (.fork (.leaf 0x1c0f271c931)
      (.leaf 0x491ced423348bb050c125041c0c1)) (.leaf 0x28b15f3d799))) (.fork (.fork (.fork
      (.leaf 0x69eda77) (.leaf 0x53d50bd37b4d37)) (.leaf 0x165b53c544b)) (.fork (.fork
      (.leaf 0x4c64d77) (.leaf 0x7569bf26a290b2)) (.leaf 0x57115ba4b811783aa0a73)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40c502f) (.leaf
      (words [0xbc26d091e24708c2, 0xcbc42e98b242c709, 0x7e8df837b0c8d2f3, 0x54e350c542dcf4f3,
      0x935648d7c559d95c, 0x2e56b375]))) (.leaf 0x1915485518d)) (.fork (.fork (.leaf 0xde331ecb9f)
      (.leaf 0x7035a1d2a549ad050c0c1)) (.leaf 0x1d2f6f25b85))) (.fork (.fork (.fork (.leaf 0x2747)
      (.leaf 0x1934539d01f)) (.leaf 0x190958e55cb)) (.fork (.fork (.leaf 0x118d3af4e8b)
      (.leaf 0xeca)) (.leaf 0xadfaa16a2b90c532389be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3568d583558d54) (.leaf 0x65012f7355891e)) (.leaf 0xa2850c1)) (.fork (.fork
      (.leaf 0x14f52c74a69)
      (.leaf 0xb3e1d586ac5a8a686d7e15ee974b5ce5243465cca02f90be22ce0aa22a40a8e))
      (.leaf 0x28b96505905))) (.fork (.fork (.fork (.leaf 0xbf06fbf) (.leaf 0x91e24508ec))
      (.leaf 0x1d5f539d47d)) (.fork (.fork (.leaf 0x1a5136a4d63)
      (.leaf 0x75e5a995f25750578d5c053c531637c4d78)) (.leaf 0x1d586fc1a8842c0c7b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e65395) (.leaf 0x645572f4d892f74bad0293ffcbc4))
      (.leaf 0x16634e6d2e3)) (.fork (.fork (.leaf 0x692cc43) (.leaf 0x13184c39304))
      (.leaf 0x3131bf26fbf))) (.fork (.fork (.fork (.leaf 0x4e3c9b7)
      (.leaf 0x74d1bcc6f29a646988dbd3158c54)) (.leaf 0x2a09596d643)) (.fork (.leaf 0x1c0d3db4ed3)
      (.leaf 0x6ac9aa84bfcd602a40928)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c98b24) (.leaf 0x1d287478ee12a9093c)) (.leaf 0x193142fd029)) (.fork (.fork
      (.leaf 0xe0b2ceca37) (.leaf 0x3b508cd22ec143041c0c1)) (.leaf 0x1a7f64558a1))) (.fork (.fork
      (.fork (.leaf 0x75a5d65) (.leaf 0xa8129fe6469914572d4eb535d45d51253814b650073794dc6351cbce))
      (.leaf 0x192d53d545f)) (.fork (.fork (.leaf 0x165937c4d45) (.leaf 0x915))
      (.leaf 0x194a5f892423dc8b3b)))) (.fork (.fork (.fork (.fork (.leaf 0x47fd1fb)
      (.leaf 0x62918a2628189e)) (.leaf 0x28bd48f5201)) (.fork (.fork (.leaf 0x51bcbd5)
      (.leaf 0x17394c05199)) (.leaf 0x275f75fdd31))) (.fork (.fork (.fork (.leaf 0xca127448c3)
      (.leaf 0xb98ae60b97992c5f11391491124046150be42e8eb53a54df037a8914)) (.leaf 0x1bc958a55d9))
      (.fork (.leaf 0x17993cc4eb5) (.leaf 0x1d7275a1d5e46acaa8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3b34ec9) (.leaf 0xf703d98d0e)) (.leaf 0x14514615173)) (.fork (.fork
      (.leaf 0x1a132a6ca91) (.leaf 0x1d7e686d19745f48cd22ec0c1)) (.leaf 0x1c176ad5a11))) (.fork
      (.fork (.fork (.leaf 0x1919) (.leaf 0x2fc1b95ae4f5f717d45f3d7c7)) (.leaf 0x2fc154254ff))
      (.fork (.fork (.leaf 0x80b4de5) (.leaf 0x1459)) (.leaf 0x9d6a5f29228f772ce89d2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x597565b) (.leaf
      (words [0x1c299ca4b28a89c0, 0x4d3d31e0bdf2e98b, 0xe0901f3aace9e3a5, 0x5648d7d25efd66b4,
      0xb93d93]))) (.leaf 0x705d309)) (.fork (.fork (.leaf 0x2ced326cc7b)
      (.leaf 0x1d81703dab462cd2fe465902f3b18ca52a78a9c2a44a4b24a891c))
      (.leaf 0x59414e84e010b03d209a9))) (.fork (.fork (.fork (.leaf 0x174d24f4915)
      (.leaf 0x684d5e657812fe40c4ec62aa4a8f2920929)) (.leaf 0x1a8f5efd73d)) (.fork
      (.leaf 0x2e4d3d74f53) (.leaf 0x2e5aa83a8a6975a46e867a0367b39bfe6a597c653d8143))))))

/-- A part of `db8_80`. -/
def db8_80_40 : Bank ℕ :=
  .fork db8_80_38 db8_80_39

/-- A part of `db8_80`. -/
def db8_80_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4927) (.leaf 0x58c93623ca898d))
      (.leaf 0x147d4115009)) (.fork (.fork (.leaf 0x1aa5271c929)
      (.leaf 0x1d7762d98b057812364338f662cbca48)) (.leaf 0x28875e8d799))) (.fork (.fork (.fork
      (.leaf 0x64b592b) (.leaf 0x2e5ba8728b4a2897c95e8d67259b95c142ed0113208bda26d89b2))
      (.leaf 0xbf1d397)) (.fork (.fork (.leaf 0x118f355cd25) (.leaf 0x12fe465d02e407cede3b50a91))
      (.leaf 0x102a4080a49)))) (.fork (.fork (.fork (.fork (.leaf 0x3fd0ff2)
      (.leaf 0x53fcc8d2f3ca6c29a8a2b)) (.leaf 0x174d46b5185)) (.fork (.fork (.leaf 0x2cdb2c6cb11)
      (.leaf
      (words [0x313fd4de4358caa8, 0x91ad465d17342c50, 0xe393864e113194c0, 0x159715e9573d4e74,
      0xfccbf19d877579ab, 0x2]))) (.leaf 0x2b7b6a7da85))) (.fork (.fork (.fork (.leaf 0x2473)
      (.leaf
      (words [0x4c3a0cdef376c9aa, 0xd17f42d90b43d38f, 0x3d54e751614504e2, 0xf599164758fd4ff5,
      0xb6ca2bd92264817c, 0xb376b70adba]))) (.leaf 0x17cd598d5c1)) (.fork (.fork
      (.leaf 0x10133aace83) (.leaf 0x15df)) (.leaf 0xadaaa02a2690b131e89aa))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3440d0e) (.leaf 0x28aca2892013168af2)) (.leaf 0x1d7f437d045))
      (.fork (.fork (.leaf 0x14692a44a69) (.leaf 0x17905e18912)) (.leaf 0x1d7164ed8b7))) (.fork
      (.fork (.fork (.leaf 0xb39ace4) (.leaf 0x56e945f407cf543238bd92f14ba9))
      (.leaf 0x1c0d5415477)) (.fork (.fork (.leaf 0x1915375cd5b)
      (.leaf 0x75e567851e90d03da0aa929d8a70)) (.leaf 0x74b9bc66978c55)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4df5379) (.leaf 0x5f617ce5f357c551594504e41173432ceb53a54dfa326cc8d2450912))
      (.leaf 0x14ff4e5d2d9)) (.fork (.fork (.leaf 0x17db326cbe9) (.leaf 0x4664a95))
      (.leaf 0x2fcfa8bea1b))) (.fork (.fork (.fork (.leaf 0x11fb262c8eb)
      (.leaf 0x3b7cd6d28d48c522ec0c1)) (.leaf 0x274959ad62d)) (.fork (.leaf 0x6ee4ed5)
      (.leaf 0x151254212d734e0a68)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca99)
      (.leaf 0x1c1a6ac92424368ca7)) (.leaf 0x18fd423d029)) (.fork (.fork (.leaf 0xd192924a35)
      (.leaf
      (words [0xcd22ec127041c0c1, 0xa8f250093e24c08, 0x5b4d652aa0aa62a7, 0x23dc8eda3b50ecb3,
      0xbcc62b17445cf931, 0x75fdd777065]))) (.leaf 0x2e5b5f6d7c9))) (.fork (.fork (.fork
      (.leaf 0x706dc19) (.leaf 0x123c48e1236)) (.leaf 0x190b5355463)) (.fork (.fork
      (.leaf 0x15cb356cd47) (.leaf 0x40c501f)) (.leaf 0x192a5f0938a3d48b1d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45fd17d) (.leaf 0x57a15e657895e0)) (.leaf 0x917d1dd)) (.fork (.fork
      (.leaf 0x12e32f6cbc7) (.leaf 0x117345910263fc8ebe3544a6a248c8ed)) (.leaf 0x2fbf7035c0b)))
      (.fork (.fork (.fork (.leaf 0xb3b274c8bb) (.leaf 0x17e248d91853ad4e95343c914))
      (.leaf 0x1a9d598d5d1)) (.fork (.fork (.leaf 0x16513d24ea9) (.leaf 0x1a1d))
      (.leaf 0x193664b1922463cbee))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800dfe)
      (.leaf 0x59e15104360f70)) (.leaf 0x2fbf433d0c5)) (.fork (.fork (.leaf 0x628ca95)
      (.leaf 0x2fccbf19d87706547b46b5173437caa82a60a49050c0c1)) (.leaf 0x1bcb698da13))) (.fork
      (.fork (.fork (.leaf 0x5e94125) (.leaf 0x1920599165645fd0b642d0f533d38f4c3d20e83))
      (.leaf 0x2cfb54454e7)) (.fork (.fork (.leaf 0x1d6737bcd77) (.leaf 0x757d173))
      (.leaf 0x6f19bbc6ec8ed5)))) (.fork (.fork (.fork (.fork (.leaf 0x576d5d9) (.leaf
      (words [0x1b2c6ca672920a35, 0xe9f3a54d563530d, 0x5c10c042f50ba3da, 0x151794544e693984,
      0xfc864b17c453fd4f, 0x2]))) (.leaf 0x6a952ff)) (.fork (.fork (.leaf 0x761cca5)
      (.leaf 0x15d14c09197407cec635dca8e29c8927)) (.leaf 0x57694724c2903a3b48933))) (.fork (.fork
      (.fork (.leaf 0x595c9ad) (.leaf 0x4c58edf28d48c522ec0c1)) (.leaf 0x190b5e9572f)) (.fork
      (.leaf 0x28af3d7cf2d) (.leaf 0xb98ae584e2cdec2c709b4))))))

/-- A part of `db8_80`. -/
def db8_80_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0x5f393963d78b25))
      (.leaf 0x166f433d011)) (.fork (.fork (.leaf 0x1d81274493b)
      (.leaf 0x130224d893024b08cf230c8bb)) (.leaf 0x2a0d5f1d7a3))) (.fork (.fork (.fork
      (.leaf 0x6a8da9f) (.leaf 0x5f117ba53f54554e693984bb4bc7)) (.leaf 0x17a15345459)) (.fork
      (.fork (.leaf 0x14593544d3d) (.leaf
      (words [0xa924d893424a80c3, 0xd01f3dc8ed03b20a, 0xc2130046b10ce40b, 0xd68459485d313184,
      0x75e5c17703da1]))) (.leaf 0x62a17404c211a03b40a9b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43010be42f10ba) (.leaf 0x17ce539901f3234bd82f10ba6)) (.leaf 0x6a45197)) (.fork
      (.fork (.leaf 0xf4b31ecba9) (.leaf 0x7035a1b4664a992a540c1)) (.leaf 0x1d7f7065b85))) (.fork
      (.fork (.fork (.leaf 0x2b67) (.leaf 0x19054804f6c3da0ebf3a5491e)) (.leaf 0x193159855cb))
      (.fork (.fork (.leaf 0x13633cace95) (.leaf 0x17e1)) (.leaf 0x37e0dee3790d23))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35e0d7635d0d72) (.leaf 0xbf19399)) (.leaf 0xa8250c1))
      (.fork (.fork (.leaf 0x15df2a7ca77) (.leaf
      (words [0x9f2920a3422e00c1, 0x146e48dd17d35e4a, 0x65aa5597150451d, 0xcbf1ae4d761dd647,
      0x2fc]))) (.leaf 0x2b6d648d915))) (.fork (.fork (.fork (.leaf 0x14dd)
      (.leaf 0x5f3572d56e8913)) (.leaf 0x1d7f544547f)) (.fork (.fork (.leaf 0x1a9737bcd65)
      (.leaf 0x1d7f7065ab43b2cd752a94a49)) (.leaf 0x75d9c0e6a992364338c9d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x51cd471) (.leaf 0x19153718dc2356cd1b2e708cc)) (.leaf 0x17c54e352ed)) (.fork
      (.fork (.leaf 0x6f34c55) (.leaf 0xb3caa04a271a976a317bc53b0f623b2cdf835b4d65))
      (.leaf 0x117e45d08eb))) (.fork (.fork (.fork (.leaf 0x51bc937)
      (.leaf 0x7065ab66ad1a134c0124143790dc3b20d602a40928)) (.leaf 0x2e4f598d659)) (.fork
      (.leaf 0x1d713d8cedf) (.leaf 0x7069c104c3cd6a2a68932)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f7cbd9) (.leaf 0x7519d3c410c93c)) (.leaf 0x69a502f)) (.fork (.fork
      (.leaf 0x10452a94a4b) (.leaf 0x1d726a898ab4e60f60292c9bd24748bb)) (.leaf 0x1be7645d8a9)))
      (.fork (.fork (.fork (.leaf 0x272c9caa7289c9a724) (.leaf 0x53f53974b5d0ca4321007))
      (.leaf 0x1a8f53bd46d)) (.fork (.fork (.leaf 0x179136e4d4b) (.leaf 0x703189e4658ecb))
      (.leaf 0x4c6130e4c10bc5)))) (.fork (.fork (.fork (.fork (.leaf 0x4c113024c012fe)
      (.leaf 0x7551d527539d4c)) (.leaf 0xb96d23d)) (.fork (.fork (.leaf 0x574cbdf)
      (.leaf 0xa9529c80c1)) (.leaf 0x2fcd75fdd73))) (.fork (.fork (.fork (.leaf 0x3b54935)
      (.leaf 0xdbc36c8da8)) (.leaf 0x1c0d59c55d9)) (.fork (.leaf 0x192d3d54ebf)
      (.leaf 0xbf02e58b3c12393260b30))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cc4f2b)
      (.leaf 0x17ce4e58f5e)) (.leaf 0x5405173)) (.fork (.fork (.leaf 0x1bbf2b7ca99)
      (.leaf 0x465c8cd22ec0c1)) (.leaf 0x1d776a95a1d))) (.fork (.fork (.fork (.leaf 0x1aaf)
      (.leaf 0x4e390bd3ffce953a0c9b7)) (.leaf 0x179958d55c1)) (.fork (.fork (.leaf 0x28a737c4dc7)
      (.leaf 0x5d2d4734c34936)) (.leaf 0x13764db13623ff4bc4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x193e48d8f66)) (.leaf 0x7615319)) (.fork (.fork
      (.leaf 0xeb53534d11) (.leaf 0x574501f)) (.leaf 0x59994fe4e590c63d789bd))) (.fork (.fork
      (.fork (.leaf 0x18ab24cc91f)
      (.leaf 0x2b94ae39d876ac5a1b491ca9a2a64a902924a2b250093e24988bb04940c1))
      (.leaf 0x1bf35eed743)) (.fork (.leaf 0x119740bcff3) (.leaf 0x4c38ed635b8a9e24d80c3))))))

/-- A part of `db8_80`. -/
def db8_80_43 : Bank ℕ :=
  .fork db8_80_41 db8_80_42

/-- A part of `db8_80`. -/
def db8_80_44 : Bank ℕ :=
  .fork db8_80_40 db8_80_43

/-- A part of `db8_80`. -/
def db8_80_45 : Bank ℕ :=
  .fork db8_80_37 db8_80_44

/-- A part of `db8_80`. -/
def db8_80_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x139a4328f6237e89c2))
      (.leaf 0x12d94024fff)) (.fork (.fork (.leaf 0x192926dc91f) (.leaf
      (words [0xc5050c125041c0c1, 0xc94124c893123348, 0x5a8b9f2ceca992a3, 0x23b40ec83820d723,
      0x240436903a3da0ed, 0x3930a4c213004909, 0x69fda1d62d98b05d, 0x977605c1b7045b83, 0x2b])))
      (.leaf 0x1c175f95743))) (.fork (.fork (.fork (.leaf 0x17dc5f697d85f597d4)
      (.leaf 0xb3c2cec5f6d7bd)) (.leaf 0x2b734e2d377)) (.fork (.fork (.leaf 0x100734dcd19)
      (.leaf 0x7065ab44c012fe465901f3b2ca9f24dc0c1)) (.leaf 0x167854410d83dc09d1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d54f53) (.leaf 0xa702998a48)) (.leaf 0x595517d)) (.fork (.fork
      (.leaf 0x1d3d2bd4aa5)
      (.leaf 0xb98ae4d761dd737065aa55ee97434c64ecd35b4d3d326cbe42f88a9826b40c1))
      (.leaf 0x243b698da4f))) (.fork (.fork (.fork (.leaf 0x700c0c1) (.leaf
      (words [0xe32f1cb0a23a88c5, 0x8de5376cdd23568b, 0xffcff33a2cdf837d, 0x64da120848191fa3,
      0x7a85e9d63c535137, 0x75910643d7b45ec9, 0xaddaa0aa80193564]))) (.leaf 0x17c3596d5bb)) (.fork
      (.fork (.leaf 0x2b6d3794ddb) (.leaf 0x147d)) (.leaf 0x164c59096384044bde))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3134c49) (.leaf 0x2b86a8790cf32589c6)) (.leaf 0x1bcb422d03b))
      (.fork (.fork (.leaf 0x10db2ceca4b) (.leaf 0x3b2caa923348bb05140c1)) (.leaf 0x1c0b64ed8af)))
      (.fork (.fork (.fork (.leaf 0x28bca2ea8b8a2da8b4)
      (.leaf 0x64d17c45f094f653c14eb517d4594bd52d937e0d512fb8bec)) (.leaf 0x1b8551f5473)) (.fork
      (.fork (.leaf 0x17c937c4d51) (.leaf 0x62bd5dc57593124108eda2f50aa3292093d23340c3))
      (.leaf 0x15e857795d445f8bdb)))) (.fork (.fork (.fork (.fork (.leaf 0x4c613164c51312)
      (.leaf 0xa2ca8b0a2ba8ac)) (.leaf 0x145d4bd52d7)) (.fork (.fork (.leaf 0x165b320cbd9)
      (.leaf 0x6a75a8a627946c4e6119937b8a9524b492a)) (.leaf 0x2a17a2be887))) (.fork (.fork (.fork
      (.leaf 0x407c917) (.leaf 0x4c08d6d3590b9f)) (.leaf 0x1d5f595d5e9)) (.fork (.leaf 0x696cecb)
      (.leaf 0xca63270bc5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x292ca49)
      (.leaf 0x15da574117a4048bdf)) (.leaf 0x5ea5021)) (.fork (.fork (.leaf 0x2e4d26f49b3) (.leaf
      (words [0x32249c8cd230c8bb, 0x8a9c2a3c9c725049, 0x804d6b329cc962a7, 0x433cf683b48ecb3,
      0x2fe48f10da43610d, 0x97a2596130a4c01, 0x7519b85686da135f, 0x2e567605d79])))
      (.leaf 0x2a1b5f3d7a3))) (.fork (.fork (.fork (.leaf 0x1bec6fa9be86f99be4)
      (.leaf 0x5f10c8d2f64bc72ea4a2b)) (.leaf 0x17c553c5457)) (.fork (.fork (.leaf 0x14df375cd37)
      (.leaf 0x407ced4)) (.leaf 0x18f85e4135847c0ae9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43510d243410ce) (.leaf 0x17cd5f1566557013834314e953a0cbdf)) (.leaf 0x6fbd1a1))
      (.fork (.fork (.leaf 0x423cc55) (.leaf 0x1469465d0452a549d324700c1)) (.leaf 0x273b6fedbc9)))
      (.fork (.fork (.fork (.leaf 0xb98c145) (.leaf 0x56e93964bacebf3ac89ad))
      (.leaf 0x1a13576d5d1)) (.fork (.fork (.leaf 0x14d73cdcea1) (.leaf 0x10d4))
      (.leaf 0x13944e293804594bc4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36fcdbb)
      (.leaf 0x5f497c85ef8be8)) (.leaf 0xadb50b7)) (.fork (.fork (.leaf 0x16652c94a71)
      (.leaf 0x174351d147051b917d2fa4a9f)) (.leaf 0x2ced64fd923))) (.fork (.fork (.fork
      (.leaf 0x15e5) (.leaf 0xb3cacec650592342dcf723afcea13a54e8334f0a66)) (.leaf 0x28c3544d4cd))
      (.fork (.fork (.leaf 0x1bc536ccd6d)
      (.leaf 0xc4c5c196ad9ab451a53004919244490d0de43710303b20d602aa0aa629c89d3))
      (.leaf 0x4d6134e4d10e97)))) (.fork (.fork (.fork (.fork (.leaf 0x14f853d94f453c94f0)
      (.leaf 0x5f393974e290293238bcf2f10ba6)) (.leaf 0x19234e0d2f7)) (.fork (.fork
      (.leaf 0x7074ca7) (.leaf 0x1a11465d02f)) (.leaf 0x571145c4bd10243af091d))) (.fork (.fork
      (.fork (.leaf 0x540c9c1) (.leaf 0x684d8b662c12fe4664ec62a3c941249c8ea))
      (.leaf 0x2fbf59d5663)) (.fork (.leaf 0x91f4f6d) (.leaf 0x97d25ea4d3cdb2))))))

/-- A part of `db8_80`. -/
def db8_80_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493f) (.leaf 0x145c4b5916e3a78a67))
      (.leaf 0x14f542f5009)) (.fork (.fork (.leaf 0x1bf726bc937) (.leaf 0x4c58ecb25008c3))
      (.leaf 0x28a95f257a1))) (.fork (.fork (.fork (.leaf 0x698da61)
      (.leaf 0xc4cecf15eed01f3824d563440be326f09b226ac916)) (.leaf 0x1657539d44b)) (.fork (.fork
      (.leaf 0x4c34d6f) (.leaf 0x1a9c598d5cf)) (.leaf 0x51794544b611703a80a6d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40ad025) (.leaf 0x139a45ccdf834f49c0)) (.leaf 0x18a1466518f)) (.fork
      (.fork (.leaf 0xd112ea4b9f) (.leaf 0x6e1504540e4aa52a78a9c)) (.leaf 0x2fc96ac5a9d))) (.fork
      (.fork (.fork (.leaf 0x2729) (.leaf 0x3d7cdfa37e0c8d320cba723148b9)) (.leaf 0x18af577d5cb))
      (.fork (.fork (.leaf 0x11653a54e8b) (.leaf 0x15e8)) (.leaf 0x2b76a83a8a642f49b6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x351cd43) (.leaf 0x59c12e33508a72)) (.leaf 0xa25d0b7))
      (.fork (.fork (.leaf 0x14e72c44a69)
      (.leaf 0x6ac5aa969854b64c1124047c117d4338f723dc0b2f2a54a48274498124b48ea))
      (.leaf 0x289b648d905))) (.fork (.fork (.fork (.leaf 0x2e66b992e62b982e5e)
      (.leaf 0x2b74adcab7037bcddb)) (.leaf 0x1d5f539d47b)) (.fork (.fork (.leaf 0x193937e4d5b)
      (.leaf 0x5f257bb53c50c037c4d3d24dc0c1)) (.leaf 0x1d546fb1a844850c71)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e4538d) (.leaf 0x15c451712f44090ebc2488920)) (.leaf 0x16634e5d2e1)) (.fork
      (.fork (.leaf 0x19473294bf3) (.leaf 0xa95)) (.leaf 0x3133b3eecf1))) (.fork (.fork (.fork
      (.leaf 0x4c5c941) (.leaf 0x4c30d6c3594b9f)) (.leaf 0x2a01594563d)) (.fork
      (.leaf 0x1bf73d3ced7) (.leaf 0x194a65012f5355891e)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2be0af62bd0af2) (.leaf 0x1a606958ecd2a38926)) (.leaf 0x192542dd029)) (.fork
      (.fork (.leaf 0xdf72c9ca37) (.leaf 0x1b83686da132aa0aa62a3ca4b)) (.leaf 0x1a1b62c58a1)))
      (.fork (.fork (.fork (.leaf 0x757dd5b) (.leaf 0x19345ee95cb4e08f4a3234bec2f64b13))
      (.leaf 0x192753bd463)) (.fork (.fork (.leaf 0x165937c4d41) (.leaf 0x101b))
      (.leaf 0x19405f612383da0b31)))) (.fork (.fork (.fork (.fork (.leaf 0x47d51f3)
      (.leaf 0x5ef97bc5ee97b6)) (.leaf 0x2887481d1fd)) (.fork (.fork (.leaf 0x145d2fb4bcf)
      (.leaf 0x6504ff52a6ca9529b00c1)) (.leaf 0x274375c5d37))) (.fork (.fork (.fork
      (.leaf 0xc8526d48c5) (.leaf
      (words [0xaa26a091c2450912, 0xbce29a0a6626b09, 0x7e0d5b323cbdb2f4, 0x340a4f623ad4e953,
      0x38a4e1d18d43050b, 0x515c553d94635155, 0x5eed72d597965659, 0x4dadd194864c5923,
      0x2fc6b98ae]))) (.leaf 0x1b83578d5d9)) (.fork (.leaf 0x172f3afceb5)
      (.leaf 0x1c066ff1bf2468ca9a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b30eca3b20ec6)
      (.leaf 0xbf0139b2e7cb2628ac9be)) (.leaf 0x131346ad165)) (.fork (.fork (.leaf 0x6454b0d)
      (.leaf
      (words [0xa82a38a71292c92d, 0x50df433cd192f6ca, 0x75546948f119745f, 0x96fc1ab1686d5d85,
      0x761dd7]))) (.leaf 0x1c116aa5a13))) (.fork (.fork (.fork (.leaf 0x18fb)
      (.leaf 0x5f3d664596939a4e4138a4bdd17f3d4cebf3ad4be32f109c026f89bc244c143))
      (.leaf 0x2e6354454f1)) (.fork (.fork (.leaf 0x1d7f382cd79) (.leaf 0x14e7))
      (.leaf 0x9d0a5da91c8f61)))) (.fork (.fork (.fork (.fork (.leaf 0x164c59296485919644)
      (.leaf 0x64197bf5e8d79e4d991fe42c4f4f31e0a4b28a89ac26a08b8)) (.leaf 0x704d30d)) (.fork (.fork
      (.leaf 0x2cdd3214c7b) (.leaf 0x62ad47451b930e4c311a145f501f3fc8ebe2a7c8ed))
      (.leaf 0x163453313643cb098b))) (.fork (.fork (.fork (.leaf 0x174124c4913)
      (.leaf 0x97d935e491d0df3da0f6636f8ca73158c4c)) (.leaf 0x1a555e2573d)) (.fork
      (.leaf 0x2cf53db4f4f) (.leaf 0x2fc6bef1399))))))

/-- A part of `db8_80`. -/
def db8_80_48 : Bank ℕ :=
  .fork db8_80_46 db8_80_47

/-- A part of `db8_80`. -/
def db8_80_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c91d) (.leaf 0x147c4c510443b7093b))
      (.leaf 0x146940c5009)) (.fork (.fork (.leaf 0x1a63260c929)
      (.leaf 0xae1cf723db0f6a3da0f443d08dd9)) (.leaf 0x1d7f5f8d74b))) (.fork (.fork (.fork
      (.leaf 0x648d921) (.leaf 0x5e6565b57050bd4044c822f68bd826c8143)) (.leaf 0xb97d391)) (.fork
      (.fork (.leaf 0x117b350cd25)
      (.leaf 0x1d7f7065c117019bf059f5663577d4ec539947351b524348f4b382a68a98))
      (.leaf 0xd543528d223438a37)))) (.fork (.fork (.fork (.fork (.leaf 0x3dd8f743dc8f70)
      (.leaf 0x64997be4e18f4e)) (.leaf 0x172d4635183)) (.fork (.fork (.leaf 0x28a52c74af5)
      (.leaf 0xb3eecf0b3b1d5b6aa5a1b574931243410b64108f683b68a9526b493d)) (.leaf 0x28c36acda6d)))
      (.fork (.fork (.fork (.leaf 0x1d75) (.leaf
      (words [0x6a27009be2314143, 0x8d3d2f8cbc729b0a, 0x1cf543a2cdef371, 0x74821206431d0b64,
      0x4cc4e5138c4da12d, 0xf14f553914d65351, 0x5ec97a85e9d66458, 0xaa822a0064417b4,
      0x2b72a832a]))) (.leaf 0x17d3598d5bd)) (.fork (.fork (.leaf 0xfff3a5ce83) (.leaf 0x931))
      (.leaf 0x1d507519d3c411493c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3294ca1)
      (.leaf 0x7591d5a46b4aa4)) (.leaf 0x1d7f436d043)) (.fork (.fork (.leaf 0x4df4b0b)
      (.leaf 0x64b14e7407cd3d)) (.leaf 0x1d6364ad8b3))) (.fork (.fork (.fork
      (.leaf 0x2b82ae02b7eadf2b7a) (.leaf 0x5f3566357015ba)) (.leaf 0x1c0153c5473)) (.fork (.fork
      (.leaf 0x190b3734d5b) (.leaf 0x705974d4c012fe46b4c9d2a8ca9f))
      (.leaf 0x74c9bca69891f24228c51)))) (.fork (.fork (.fork (.fork (.leaf 0x4dcd36d)
      (.leaf 0x65017d848e0f68)) (.leaf 0x14f14e3d2d9)) (.fork (.fork (.leaf 0x17c53214be5)
      (.leaf 0x627d1993b54a95)) (.leaf 0x2e5ba896a0f))) (.fork (.fork (.fork (.leaf 0x11ab24ec8eb)
      (.leaf 0x1bca69851f23158c54292ca2b249c8c5)) (.leaf 0x1d7f59dd5e9)) (.fork
      (.leaf 0x1aa53da4ecd) (.leaf 0x124648f1165)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a54a91) (.leaf 0x7019a9e4318c8f)) (.leaf 0x18b1410d029)) (.fork (.fork
      (.leaf 0xc852c74a2d) (.leaf 0x27526f30ed23b2caa92a6494124cc8cd22ec143041c0c1))
      (.leaf 0x2e4f5f3d7c5))) (.fork (.fork (.fork (.leaf 0x1c147049c107039c0c)
      (.leaf 0x64857bb5e89651591163a572d17d42cd01f31e09a8)) (.leaf 0x18f9530545d)) (.fork (.fork
      (.leaf 0x15bb352cd41) (.leaf 0x407cffe)) (.leaf 0x19265ef93863d38b13)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45f5179) (.leaf 0x54595145449510)) (.leaf 0x1d8149051ab)) (.fork (.fork
      (.leaf 0x4914ca5) (.leaf 0x62915e9572cd6f2fc0bdf)) (.leaf 0x2e5b7035c01))) (.fork (.fork
      (.fork (.leaf 0xb2726fc8bb) (.leaf
      (words [0x422f109b2248c8eb, 0x4e953a0cdee37a8d, 0x3010bd3d4cebf3a8, 0xd4e092e3463517d4,
      0x4e651754594e4138, 0xb566559655cb53f1, 0x1948648d7c85c]))) (.leaf 0x1a9d59955cf)) (.fork
      (.fork (.leaf 0x15bd3ad4eab) (.leaf 0x1472)) (.leaf 0x193464a99204634bec))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37e4df5) (.leaf 0x5964d41)) (.leaf 0x2e5d43550c1)) (.fork
      (.fork (.leaf 0x5edcb13) (.leaf
      (words [0x3e24b092a22ec0c1, 0x8a942a3ca3425009, 0x5e4b3a2cc0aa82a9, 0xd3d98edc3b68ec63,
      0x3144c492fe465d17, 0x1c196a95]))) (.leaf 0x1bb3694da13))) (.fork (.fork (.fork
      (.leaf 0x177d) (.leaf 0x64814f5539d3984e293803d80f5e2f50bd22f10a6c29a89c227008c5))
      (.leaf 0x2cf554254e7)) (.fork (.fork (.leaf 0x1d5b378cd75) (.leaf 0x1b8545cc941))
      (.leaf 0x6f21bbe6ed0ed12a60930)))) (.fork (.fork (.fork (.fork (.leaf 0x574d5d1)
      (.leaf 0x59915bc53c545c45fd16e43010be3d54f493a54d463510d193444bd829dca67))
      (.leaf 0x1a994e45305)) (.fork (.fork (.leaf 0x75fcca3)
      (.leaf 0x518d2fe4659173407cec62a44a8e)) (.leaf 0x15d451b13043b3092d))) (.fork (.fork (.fork
      (.leaf 0x578493d) (.leaf
      (words [0xc522ec143041c0c1, 0x8be62ce4a90249c8, 0xc4ecb382cd60314, 0xb653573c4c613164,
      0xd2e74a9bcf6f21a4, 0x27569239d7e74d1]))) (.leaf 0x19055e6572d)) (.fork (.leaf 0x289f3d3cf31)
      (.leaf 0xb3eacf04e0cde22c489aa))))))

/-- A part of `db8_80`. -/
def db8_80_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b3) (.leaf 0x5e60af7))
      (.leaf 0x1663431d011)) (.fork (.fork (.leaf 0x1d712704941)
      (.leaf 0x3133706db856aa5a134bf923c3b2ce0b2a3c9c72504932233c8c3)) (.leaf 0x2a095f157a3)))
      (.fork (.fork (.fork (.leaf 0x1aa26a81a9e6a71a9a) (.leaf 0x64b17c44e30f54))
      (.leaf 0x179d5335455)) (.fork (.fork (.leaf 0x4e3cdef)
      (.leaf 0xc4c5c1962a5471518930e4c310d840ecca529b4923)) (.leaf 0x18a45cf13043b30a95)))) (.fork
      (.fork (.fork (.fork (.leaf 0x42dd0b1) (.leaf 0x1656594938d4e04bdf)) (.leaf 0x1a6147c5197))
      (.fork (.fork (.leaf 0xebd2fb4ba7) (.leaf 0x1c0d46ad1732a540c1)) (.leaf 0x1d7f707db83)))
      (.fork (.fork (.fork (.leaf 0xa84c125) (.leaf 0x163d570501f4044bda)) (.leaf 0x192f59655c5))
      (.fork (.fork (.leaf 0x12ed3ad4e97) (.leaf 0x1c1f)) (.leaf 0x27009b626b08eb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35bcd69) (.leaf 0x2cf84e0cde02c409a8))
      (.leaf 0xa7fd0b7)) (.fork (.fork (.leaf 0x15d52a54a77) (.leaf 0x6a75a8e6a291972a50a90))
      (.leaf 0x2a2b652590b))) (.fork (.fork (.fork (.leaf 0x14ad) (.leaf 0x12f7463cebf))
      (.leaf 0x1d79542547d)) (.fork (.fork (.leaf 0x1a8d3794d65) (.leaf 0x130c35b8936))
      (.leaf 0x1d6c7011a9c4310c8f)))) (.fork (.fork (.fork (.fork (.leaf 0x146c51a94685199464)
      (.leaf 0x64b4c852fb49b52488920)) (.leaf 0x17a34db52ed)) (.fork (.fork (.leaf 0x6adcca5)
      (.leaf 0x62a55da407ca9f29dc937)) (.leaf 0xd4634f08cd))) (.fork (.fork (.fork
      (.leaf 0x519492d) (.leaf 0x1d714c5d04237e0aa3299c93d)) (.leaf 0x2ce55995651)) (.fork
      (.leaf 0x74bcee1) (.leaf 0x7069c104c2cd6a2a68932)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f54bcf) (.leaf 0x19146429029)) (.leaf 0x1a1340ed031)) (.fork (.fork
      (.leaf 0x10312a44a4b) (.leaf 0x5f090293d889c1)) (.leaf 0x1bdf642d8a9))) (.fork (.fork (.fork
      (.leaf 0x968a5a0) (.leaf 0x54094eb4e693833234bc4)) (.leaf 0x1a8b53ad469)) (.fork (.fork
      (.leaf 0x174735bcd51) (.leaf 0xa93)) (.leaf 0x35e0d6e3590b9f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4b612d6) (.leaf 0x6a89aa06a79a9c)) (.leaf 0xb3f5247)) (.fork (.fork
      (.leaf 0x15c12fa4bdf) (.leaf 0x3fccaa52a54a7729c80c1)) (.leaf 0x2fc575e5d6b))) (.fork (.fork
      (.fork (.leaf 0xe0927448cd) (.leaf 0x192d53e14f653c145f)) (.leaf 0x1c05598d5dd)) (.fork
      (.leaf 0x18b33b6cebd) (.leaf 0xbefae56b3b92373258b2e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b84edd) (.leaf 0x3133382c9d3)) (.leaf 0x53dd173)) (.fork (.fork
      (.leaf 0x1ab32ceca91) (.leaf 0x2fccbf19d8775cdab157a53194c052e145ccd63))
      (.leaf 0x1d5b6a2da1d))) (.fork (.fork (.fork (.leaf 0x1a89) (.leaf 0xb972e5ab962e56))
      (.leaf 0x179d58d55bd)) (.fork (.fork (.leaf 0x289f3794dc7) (.leaf 0x5ee95c1))
      (.leaf 0x3d10f3a3cc0e83)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574d)
      (.leaf 0x64b17cf3234bd82f10ba6)) (.leaf 0x75ed319)) (.fork (.fork (.leaf 0xe9f34dcd0f)
      (.leaf 0x7061c0e6e0daa562a130f48dcff53b40e0135a0a9e2a70a98292c91c)) (.leaf 0x165853c09b7)))
      (.fork (.fork (.fork (.leaf 0x18a124a491f) (.leaf 0x2cc4a3723348bb)) (.leaf 0x1b835d2d741))
      (.fork (.leaf 0x2fc53db4f63) (.leaf 0x13043b30d642a5092c))))))

/-- A part of `db8_80`. -/
def db8_80_51 : Bank ℕ :=
  .fork db8_80_49 db8_80_50

/-- A part of `db8_80`. -/
def db8_80_52 : Bank ℕ :=
  .fork db8_80_48 db8_80_51

/-- A part of `db8_80`. -/
def db8_80_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b08ea) (.leaf 0x5140917))
      (.leaf 0x138142c4ffd)) (.fork (.fork (.leaf 0x1a1124c4927)
      (.leaf 0xca723148bb050c125041c0c1)) (.leaf 0x1d3d5e6574b))) (.fork (.fork (.fork
      (.leaf 0x18b862d98b462c98b0) (.leaf
      (words [0x1b2c44a7229c09b5, 0x8df02f68bd82e98b, 0x3d94f545fd0be3d3, 0x25f097ba59915c55,
      0xb97ae5964a992]))) (.leaf 0x2e4d4e5538b)) (.fork (.fork (.leaf 0x10b13784d19)
      (.leaf 0x101f3b50d6d3588a9f24dc0c1)) (.leaf 0x247891423b08bb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d8cf5d) (.leaf 0x139a4e41386)) (.leaf 0x598d179)) (.fork (.fork
      (.leaf 0x243b2bacad7) (.leaf 0xbf26e64b98ae5eb935d877035ab153c1197437d0b63508d402a389ac))
      (.leaf 0x25f76acda55))) (.fork (.fork (.fork (.leaf 0x74a4109) (.leaf 0x137c4dc9368))
      (.leaf 0x17c559655c1)) (.fork (.fork (.leaf 0x2cfb382cde3) (.leaf 0xa99))
      (.leaf 0x645990c640902b2fb091c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3214c83)
      (.leaf 0x165c594917f2f68a72)) (.leaf 0x1c194365039)) (.fork (.fork (.leaf 0x4c0ca93)
      (.leaf 0xaa923348bb05140c1)) (.leaf 0x1d3763fd8b9))) (.fork (.fork (.fork (.leaf 0xa86ea17)
      (.leaf 0x17c2407cf5d2f88ba9)) (.leaf 0x1bf7539d475)) (.fork (.fork (.leaf 0x18af35bcd5b)
      (.leaf 0x17ba598ca74)) (.leaf 0x18b862b98a440a8bed)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4d7935c4d69358) (.leaf 0xbf12fc2bf02fbe)) (.leaf 0x14e14de52d9)) (.fork (.fork
      (.leaf 0x5cd4be9) (.leaf 0x62856624664a95)) (.leaf 0x2e5ba2f68a7))) (.fork (.fork (.fork
      (.leaf 0x43049b7) (.leaf 0x6f21bbe6ed0ed42a60930)) (.leaf 0x1d6d598d5e9)) (.fork
      (.leaf 0x1a973d64ecb) (.leaf 0xf763db0e97)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29cca71) (.leaf 0x1bca69891f24228c57)) (.leaf 0x17c7430501f)) (.fork (.fork
      (.leaf 0xbd129a4a2d) (.leaf 0xed424c48cd22ec143041c0c1)) (.leaf 0x2ce75f3d7bb))) (.fork
      (.fork (.fork (.leaf 0x6ff5bfb) (.leaf 0x5ef50b242c101f)) (.leaf 0x17d95425455)) (.fork
      (.fork (.leaf 0x14e73784d3d) (.leaf 0x1c1b6ac5a1324cc92a)) (.leaf 0x64417a84dc12083ce0afd))))
      (.fork (.fork (.fork (.fork (.leaf 0x4599164) (.leaf 0x51b146a51a1464))
      (.leaf 0x1c1b490d1a3)) (.fork (.fork (.leaf 0x45f4bdf) (.leaf 0x15d14c05031))
      (.leaf 0x2b917065be7))) (.fork (.fork (.fork (.leaf 0xa9924c48b9)
      (.leaf 0x5f1d6644e6938b3a54e832fb8a6a27009b7)) (.leaf 0x1a7f591d5cf)) (.fork (.fork
      (.leaf 0x14f13d64e9f) (.leaf 0xa4b)) (.leaf 0x599165a594117f2f60a70))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3794de3) (.leaf 0x2fc8bf1539737d8df426f89bc)) (.leaf 0x2cdd42f50b3))
      (.fork (.fork (.leaf 0x5cfca99) (.leaf 0x16205858a72)) (.leaf 0x2e67653d931))) (.fork (.fork
      (.fork (.leaf 0x5974145) (.leaf 0x648165142d90b43d38f4c3d20e83)) (.leaf 0x2cdb53d54e7))
      (.fork (.fork (.leaf 0x1c0b37e4d6d) (.leaf 0x1b8351c9173)) (.leaf 0x17925e2177e3acc914))))
      (.fork (.fork (.fork (.fork (.leaf 0x56f55bb)
      (.leaf 0x4e5938a4b852d940a50113d88f5c3234bd82f10ba6)) (.leaf 0x1a4b4d1d305)) (.fork (.fork
      (.leaf 0x7584c83) (.leaf 0x2fccbf19d877065c0659895df45f50df2a68a9829c4a4b))
      (.leaf 0x57394664bf902e3b18927))) (.fork (.fork (.fork (.leaf 0x574c92d)
      (.leaf 0x1a1d684d199)) (.leaf 0x2fcf59e5663)) (.fork (.leaf 0x9cfcf59)
      (.leaf 0x28bea2d1367))))))

/-- A part of `db8_80`. -/
def db8_80_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26ac9a9) (.leaf 0x5cd0a93))
      (.leaf 0x58ed011)) (.fork (.fork (.leaf 0x1c17274c931) (.leaf 0x9cacdd83758dbd))
      (.leaf 0x28c35f95799))) (.fork (.fork (.fork (.leaf 0x1a8e6a31a8a6a21a86) (.leaf
      (words [0x6829989ac2460916, 0x4bec2f10ba62c48a, 0x550d4c3508c8d321, 0x643050be37b4de23,
      0x4fd53d94f5517538, 0xed663597965b5941, 0xb3759345f257be5e, 0x2e56b952cf0])))
      (.leaf 0x166353f544b)) (.fork (.fork (.leaf 0x4d9cdc7)
      (.leaf 0x219e80d9ece75e5d6c756da966a51a8b5f194f648f51974328f623b5caa2))
      (.leaf 0x57115ba4b811783aa0a77)))) (.fork (.fork (.fork (.fork (.leaf 0x4115043)
      (.leaf 0xe9f3a54e81)) (.leaf 0x193f48dd18d)) (.fork (.fork (.leaf 0xe0b328cb9f)
      (.leaf 0x1aa948e50d1)) (.leaf 0x1d6d7015b83))) (.fork (.fork (.fork (.leaf 0x2899)
      (.leaf 0x17cd5f0966553f51674320f5f3d70ebf3a84e953a0cd5b2fc8bee2f449ad))
      (.leaf 0x1915592d5c5)) (.fork (.fork (.leaf 0x11ab3b6ce8b) (.leaf 0x1315))
      (.leaf 0xadfaa16a2b90cb32389be))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3590d623580d5e) (.leaf 0x1ab04c14d5e2a38926)) (.leaf 0xa2c50cb)) (.fork (.fork
      (.leaf 0x15052cbca6d) (.leaf 0x2cfe9d7e73e9cf2738698567d598d5d149051973298a8e))
      (.leaf 0x2a03648d90f))) (.fork (.fork (.fork (.leaf 0xbf3efc9)
      (.leaf 0xb9897bb49192444908ca223ac8bb)) (.leaf 0x1d6553c547b)) (.fork (.fork
      (.leaf 0x1a4b36a4d65) (.leaf 0x6e155da51c8d6e24d8934)) (.leaf 0x1d646ff1a9442f0c83)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e6d399) (.leaf 0xdda3740dc6)) (.leaf 0x17394c052ed)) (.fork
      (.fork (.leaf 0x6a94c97) (.leaf 0x1c104c0c937)) (.leaf 0x29c0a6629208bb))) (.fork (.fork
      (.fork (.leaf 0x4e6c9c1)
      (.leaf 0x248e923243174d1bcc6f29ab16965a4b4d78ecb36f8c563150a4b23148bb))
      (.leaf 0x2b695945647)) (.fork (.leaf 0x1c0d3da4ed7) (.leaf 0x6ad1aaa4c04d622a4892a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ce8b38) (.leaf 0x275697b8f75))
      (.leaf 0x19394325029)) (.fork (.fork (.leaf 0x3b54a9f) (.leaf 0x17ce4c0cf6137e09c0))
      (.leaf 0x1a9564b58a1))) (.fork (.fork (.fork (.leaf 0x75e5d77)
      (.leaf 0x2b7464ad65b58e15cb535545d512502b404cdef3718bee2fb0bde247891c))
      (.leaf 0x193553f545d)) (.fork (.fork (.leaf 0x166337ecd43) (.leaf 0xbe3))
      (.leaf 0x250093624b08c5)))) (.fork (.fork (.fork (.fork (.leaf 0x48f123a48e1236)
      (.leaf 0x647191a6459914)) (.leaf 0x2a2548f520b)) (.fork (.fork (.leaf 0x14f13214bcf)
      (.leaf 0x1c1e7071c1659b94704c210db40e0ed03500a9b29a093624d08b9)) (.leaf 0x2b97761dd55)))
      (.fork (.fork (.fork (.leaf 0xd6924c48cd) (.leaf 0x56e917d3afceb2)) (.leaf 0x1c0159655d9))
      (.fork (.leaf 0x17a33ceceb5) (.leaf 0x9d0a7389cb91f5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b5ced1) (.leaf 0x64d192a6480bec)) (.leaf 0x147d46b5171)) (.fork (.fork
      (.leaf 0x1a592b84a91) (.leaf 0x1d7e45f48cd22ec0c1)) (.leaf 0x1c176adda13))) (.fork (.fork
      (.fork (.leaf 0x194b) (.leaf
      (words [0x832f40ba729a491e, 0x8eb53a54e8b3794c, 0xe0517f407cf5e3d2, 0x453c54eb51714504,
      0x92a648d7c25cb566, 0xb2a04a7fa89ca259, 0xad]))) (.leaf 0x174157655bb)) (.fork (.fork
      (.leaf 0x867cdef) (.leaf 0x9ad)) (.leaf 0x2c18afc2bc8a4b28a88b8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x167459c967059b966c) (.leaf 0xbf12fc2b966e4f43510d243150bd))
      (.leaf 0x1d314d65313)) (.fork (.fork (.leaf 0x2e55326cc85) (.leaf 0x15d1466501f))
      (.leaf 0x59514ec4e110b43d309ab))) (.fork (.fork (.fork (.leaf 0x17992634919)
      (.leaf 0xd7635b0d62)) (.leaf 0x1aa55f65735)) (.fork (.leaf 0x2e5b3db4f57)
      (.leaf 0x2928a3628b08ba))))))

/-- A part of `db8_80`. -/
def db8_80_55 : Bank ℕ :=
  .fork db8_80_53 db8_80_54

/-- A part of `db8_80`. -/
def db8_80_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24cc931) (.leaf 0x14fe4e590c63d789bd))
      (.leaf 0x14e742dd007)) (.fork (.fork (.leaf 0x1ab3274c929) (.leaf
      (words [0xbb050c12504200c1, 0x4932249c8cd230c8, 0xa78a9c2a3c9c7250, 0x135c8d6b3580aa92,
      0xd040e4ec83b18e0, 0xe5aa94c012fe491d, 0x1d8175]))) (.leaf 0x289d5eed799))) (.fork (.fork
      (.fork (.leaf 0x64ed935) (.leaf 0x138e4e310d843390bb3ff4df037b0a48)) (.leaf 0x1635533544b))
      (.fork (.fork (.leaf 0x123737fcd23) (.leaf 0x1197407cede3b50a91)) (.leaf 0x102a4080a4b))))
      (.fork (.fork (.fork (.fork (.leaf 0x4049010) (.leaf 0x5f4cf5c3544c8d2f10ba6))
      (.leaf 0x17a34815185)) (.fork (.fork (.leaf 0x2e4d2c94b1b) (.leaf
      (words [0xd124ec92d23a8145, 0x4bdc2a64a9529209, 0x688f663b68ed235e, 0x24c2924249011aa4,
      0x5de54214e651f531, 0x1d5a706da1b684d]))) (.leaf 0x2cfb6acda8b))) (.fork (.fork (.fork
      (.leaf 0x96f4107) (.leaf 0xf623d24e952f1cba727008ed)) (.leaf 0x17db59cd5bf)) (.fork (.fork
      (.leaf 0x10b13d24e81) (.leaf 0xc1)) (.leaf 0x2b6ca81289c42cc9ac))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x34f0d3a34e0d36) (.leaf 0x2fbeb95923d3258b2e)) (.leaf 0x9c9508b))
      (.fork (.fork (.leaf 0x14712a64a67) (.leaf
      (words [0xc924ec92d05140c1, 0x4a9e2a68a9529c09, 0x7cf683b68d792a9, 0xb51b931246a91994,
      0xaa9686d5e2576547, 0x6fc9]))) (.leaf 0x1d7f651d8b3))) (.fork (.fork (.fork (.leaf 0xb3fecf9)
      (.leaf
      (words [0xec2f78bc6247891c, 0x4ffd37bcd512fb8b, 0xda136440ad013402, 0xd5175459512538d4,
      0x7c35e6565b572d5b, 0x64ad]))) (.leaf 0x1c195445471)) (.fork (.fork (.leaf 0x19253794d5b)
      (.leaf 0x5d2d47a46b4ff43ad4aa929b48eb)) (.leaf 0x1d406f61a704800c5b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e15381) (.leaf 0x17be42d8f4e356c9ad)) (.leaf 0x15d94c252e1)) (.fork (.fork
      (.leaf 0x62c4bf3) (.leaf 0x76050db410caa3)) (.leaf 0x3131ae46b87))) (.fork (.fork (.fork
      (.leaf 0x123927248ed) (.leaf 0x1ab34c0ca3523348bb)) (.leaf 0x289b594d635)) (.fork
      (.leaf 0x6f14ed5) (.leaf 0x167a59c12e13508a72)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a94aa3) (.leaf 0x58816163aaca72)) (.leaf 0x6445029)) (.fork (.fork
      (.leaf 0xd692a64a35) (.leaf 0x1173407c127)) (.leaf 0x2fc15f657cf))) (.fork (.fork (.fork
      (.leaf 0x1d3674d1d3274c1d2e) (.leaf 0x17c85f117c2430501f)) (.leaf 0x1915537d463)) (.fork
      (.fork (.leaf 0x15e135d4d47) (.leaf 0x921)) (.leaf 0x19365f393963d78b25)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4665197) (.leaf 0x59596545949650)) (.leaf 0x9ce51f3)) (.fork (.fork
      (.leaf 0x1363316cbc5) (.leaf 0x62911972a540c1)) (.leaf 0x3131706dc0d))) (.fork (.fork (.fork
      (.leaf 0xbed24748c3) (.leaf 0x645564659115c5)) (.leaf 0x1a9f598d5d5)) (.fork (.fork
      (.leaf 0x16593d64eab) (.leaf 0x1196)) (.leaf 0x1aa26a61a8e465ca94))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a58e94) (.leaf 0xbf16e5648f0b2e)) (.leaf 0x2fcf437d0cb)) (.fork
      (.fork (.leaf 0x62b4a9f) (.leaf
      (words [0x4024f893722ec0c1, 0x8a942a3ca4b28ac9, 0xf44b3a2cc0aa82a9, 0x5686d31445ccedc2,
      0x7065aa]))) (.leaf 0x1bfb6a4da11))) (.fork (.fork (.fork (.leaf 0x17cb) (.leaf
      (words [0x6a26f891e24508c2, 0x8eb53a54df62f10a, 0x61517f432901f3d7, 0x518d39a4e292f74,
      0x7d45f3d66457154f, 0x1]))) (.leaf 0x2e4d53fd4f1)) (.fork (.fork (.leaf 0x1d7137ecd77)
      (.leaf 0x117f)) (.leaf 0x74c9d287478edd2a9093c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57a55e3) (.leaf 0x10133a7ce95)) (.leaf 0x6ad5303)) (.fork (.fork
      (.leaf 0x2757329cc51) (.leaf 0x15d14c09197407c927)) (.leaf 0x579147c4c510443b7093b))) (.fork
      (.fork (.fork (.leaf 0x59849b7) (.leaf 0xf723da0d10)) (.leaf 0x19235eed72f)) (.fork
      (.leaf 0x2a153d74f35) (.leaf 0x2e5eb95138f))))))

/-- A part of `db8_80`. -/
def db8_80_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bf) (.leaf 0x5f892423dc8b39))
      (.leaf 0x174b410d01b)) (.fork (.fork (.leaf 0x25a12604977) (.leaf 0x4c30ecb24d88c3))
      (.leaf 0x2a115f157a3))) (.fork (.fork (.fork (.leaf 0x6e11b82) (.leaf 0x17c24e690293d88dfb))
      (.leaf 0x17ab536d459)) (.fork (.fork (.leaf 0x146d3594d3d) (.leaf 0x1ab32a44929))
      (.leaf 0x62c974a4c491aa3b68aa3)))) (.fork (.fork (.fork (.fork (.leaf 0x43050bf)
      (.leaf 0x48f123a433ce013494d1b)) (.leaf 0x1aa548dd199)) (.fork (.fork (.leaf 0xf5f323cba9)
      (.leaf 0x51f13144110edc250093e)) (.leaf 0x243b6f2dbb7))) (.fork (.fork (.fork (.leaf 0x2b85)
      (.leaf 0x17e23d98d0e)) (.leaf 0x193359955cb)) (.fork (.fork (.leaf 0x13953d74e95)
      (.leaf 0x1ab5)) (.leaf 0x3d88f583d38e8b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35e4d75) (.leaf 0x2cffb3d50b7)) (.leaf 0xa84d0cb)) (.fork (.fork
      (.leaf 0x15e92aa4a77) (.leaf 0x13172a5092c23348bb041c0c1)) (.leaf 0x2b7564bd915))) (.fork
      (.fork (.fork (.leaf 0x14fb) (.leaf 0x64d17cc4bad18545d4e953a0cbce29989ac23b4143))
      (.leaf 0x2467539d4b1)) (.fork (.fork (.leaf 0x1aa137e4d65) (.leaf
      (words [0x762a68a9825000c1, 0x4f723dc0ecb35e0d, 0xd0d5d94c01173411, 0x26fc1ab45f617cd5,
      0xd777569c197031bf, 0x75fd]))) (.leaf 0x3158c4c3108ba7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14b252c14ae52b14aa)
      (.leaf 0x2e63a3128afa29a8a059f565d3d7cf593824dc33504d0f2c9caf629dca35))
      (.leaf 0x189f4bfd2f5)) (.fork (.fork (.leaf 0x7034c9d)
      (.leaf 0x18ae4c012fe40c0ec83b18d602fccaa82a3c927)) (.leaf 0x56e94524ba901a3ac8913))) (.fork
      (.fork (.fork (.leaf 0x532498d) (.leaf 0x1bc9692d3173b2cdbe36f4a3523148bb050c125041c0c1))
      (.leaf 0x2e5d59bd659)) (.fork (.leaf 0x1d7f3ddcedd) (.leaf 0x7601d764c54d722a8893a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be3) (.leaf 0x2b68a8010b131e09a8))
      (.leaf 0x1aa5435502f)) (.fork (.fork (.leaf 0x10b12c44a49)
      (.leaf 0x1aa9684d2fe48f11993b18aa92a3c9c72504927)) (.leaf 0x1bed64558ad))) (.fork (.fork
      (.fork (.leaf 0x27549d4a7509d3a74c) (.leaf 0x5f1501f3238be32f64bc5)) (.leaf 0x1a9953c546b))
      (.fork (.fork (.leaf 0x17a33734d51) (.leaf 0x5f209b7)) (.leaf 0x51e9470519916e4018bd1))))
      (.fork (.fork (.fork (.fork (.leaf 0x4c15301) (.leaf 0x7619d847601d7e)) (.leaf 0xbf1523b))
      (.fork (.fork (.leaf 0x579cbdf) (.leaf 0x2a540c1)) (.leaf 0x2b819d2672b))) (.fork (.fork
      (.fork (.leaf 0x3d349ad) (.leaf 0x13164c31302)) (.leaf 0x1c0d59bd5dd)) (.fork
      (.leaf 0x19493dc4ebd) (.leaf 0xbf2ae62b3e92413288b3a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d14f3f) (.leaf 0x1501)) (.leaf 0x15cf465d179)) (.fork (.fork (.leaf 0x1bd92be4a9f)
      (.leaf 0x8cd22ec0c1)) (.leaf 0x1d7f6acda1b))) (.fork (.fork (.fork (.leaf 0x1bbf041c0c1)
      (.leaf
      (words [0xd82f409b726d091e, 0x4d513210bee2f68b, 0x450073ad4e95379, 0xe4b8d18542ed02b4,
      0x5c153ad458514138, 0x8d7995cb565d5945, 0x2cdd64]))) (.leaf 0x17a758fd5bd)) (.fork (.fork
      (.leaf 0x28ad37d4dc3) (.leaf 0x174b57a0936)) (.leaf 0x4df13724da0fff)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5f157c3) (.leaf 0xb98993e64b538c3dc8f663a54dec2c709b4247891c))
      (.leaf 0x28a34e2d363)) (.fork (.fork (.leaf 0xf413764d11) (.leaf 0x684d8b34c0d1962aa0aa6))
      (.leaf 0x59a15004e610c83d809bf))) (.fork (.fork (.fork (.leaf 0x18b92504923)
      (.leaf 0x9c94c55)) (.leaf 0x1bfd5f15743)) (.fork (.leaf 0x11ab410cff3)
      (.leaf 0x4d511ec4210db43130107))))))

/-- A part of `db8_80`. -/
def db8_80_58 : Bank ℕ :=
  .fork db8_80_56 db8_80_57

/-- A part of `db8_80`. -/
def db8_80_59 : Bank ℕ :=
  .fork db8_80_55 db8_80_58

/-- A part of `db8_80`. -/
def db8_80_60 : Bank ℕ :=
  .fork db8_80_52 db8_80_59

/-- A part of `db8_80`. -/
def db8_80_61 : Bank ℕ :=
  .fork db8_80_45 db8_80_60

/-- A part of `db8_80`. -/
def db8_80_62 : Bank ℕ :=
  .fork db8_80_30 db8_80_61

/-- A part of `db8_80`. -/
def db8_80_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30c0c1) (.leaf 0x138642d8f4e37989ae))
      (.leaf 0x1237433cff3)) (.fork (.fork (.leaf 0x1905263491f)
      (.leaf 0xae52b8e761dd2f706524740c4a8f24c08bb04940c1)) (.leaf 0x1c075f3d743))) (.fork (.fork
      (.fork (.leaf 0x17d25f417ce5f317ca) (.leaf 0x43010be3d4cded346cd11)) (.leaf 0x2a014e0536d))
      (.fork (.fork (.leaf 0xf5537b4d11) (.leaf 0x193462a51a345cd01f2a600c1))
      (.leaf 0x59994fe4e590c63d789c3)))) (.fork (.fork (.fork (.fork (.leaf 0x3d34f49)
      (.leaf 0x539c9ac)) (.leaf 0x15e146b517d)) (.fork (.fork (.leaf 0x1c0d2cbca9b)
      (.leaf 0x686caa82a98a8f250093e249c8bb)) (.leaf 0x1d816ac5a1b))) (.fork (.fork (.fork
      (.leaf 0x1bdd04940c1) (.leaf 0xadaab683794ddb)) (.leaf 0x17a358f55c1)) (.fork (.fork
      (.leaf 0x2a073794dd1) (.leaf 0x5d2c936)) (.leaf 0x14e453694d0401cbd4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2fbcbed) (.leaf 0x2b68a8010b731e09a8)) (.leaf 0x1ab1436502f))
      (.fork (.fork (.leaf 0x10bd2c74a4b) (.leaf 0x17c240a49c1)) (.leaf 0x1bf3648d8ab))) (.fork
      (.fork (.fork (.leaf 0xa21a884) (.leaf 0x5f3545d4e5d2e3407d0093a84e953238bd9))
      (.leaf 0x1aa55435469)) (.fork (.fork (.leaf 0x17b73794d51) (.leaf 0x1a1d4665031))
      (.leaf 0x51e9470519916e4018bd5)))) (.fork (.fork (.fork (.fork (.leaf 0x4c35309)
      (.leaf 0x9cb272a9c9a724)) (.leaf 0xbf1d247)) (.fork (.fork (.leaf 0x162f315cbdf)
      (.leaf 0x1a9d6a29a864e612ff431d02f37b8ca52a4892a)) (.leaf 0x2fc59d5674b))) (.fork (.fork
      (.fork (.leaf 0x3d5c9b7) (.leaf 0x74bcdbd)) (.leaf 0x1c0d59c55df)) (.fork (.leaf 0x6944ecb)
      (.leaf 0xbf2ae62b3e92433288b3a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27489d0) (.leaf 0x146e5190bd3)) (.leaf 0x5e65021)) (.fork (.fork
      (.leaf 0x288f267c98b) (.leaf 0x2a1e64294d43b5493124b08cd230c8bb050c12604200c1))
      (.leaf 0x2a0d5f157a7))) (.fork (.fork (.fork (.leaf 0x1bce6f31bca6f21bc6)
      (.leaf 0x4b650093a84e95)) (.leaf 0x17bb539d457)) (.fork (.fork (.leaf 0x148135e4d3d)
      (.leaf 0x102e407ced4)) (.leaf 0x62c974a4c491aa3b68aa5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43250c5) (.leaf
      (words [0x822f7cba628a8143, 0x4eb53a0cdef34e0c, 0x3150c1407d0113d6, 0x54e2d20847f90d04,
      0x7c957054ff53d545, 0x2fc2b9617e25f51]))) (.leaf 0x1ab14905197)) (.fork (.fork
      (.leaf 0x407cbe9) (.leaf 0xc4c4e092ce4b31)) (.leaf 0x25a36f2dbc1))) (.fork (.fork (.fork
      (.leaf 0x2cef) (.leaf 0x192d59ad5ba4614ebf3ac8e9f3a54bee26b491c)) (.leaf 0x193f59bd5c5))
      (.fork (.fork (.leaf 0x144b3aacea1) (.leaf 0xedd)) (.leaf 0x10c442e90b03fcca48))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x36a4da7) (.leaf 0xf623d60f4e)) (.leaf 0xa8750d5)) (.fork
      (.fork (.leaf 0x16532c4ca73) (.leaf 0x23348bb041c0c1)) (.leaf 0x2b8364ed91d))) (.fork (.fork
      (.fork (.leaf 0x15b9) (.leaf 0x57115ba5179454512517845c0ea83a54e8329d8a74))
      (.leaf 0x289753bd4cd)) (.fork (.fork (.leaf 0x1ab3382cd61)
      (.leaf 0x7561bf26fc1b835f0d7ba5d2d7432a88a9f)) (.leaf 0x36f0db236a0d0f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x535d4d5) (.leaf 0x5f3938b3238bd82f10ba6)) (.leaf 0x19054d952f7))
      (.fork (.fork (.leaf 0x7054c9b) (.leaf 0x19483d9cd57344491c))
      (.leaf 0x56e94524ba901a3ac8915))) (.fork (.fork (.fork (.leaf 0x539c9af)
      (.leaf 0x6f31a4b3b50dbc35b4d652a70934041c0c1)) (.leaf 0x2e6759e5659)) (.fork
      (.leaf 0x1d7f3dccee1) (.leaf 0x1d7e75d1317))))))

/-- A part of `db8_80`. -/
def db8_80_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24dc933) (.leaf 0x14fe4e590c63d789c3))
      (.leaf 0x14f142f5007)) (.fork (.fork (.leaf 0x1bc125e4933)
      (.leaf 0x491cecb2aa494124c48cd230c8bb050c12504200c1)) (.leaf 0x289b5eed79d))) (.fork (.fork
      (.fork (.leaf 0x6849a10) (.leaf 0xbf32fc664f9935598165e59615c5437d0bb42d8f5337b4d46351091c))
      (.leaf 0x1647537d449)) (.fork (.fork (.leaf 0x1243382cd25) (.leaf
      (words [0xf32aa0a9029a00c3, 0x502e3b2cd603294b, 0x1d146d4c4919745f, 0xb62a55d457014765,
      0x75fdc197045a1]))) (.leaf 0x518945845d0a67)))) (.fork (.fork (.fork (.fork (.leaf 0x407d01b)
      (.leaf 0x5f0d7bb5165173)) (.leaf 0x17a7481d185)) (.fork (.fork (.leaf 0x2e612ce4b1b)
      (.leaf 0xbf32fc6761dc0d6fc1ab153991ab46650df35e4aa82a38143)) (.leaf 0x2e5d6ab5a99))) (.fork
      (.fork (.fork (.leaf 0x97bc107) (.leaf 0x64d54634bad17f3d78ebf3ad4df82f8c9bf26b0913))
      (.leaf 0x17dd59d55c1)) (.fork (.fork (.leaf 0x10bd3d54e83) (.leaf 0x1b85))
      (.leaf 0xadcaa0aa2890bb32089b2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34f4d37)
      (.leaf 0x2fc6b979245)) (.leaf 0x274f433d089)) (.fork (.fork (.leaf 0x14772a7ca6d)
      (.leaf 0x2cfe9d7e73e9cf27386fc1bc959f5663576d2413298a98)) (.leaf 0x1d8165258b3))) (.fork
      (.fork (.fork (.leaf 0x2e5cb96ae58b95ae54) (.leaf 0x64b15ba407cf543238bd92f14ba9))
      (.leaf 0x1c175445475)) (.fork (.fork (.leaf 0x192937bcd5b) (.leaf 0x1a1129d092a))
      (.leaf 0x1d4a6f89a7a4828c65)))) (.fork (.fork (.fork (.fork (.leaf 0x4e1d385) (.leaf
      (words [0xe22f689c02450912, 0xf523d38e95356cb, 0x171173432d0b6409, 0xe5eed66557115c05,
      0xb9659405f617c]))) (.leaf 0x16514e052e1)) (.fork (.fork (.leaf 0x1903316cbed)
      (.leaf 0x7529be269e920a)) (.leaf 0x2e59b3c6cdd))) (.fork (.fork (.fork (.leaf 0x4c0c92b)
      (.leaf 0x7065ab1684d0d9)) (.leaf 0x28a55975635)) (.fork (.leaf 0x6f34ed5)
      (.leaf 0x17e05f592eb3528912)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa5)
      (.leaf 0x63c18e63af491e)) (.leaf 0x644502b)) (.fork (.fork (.leaf 0xdb92ba4a35)
      (.leaf 0x7501bd86f51bd26f419065e7936648011fe3b5caf62bd0a95)) (.leaf 0x2fc95f857cd))) (.fork
      (.fork (.fork (.leaf 0x1d4a7521d467511d42) (.leaf 0x5f117ba596138c4e08f4a2f64ba92c44a71))
      (.leaf 0x1923539d45d)) (.fork (.fork (.leaf 0x16393724d47) (.leaf 0xbf3))
      (.leaf 0x19365f393963d78b27)))) (.fork (.fork (.fork (.fork (.leaf 0x46b11aa)
      (.leaf 0x59f967c59e1676)) (.leaf 0x9d0d1f1)) (.fork (.fork (.leaf 0x138331ecbc7)
      (.leaf 0x11972a540c1)) (.leaf 0x248175e5d1f))) (.fork (.fork (.fork (.leaf 0xc53260c8c5)
      (.leaf 0x2ce5598d0b32c94a68)) (.leaf 0x1aa959c55d1)) (.fork (.fork (.leaf 0x16653d74ea9)
      (.leaf 0xf67)) (.leaf 0x1aa26a61a8e4664a94))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3aa8ea8) (.leaf 0x313338049c9)) (.leaf 0x12f7463d167)) (.fork (.fork
      (.leaf 0x62c4aa9) (.leaf 0x2a508cd22ec0c1)) (.leaf 0x1c116a95a11))) (.fork (.fork (.fork
      (.leaf 0x189d) (.leaf 0x596d38b42ecfff)) (.leaf 0x2e59542d4f1)) (.fork (.fork
      (.leaf 0x1d7337ecd79) (.leaf 0xbdf)) (.leaf 0x74c9d287478ee12a9093c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x58d5633) (.leaf 0x15123ffcf6c3460a48)) (.leaf 0x1bc14d4530b)) (.fork (.fork
      (.leaf 0x275f329cc57) (.leaf 0x64d58b357a55cb46ad17d2a90aa2)) (.leaf 0x15e651f93163b7893d)))
      (.fork (.fork (.fork (.leaf 0x598c9c3) (.leaf 0x692d3163b2cdb33158a3523148bb050c125041c0c1))
      (.leaf 0x19355f3572d)) (.fork (.leaf 0x2b873d9cf3f) (.leaf 0xbf2afc04e54df62c989be))))))

/-- A part of `db8_80`. -/
def db8_80_65 : Bank ℕ :=
  .fork db8_80_63 db8_80_64

/-- A part of `db8_80`. -/
def db8_80_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913) (.leaf 0x145e4bd90263af8923))
      (.leaf 0x138d42f4fff)) (.fork (.fork (.leaf 0x1a1d24f4929) (.leaf
      (words [0xcd22ec143041c0c1, 0x8a982a3894024f88, 0xb54dbd3150aa82a9, 0xc6ac5a6149192443,
      0xd7774ddd347079c1, 0x313175fd]))) (.leaf 0x1d5b5eed74d))) (.fork (.fork (.fork
      (.leaf 0x190864199046409900) (.leaf
      (words [0x1129c09c026d89b4, 0x4df02f60ba62c6cb, 0x3e14e745fcf573a5, 0x25ee966459814fc5,
      0xe4db3c592a64897c, 0x2fc0b99a]))) (.leaf 0xb95538d)) (.fork (.fork (.leaf 0x10c537d4d19)
      (.leaf 0xd63)) (.leaf 0xbf22fa0a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x3d8cf61)
      (.leaf 0x3d7cdfa37e0c8d2e9cb9d)) (.leaf 0x59ad17d)) (.fork (.fork (.leaf 0x25f12ce4adf)
      (.leaf 0x4684d6924c48cf)) (.leaf 0x272569fda63))) (.fork (.fork (.fork (.leaf 0x1d51) (.leaf
      (words [0x6a27009be23b48c5, 0x8d512fb8be32f1ca, 0xa0cdef376cdd3371, 0xf3d78f373cb8ebf3,
      0x3664bdd1fc47e917, 0x9164758d54634e59, 0x5ed17b25e7979d59, 0xa2b991d6419905])))
      (.leaf 0x17cf598d5bb)) (.fork (.fork (.leaf 0x31313824dff) (.leaf 0x1477))
      (.leaf 0x1a7e69d1a6a40c4926))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x326cc97)
      (.leaf 0x64b19224634bee)) (.leaf 0x1c1b436d03b)) (.fork (.fork (.leaf 0x4c34a9f)
      (.leaf 0xaa825040c1)) (.leaf 0x1d5564558b3))) (.fork (.fork (.fork
      (.leaf 0x2b6eadb2b6aada2b66) (.leaf 0x5f4579953fd45943150093238bd9)) (.leaf 0x1bf753bd477))
      (.fork (.fork (.leaf 0x18b935e4d5b) (.leaf 0x1a11466492a)) (.leaf 0x62c18a66270bf1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4d7d35b) (.leaf 0x4e610c83d809bf)) (.leaf 0x14e74e152d9))
      (.fork (.fork (.leaf 0x5d14be9) (.leaf 0x130d3b58a95)) (.leaf 0x2e63a30e8a5))) (.fork (.fork
      (.fork (.leaf 0x118d24748eb) (.leaf 0x6ecced4)) (.leaf 0x1d7759c55e1)) (.fork
      (.leaf 0x1aa53db4ec7) (.leaf 0x10de4350ffd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29dca73) (.leaf 0x6fa1a804840c6f)) (.leaf 0x17d1432501f)) (.fork (.fork
      (.leaf 0xc472b7ca2b) (.leaf 0x1d7362e57d23b849be26f0941)) (.leaf 0x2cf15f557bd))) (.fork
      (.fork (.fork (.leaf 0x7005bfd) (.leaf 0xb9517cc5f255ba37b0c8d3208bd92f1cba6))
      (.leaf 0x18a151a545f)) (.fork (.fork (.leaf 0x14f537b4d39) (.leaf 0x10264070ffe3fd0e82))
      (.leaf 0x19205ee13803d20b11)))) (.fork (.fork (.fork (.fork (.leaf 0x45d516f)
      (.leaf 0x53414ce53314c8)) (.leaf 0x75ad1ab)) (.fork (.fork (.leaf 0x47d4c55)
      (.leaf 0x190b62955cf572d031404cbda2f60926)) (.leaf 0x2cfb706dbf3))) (.fork (.fork (.fork
      (.leaf 0xaa524f48bb) (.leaf 0x64c992b5f0966456e92f44bad17e3af0e953a0c923))
      (.leaf 0x1a9959655cf)) (.fork (.fork (.leaf 0x14fd3d74e9f) (.leaf 0xa48))
      (.leaf 0x17ce5f117ba460cbe4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x37bcdeb)
      (.leaf 0x2fcfbf149c1)) (.leaf 0x2cf543550b7)) (.fork (.fork (.leaf 0x5d14a9f)
      (.leaf 0x4c08eca2aa40c1)) (.leaf 0x2fcf653d93b))) (.fork (.fork (.fork (.leaf 0x167b)
      (.leaf 0x596d5bc53c545c45cd0c442c0e9529a8a6827009ac)) (.leaf 0x2cdd53d54eb)) (.fork (.fork
      (.leaf 0x1c1b382cd6b) (.leaf 0x706d47245ccca7)) (.leaf 0x18fa63c18e63afc91e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x572d5c5)
      (.leaf 0x1927594d635572d3814bd50b740a50113794c782fb4bd82f1c9a8)) (.leaf 0x1a614d652ff))
      (.fork (.fork (.leaf 0x75acc8f) (.leaf
      (words [0x9f29c4a68299893d, 0x8eda35e4bf32a8ca, 0x17d31245f50df410, 0x1570147651d146e5,
      0xb8362b98a9577d5d, 0x2fccbf19d877065]))) (.leaf 0x57394664bf902e3b18929))) (.fork (.fork
      (.fork (.leaf 0x575c933) (.leaf
      (words [0xc522ec143041c0c1, 0x4c4d2a40981249c8, 0xb2ce0b3580c54314, 0xb4c6131640c4ee13,
      0x1d7e74d1a4]))) (.leaf 0x2fcf59fd66b)) (.fork (.leaf 0x9d5cf71) (.leaf 0x2b8eae1137b))))))

/-- A part of `db8_80`. -/
def db8_80_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab) (.leaf 0x174c4c511ac3b70aa5))
      (.leaf 0x5915013)) (.fork (.fork (.leaf 0x1c1b274c933) (.leaf 0xc4c4a3723348bb))
      (.leaf 0x29f95ec57a7))) (.fork (.fork (.fork (.leaf 0x1a986a59a946a49a90) (.leaf
      (words [0x7629d0a70247891c, 0x8d54320cc7b2fb0a, 0x2f0f543d28ded378, 0xd4e193844e090be4,
      0x65d59514f553b145, 0x759345f257be598d, 0xbf1ae56b952cf0b3]))) (.leaf 0x173d51b5459)) (.fork
      (.fork (.leaf 0x4dccdd1) (.leaf 0x684d5da51a530a40c4ed224d8934))
      (.leaf 0x62817384c011983b20a8f)))) (.fork (.fork (.fork (.fork (.leaf 0x423508b)
      (.leaf 0xb392cbca35)) (.leaf 0x1a13468d199)) (.fork (.fork (.leaf 0xe9f2f3cba7) (.leaf
      (words [0xa82a98a6c29a8a68, 0x91aa4108eda35d0a, 0x7495c056f93194c4, 0x8686d8b25ce55d45,
      0x1d7]))) (.leaf 0x1d777035b85))) (.fork (.fork (.fork (.leaf 0x28ab)
      (.leaf 0x5f0966556e93964bd0ebf3ad49ad)) (.leaf 0x1915591d5cb)) (.fork (.fork
      (.leaf 0x12d73a7ce95) (.leaf 0xca4)) (.leaf 0xae1aa1ea2d90d132589c6))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x358cd61) (.leaf 0x75f9317)) (.leaf 0xa2d50d5)) (.fork (.fork
      (.leaf 0x56fca77) (.leaf 0x7019bfc6fc8a9a)) (.leaf 0x2a0d64b590f))) (.fork (.fork (.fork
      (.leaf 0x145b) (.leaf 0x5eed17326d8922)) (.leaf 0x1d6553d547d)) (.fork (.fork
      (.leaf 0x1a5536c4d65) (.leaf 0x5eed173)) (.leaf 0x1d646ff1a9442f0c85)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5165455) (.leaf 0x64c17ce56f538b40a4f583238bcf2f10ba6))
      (.leaf 0x174b4c4d2eb)) (.fork (.fork (.leaf 0x6aacc9b) (.leaf 0x15d14c10a9224dc929))
      (.leaf 0xbd82f38bc42e988c3))) (.fork (.fork (.fork (.leaf 0x5144919) (.leaf 0x1a636964a91))
      (.leaf 0x2b7b59ad647)) (.fork (.leaf 0x1c173ddced3) (.leaf 0x6ac9aa84c14d602a40928))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ea4ba7) (.leaf 0x53794d44024bce))
      (.leaf 0x1947437d029)) (.fork (.fork (.leaf 0x3cbcaf7)
      (.leaf 0x75197c2596163e3b54aa92a64a8f24c40c1)) (.leaf 0x1aa965058a1))) (.fork (.fork (.fork
      (.leaf 0x90c242e) (.leaf 0x192b5f157bf5e615cb53e545d512501f401cdf82f64bc7))
      (.leaf 0x194d5455461)) (.fork (.fork (.leaf 0x166337dcd47) (.leaf 0x173b))
      (.leaf 0x2aa0a9e2a50a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5239)
      (.leaf 0x653994c6521946)) (.leaf 0x2b97491d215)) (.fork (.fork (.leaf 0x14fd3234bcf)
      (.leaf 0x19415780a9529c80c1)) (.leaf 0x2cf975fdd5f))) (.fork (.fork (.fork
      (.leaf 0xdb926048cd) (.leaf 0x165937c4d46)) (.leaf 0x1bfd59655df)) (.fork
      (.leaf 0x17cd3d74eb3) (.leaf 0xa2b28a2a2612013168af2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b5ced5) (.leaf 0x64d19324325029)) (.leaf 0x539d171)) (.fork (.fork
      (.leaf 0x1a712be4a95) (.leaf 0x45f48cd22ec0c1)) (.leaf 0x1d2f698da1b))) (.fork (.fork (.fork
      (.leaf 0x6954109) (.leaf 0x14e73798d3d)) (.leaf 0x174b578d5bb)) (.fork (.fork
      (.leaf 0x272b3774dbd) (.leaf 0x1c0d5d1cd4b)) (.leaf 0x3768dd03718d19)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5cb972c) (.leaf
      (words [0xe32c70b11292c9b4, 0x50ba3d60f4d37b0b, 0xf1d7bf4e4138d42f, 0xfb37593564817cf5,
      0xb95ae4]))) (.leaf 0x1d694e45319)) (.fork (.fork (.leaf 0x2fc7329cc8d)
      (.leaf 0x119740bcd5f)) (.leaf 0x59494ea4e090b23d289af))) (.fork (.fork (.fork
      (.leaf 0x17c926e4919)
      (.leaf 0xc4cdc0d4c012fe3d98ecb35b8d6c2cbcaa92a68a9028dca2b250492823140c1))
      (.leaf 0x1aa55f75739)) (.fork (.leaf 0x2e633dccf55) (.leaf 0x12e045e10103aa0d402f60a70))))))

/-- A part of `db8_80`. -/
def db8_80_68 : Bank ℕ :=
  .fork db8_80_66 db8_80_67

/-- A part of `db8_80`. -/
def db8_80_69 : Bank ℕ :=
  .fork db8_80_65 db8_80_68

/-- A part of `db8_80`. -/
def db8_80_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x49190de3dd8ca6))
      (.leaf 0x12ff40bcffd)) (.fork (.fork (.leaf 0x193526f491d)
      (.leaf 0xca72a3ca3523148bb050c125041c0c1)) (.leaf 0x1c175f85747))) (.fork (.fork (.fork
      (.leaf 0x18a462898a0627989c) (.leaf
      (words [0x382c6ca7729a0a67, 0x8e9537b4de43518d, 0x3d54e7517117a45b, 0xb598165e59615bc5,
      0x7cf5f257c25ef566, 0xb3c192d649d]))) (.leaf 0xb3b5381)) (.fork (.fork (.leaf 0x101b352cd19)
      (.leaf 0x7065305436d01f3b2cd652a7ca7624dc0c1)) (.leaf 0x167a54490da3dc89d3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d64f55) (.leaf 0xbe326f09b226a091e244c8b8)) (.leaf 0x5965179)) (.fork
      (.fork (.leaf 0x1d7f2cecaa3) (.leaf 0x465ca9422ec0c1)) (.leaf 0x24856aa5a4b))) (.fork (.fork
      (.fork (.leaf 0x70340c3) (.leaf 0x19355f2146351412eb45fcf5e3afceb537e0df62f8c92323a88c5))
      (.leaf 0x17c559755bd)) (.fork (.fork (.leaf 0x2b7737bcddb) (.leaf 0xaa4))
      (.leaf 0x164c5909638404cbde))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3170c5a)
      (.leaf 0x2a2aa3090d932889d2)) (.leaf 0x6f9503b)) (.fork (.fork (.leaf 0x45f4a75)
      (.leaf 0x7561aa55f657c25d2d4f0515945046ad0d040a4f6835bcbdc2a889ac)) (.leaf 0x1c1165058ab)))
      (.fork (.fork (.fork (.leaf 0x2a06a812a02a8029fe)
      (.leaf 0x19345f114fe517d4594bd4f543a54df83544bee2fb0bd5)) (.leaf 0x1bef539d473)) (.fork
      (.fork (.leaf 0x17d337ecd51) (.leaf
      (words [0x9f29d08eb23340c3, 0x8f70352cb392a90a, 0x5f50d84338ff43dc, 0x657715d651d13094,
      0x70658af5d3574]))) (.leaf 0x5d297405cd91824068be3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c5d315) (.leaf 0xadbab6cadaab68)) (.leaf 0x147b4c4d2d7)) (.fork (.fork
      (.leaf 0x16633234bdd) (.leaf 0xf772a54941)) (.leaf 0x2ce7a2be89b))) (.fork (.fork (.fork
      (.leaf 0x40a4923) (.leaf 0x5d3131446b0edc2aa0aa6)) (.leaf 0x1d6959855e9)) (.fork
      (.leaf 0x6994ecb) (.leaf 0x3dc0f663a54d0e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29aca67) (.leaf 0x18b06298bf1)) (.leaf 0x17bd42d501f)) (.fork (.fork
      (.leaf 0x313127449c7) (.leaf 0x4c5cedf)) (.leaf 0x2b755f157b1))) (.fork (.fork (.fork
      (.leaf 0x6fb5be9) (.leaf 0x2cdda2897bb53bd45943050b5407d0073d4cf4f3ad4e813208bd52e989b2))
      (.leaf 0x17c553c5459)) (.fork (.fork (.leaf 0x14e7379cd37) (.leaf 0x103b40c4ff5))
      (.leaf 0x18f85e4135847c0aeb)))) (.fork (.fork (.fork (.fork (.leaf 0x43550d1)
      (.leaf 0x3db0c9b)) (.leaf 0x1c0d48dd1a3)) (.fork (.fork (.leaf 0x4374ca5)
      (.leaf 0x4c11302465d0313ffcff5)) (.leaf 0x27557035bc9))) (.fork (.fork (.fork
      (.leaf 0xa2d23148bb) (.leaf 0x193056e94f54bd0f533af0eb53a54bee26b4922))
      (.leaf 0x1a4b58555d1)) (.fork (.fork (.leaf 0x14e73d3ce9f) (.leaf 0x1c0f))
      (.leaf 0x4e693904e19167))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3748dd03738dcc)
      (.leaf 0x2fc8be8)) (.leaf 0xae050cb)) (.fork (.fork (.leaf 0x16712cc4a73) (.leaf
      (words [0x7026b89aa24c00c1, 0x4ed43aa4b122a60a, 0xd7935c4c2d2e13d2, 0xc6f2161457653834,
      0x919a4626fddbc]))) (.leaf 0x2cf96525921))) (.fork (.fork (.fork (.leaf 0x1631)
      (.leaf 0xb3b2cc4a37)) (.leaf 0x2a0d53d54d7)) (.fork (.fork (.leaf 0x1bf53794d6f)
      (.leaf 0x1d5e7065ab351c924245cd0d824dc0c3)) (.leaf 0x14c052d94ac3a84a66)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53fd4fd) (.leaf 0x17d259895cb4e693964b851733d88d3d))
      (.leaf 0x19334e6d2f5)) (.fork (.fork (.leaf 0x74acc4d) (.leaf 0x68458a94bf902f3b18a92))
      (.leaf 0x572146040a091f))) (.fork (.fork (.fork (.leaf 0x56fc919)
      (.leaf 0x275e9d5994d63f98f82ce4983248c8bb)) (.leaf 0x2fc559c5663)) (.fork (.leaf 0x9734f4f)
      (.leaf 0x9d7a7544d64dbe))))))

/-- A part of `db8_80`. -/
def db8_80_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2608980) (.leaf 0x145c4b5916e3a78a6d))
      (.leaf 0x15094345009)) (.fork (.fork (.leaf 0x1c0d2724931)
      (.leaf 0x1d2f6fb1be86a49a746959a134c0924735d8a8e25008c3)) (.leaf 0x28af5f45799))) (.fork
      (.fork (.fork (.leaf 0x69dda75) (.leaf
      (words [0x1226f09b226b0916, 0x4de23558c7a2f8cb, 0x7cf533d28f4837b, 0x54e450df42c90b04,
      0x66f596d65054414f, 0x2e66b3e2cf15eed]))) (.leaf 0x165953cd44b)) (.fork (.fork
      (.leaf 0x4c5cd79) (.leaf 0x6a758a1573d5cb51b545f465d17d2fb8a90)) (.leaf 0x57295c045f8a71))))
      (.fork (.fork (.fork (.fork (.leaf 0x40c102e) (.leaf 0x2fc2bf02e5643410c5326cb2e))
      (.leaf 0x190347ed18d)) (.fork (.fork (.leaf 0xdd931c4b9f) (.leaf 0x1c0d46aca9526b40c1))
      (.leaf 0x1d316f25b83))) (.fork (.fork (.fork (.leaf 0x9cf4145) (.leaf 0x15ba3afceb226b48ed))
      (.leaf 0x18b957a55cb)) (.fork (.fork (.leaf 0x11853ad4e8d) (.leaf 0x1303))
      (.leaf 0xadd2a0ca2910c132109b4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3544d4d)
      (.leaf 0x65012f5355891e)) (.leaf 0xa2850bd)) (.fork (.fork (.leaf 0x14f12c6ca69)
      (.leaf 0xb3e1ab16a297e15f357ba5ce5243465cca02f90b382a40a8e)) (.leaf 0x28a564b5905))) (.fork
      (.fork (.fork (.leaf 0x2fc4bf0afc0befafbc) (.leaf 0x45ccd3c)) (.leaf 0x1d5d539d47d)) (.fork
      (.fork (.leaf 0x1a1335acd61) (.leaf 0x17bb45cc937)) (.leaf 0x1d5e6fd9a8e42d8c79)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e5d395) (.leaf 0xa85d93b5cbd029)) (.leaf 0x16634e652e3))
      (.fork (.fork (.leaf 0x692cc3f) (.leaf 0x92d)) (.leaf 0x2fc9b986e4d))) (.fork (.fork (.fork
      (.leaf 0x4e1c9ad) (.leaf 0x90c5bcb6ef9bb43b54a9b)) (.leaf 0x2a0d597563f)) (.fork
      (.leaf 0x1c0d3db4ed1) (.leaf 0x6ac1aa64bfcd5e2a38926)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c70b1a) (.leaf 0x1d2e7490edf)) (.leaf 0x192f4305029)) (.fork (.fork
      (.leaf 0xe092ce4a35) (.leaf 0x7011bfa6fc0a98)) (.leaf 0x1a75642d8a5))) (.fork (.fork (.fork
      (.leaf 0x75a5d63) (.leaf 0xadb191064295cb53ad4e151754494e0537a4b650073794dc6351cbce))
      (.leaf 0x193153c545d)) (.fork (.fork (.leaf 0x165d37b4d43) (.leaf 0x913))
      (.leaf 0x19485f812403dc0b3b)))) (.fork (.fork (.fork (.fork (.leaf 0x48011fe47f11fa)
      (.leaf 0x5f997e45f897e0)) (.leaf 0xa2c5201)) (.fork (.fork (.leaf 0x51acbd5)
      (.leaf 0x1aa82a540c1)) (.leaf 0x275f7605d2f))) (.fork (.fork (.fork (.leaf 0xc97271c8c3)
      (.leaf
      (words [0xac26a891c2450912, 0xcbd02f38a6829989, 0xa54df8356cc8f2f6, 0xa42e90293d88eb53,
      0x39a4e292eb46350c, 0x154f653b14635155, 0x5cb565e595965457, 0x4864c59235f0d7bb,
      0x2fc6b9819]))) (.leaf 0x1bbf587d5d9)) (.fork (.leaf 0x17993cbceb5)
      (.leaf 0x1d6e7591d5a46acaa4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b2cec9)
      (.leaf 0xb272c4ca2d)) (.leaf 0x13794845167)) (.fork (.fork (.leaf 0x1a112a64a8f)
      (.leaf 0x2fccbf19c0d6ac519745f4d792a38143)) (.leaf 0x1c176acda11))) (.fork (.fork (.fork
      (.leaf 0x643c127) (.leaf
      (words [0xbe24789142308143, 0xba629b0a6a27009, 0x7d8d3d323cbcf2f1, 0x63d50f4a3ad4e953,
      0x39146150ba407cf5, 0xe14f6518d4574e55, 0x5f497cf59794ff53, 0x17d4]))) (.leaf 0x2e63544d4f5))
      (.fork (.fork (.leaf 0x7b64df9) (.leaf 0x1475)) (.leaf 0x9d5a5ee9218f75)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1660597965c5969658) (.leaf
      (words [0x1c299ca4b28a89ac, 0xd1831e0bdf2e98b, 0xd54e9e3a54dee37b, 0xa407d0114024f583,
      0x38b4e090c042f50b, 0x54f153ad45c4e41, 0x5f497bf59d966b57, 0x2e4f64d5923])))
      (.leaf 0x704d30f)) (.fork (.fork (.leaf 0x2ced326cc79) (.leaf 0x5745302465d01f))
      (.leaf 0x163c535136c3cd0995))) (.fork (.fork (.fork (.leaf 0x174b24ec913)
      (.leaf 0x684d3004bf8ecb3580aa92a40a48250493224a08c5)) (.leaf 0x1a8f5ef573b)) (.fork
      (.leaf 0x2cff3ddcf4f) (.leaf 0xb3caa04a2725cc919219480b1ec46fd1a8c5ef14ec))))))

/-- A part of `db8_80`. -/
def db8_80_72 : Bank ℕ :=
  .fork db8_80_70 db8_80_71

/-- A part of `db8_80`. -/
def db8_80_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927) (.leaf 0x58c93623ca898b))
      (.leaf 0x147b410d007)) (.fork (.fork (.leaf 0x1aa52724927) (.leaf 0x2725423108a))
      (.leaf 0x27455f35791))) (.fork (.fork (.fork (.leaf 0x193064b992c64a9928) (.leaf
      (words [0x67292ca2a26c8143, 0x8be32f68bd829c0a, 0x7bcd383440c9b320, 0xb4e0d17f45b8e953,
      0x66457054e7517138, 0x6ecf15f2567259ad, 0xbf02e63b9]))) (.leaf 0xbf1d395)) (.fork (.fork
      (.leaf 0x118d3554d23)
      (.leaf 0x75b1c0a6fc5b836a19a1d53b14e651f546d46b51a33d88ed73b2caa42a88a9e))
      (.leaf 0x10284078a49)))) (.fork (.fork (.fork (.fork (.leaf 0x3ddcf73)
      (.leaf 0x5f38c8f2f1cba9)) (.leaf 0x174b46ad183)) (.fork (.fork (.leaf 0x2b732c6cb07)
      (.leaf 0xa9b22ec0c1)) (.leaf 0x2b7d6a75a7f))) (.fork (.fork (.fork (.leaf 0x2455)
      (.leaf 0x2cddadc289a596d64758fd17f42d90b437bcddb31e89aa)) (.leaf 0x17d3598d5bf)) (.fork
      (.fork (.leaf 0x10113aa4e81) (.leaf 0x1740)) (.leaf 0xada2a00a2610b131e09a8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x329cca5) (.leaf 0x28a0a2591ff)) (.leaf 0x1d7f4375045))
      (.fork (.fork (.leaf 0x5184a6d)
      (.leaf 0x3133b3eecec6ac58a262817d85f517ba541101f326c92d23a8145)) (.leaf 0x1d7164e58b7)))
      (.fork (.fork (.fork (.leaf 0xb372cda) (.leaf 0x192d5f497cc5f114f653c145f51653972fa0bc5))
      (.leaf 0x1c115425473)) (.fork (.fork (.leaf 0x191d376cd59) (.leaf 0x6844aa82a9092a))
      (.leaf 0x74d1bcc69911f44230c53)))) (.fork (.fork (.fork (.fork (.leaf 0x4ded377)
      (.leaf 0x65017d85f397cd597965c59615c456f55ba4e2d178432ceab37e8a772700919))
      (.leaf 0x14fd4e552d7)) (.fork (.fork (.leaf 0x17d5326cbe9) (.leaf 0x11993b54a95))
      (.leaf 0x2e63a8aea0d))) (.fork (.fork (.fork (.leaf 0x11f3260c8ed)
      (.leaf 0x1c187038d6d2a60930)) (.leaf 0x2741598562f)) (.fork (.leaf 0x6ecced3)
      (.leaf 0x151054192d734d8a66)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a6ca99)
      (.leaf 0x1d7e7058ca5)) (.leaf 0x18fd4235029)) (.fork (.fork (.leaf 0xca12ce4a2b)
      (.leaf 0x69557925cf4eb336e8d653534a3624508ce)) (.leaf 0x2e5d5f6d7c7))) (.fork (.fork (.fork
      (.leaf 0x1c1e7071c1a7061c16) (.leaf 0xb9517c93234bd92f10ba6)) (.leaf 0x190b536d461)) (.fork
      (.fork (.leaf 0x15c53554d41) (.leaf 0x1197407c927)) (.leaf 0x19305f213903d60b1b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x45fd17b) (.leaf 0x57515d257415ce)) (.leaf 0x1d7f491d1ad))
      (.fork (.fork (.leaf 0x12e12f64bc5) (.leaf 0x7079c1c7059243468c93624d08ed))
      (.leaf 0x2fc17045c07))) (.fork (.fork (.fork (.leaf 0xb3927448b9)
      (.leaf 0xff33a0cd543528d0e)) (.leaf 0x1aa3598d5cf)) (.fork (.fork (.leaf 0x16473cfcea9)
      (.leaf 0x1509)) (.leaf 0x193464a9920463cbec))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf7) (.leaf 0x2cf048f50b7)) (.leaf 0x2e67437d0c1)) (.fork (.fork
      (.leaf 0x5f54b2f) (.leaf 0x7589bfa6a490ba)) (.leaf 0x1bbb692da13))) (.fork (.fork (.fork
      (.leaf 0x5e8c127) (.leaf 0x64ad46345ccbee)) (.leaf 0x2cf9544d4e7)) (.fork (.fork
      (.leaf 0x1d5f379cd79) (.leaf 0x45cc937)) (.leaf 0x6f31bc26ee0ed32a70934)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15de57715da57615d6) (.leaf 0x17bf59455c1407d01131e0bda2f609a8))
      (.leaf 0x1aa34e6d305)) (.fork (.fork (.leaf 0x7614ca7)
      (.leaf 0x5745302465d01f3b50ecb35b4a91249c8b9)) (.leaf 0x57614704c210383b40933))) (.fork
      (.fork (.fork (.leaf 0x589c981) (.leaf 0x275c9d493504d38dbc)) (.leaf 0x190f5e8d72d)) (.fork
      (.leaf 0x28ad3d74f2b) (.leaf 0xb982e564e2cdea2c689b2))))))

/-- A part of `db8_80`. -/
def db8_80_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc)
      (.leaf 0x64813803d20b13)) (.leaf 0x1663432d013)) (.fork (.fork (.leaf 0x1d7f274c93b)
      (.leaf 0x3b2c931233c8c322ec0c1)) (.leaf 0x2a0b5f257a3))) (.fork (.fork (.fork
      (.leaf 0x6a8da9d) (.leaf 0x5f114fd515539a4e611753d88f552f40bc72e98a68))
      (.leaf 0x17995335459)) (.fork (.fork (.leaf 0x4e6cdf9) (.leaf
      (words [0x68299893624d0923, 0x10ce40e0f723b40a, 0x1c947051b94624c2, 0xf65218b352014745,
      0x1d79705dc0]))) (.leaf 0x18ac5d1130c3b50a99)))) (.fork (.fork (.fork (.fork
      (.leaf 0x42dd0b5) (.leaf
      (words [0x2a26a89a824548b8, 0xbda2e98b2f292ca, 0xad4e833794ca231e, 0x7407d0113da0f4f3,
      0x1fe43510d243410b, 0x4d5c153ad3814821, 0xb3d17bf59]))) (.leaf 0x6a1d199)) (.fork (.fork
      (.leaf 0xf4931e4ba7) (.leaf 0x70351732a540c1)) (.leaf 0x1d87705db83))) (.fork (.fork (.fork
      (.leaf 0xa8ac127) (.leaf 0x166f57152363da0eab3a54a72)) (.leaf 0x192d59655cb)) (.fork (.fork
      (.leaf 0x130b3b4ce97) (.leaf 0x1679)) (.leaf 0x27089b826b88ed))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35bcd6d) (.leaf 0x2fc04e5cdf62c989be)) (.leaf 0xa8250bd)) (.fork
      (.fork (.leaf 0x15d72a6ca77) (.leaf
      (words [0x9a2a50a8f2924929, 0xd0ca3d98ec62cbca, 0x39947351b52fe465, 0x27045aa5598d4ec5,
      0xb3c1d7]))) (.leaf 0x2b69649d915))) (.fork (.fork (.fork (.leaf 0x5354125)
      (.leaf 0x19345f355ba45f501f)) (.leaf 0x1d7f544547d)) (.fork (.fork (.leaf 0x1a9937bcd63)
      (.leaf 0x75fdc196a3967851c531445ccf703b70940)) (.leaf 0x75d1c0c6a90c9b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x51cd46f) (.leaf 0x2e58b95ae545f895124304f72)) (.leaf 0x17c34e2d2eb))
      (.fork (.fork (.leaf 0x6eccc43) (.leaf 0x6a1994164b18a1572d46d517d23d45f501f3b2cd6d3594d47))
      (.leaf 0x117c45c88eb))) (.fork (.fork (.fork (.leaf 0x51bc933)
      (.leaf 0xc4c5c196ad9ab4684d24143790dc292ca3524a48bb)) (.leaf 0x2e4d598d659)) (.fork
      (.leaf 0x1d713d84edf) (.leaf 0x7061c0e4c3cd682a60930)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2f6cbd9) (.leaf 0x69f9a7440c4926)) (.leaf 0x1a61422502f)) (.fork (.fork
      (.leaf 0x10432a8ca49) (.leaf 0xbf19d7f75cdab16a757c259d965857495d040a4ee12a549be))
      (.leaf 0x1be3642d8ad))) (.fork (.fork (.fork (.leaf 0x97de5f5)
      (.leaf 0x64d17d15efd658572d5bf4e5d01f3d74e953238bd9)) (.leaf 0x1a8b539d46d)) (.fork (.fork
      (.leaf 0x178936c4d4d) (.leaf 0x18b862b98a4)) (.leaf 0x4c5930c4c08bc5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4bd92f4) (.leaf 0x74d9d3474c1d2e)) (.leaf 0xb95523d)) (.fork (.fork
      (.leaf 0x15cb2fccbdf) (.leaf 0x2a54a7729c80c1)) (.leaf 0x2fc775fdd73))) (.fork (.fork (.fork
      (.leaf 0x3b2c92d) (.leaf 0x8cf23148bb)) (.leaf 0x1c07598d5df)) (.fork (.leaf 0x19233d2cebf)
      (.leaf 0xbefae56b3b92393258b2e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3cbcf2b)
      (.leaf 0x64857bb5cbd3864e112ed)) (.leaf 0x53dd175)) (.fork (.fork (.leaf 0x1bb72b5ca9b)
      (.leaf 0x1d7e465c8cd22ec0c1)) (.leaf 0x1d796a95a1b))) (.fork (.fork (.fork (.leaf 0x1aa7)
      (.leaf 0xb962e565f895124304f72)) (.leaf 0x179958cd5c1)) (.fork (.fork (.leaf 0x28a737bcdc7)
      (.leaf 0x758174b57a4936)) (.leaf 0x485120a4800ff5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17aa5ea17a65e917a2) (.leaf 0xb98992a5f0965d4e293864e00eab37c0dec2f10b1c29c89b4))
      (.leaf 0x75fd319)) (.fork (.fork (.leaf 0xeb3352cd0f) (.leaf 0x15d1407ca9e))
      (.leaf 0x59914fc4e510c43d709bd))) (.fork (.fork (.fork (.leaf 0x18a724c491f)
      (.leaf 0x7551bec6a11214)) (.leaf 0x1bd95e85747)) (.fork (.leaf 0x11673ffcff5)
      (.leaf 0x4c211a040e0ed035a0a9824c00c3))))))

/-- A part of `db8_80`. -/
def db8_80_75 : Bank ℕ :=
  .fork db8_80_73 db8_80_74

/-- A part of `db8_80`. -/
def db8_80_76 : Bank ℕ :=
  .fork db8_80_72 db8_80_75

/-- A part of `db8_80`. -/
def db8_80_77 : Bank ℕ :=
  .fork db8_80_69 db8_80_76

/-- A part of `db8_80`. -/
def db8_80_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x49c125)
      (.leaf 0x13944310f5c37d0c8c2c909bc)) (.leaf 0x12d7401cffd)) (.fork (.fork
      (.leaf 0x192926dc91d) (.leaf 0xed423148bb050c125041c0c1)) (.leaf 0x1c175f85743))) (.fork
      (.fork (.fork (.leaf 0x5f4d7cf) (.leaf
      (words [0x463510d1129dca67, 0x8f663d4ce9537b4d, 0x17117a45b90df42f, 0xe598165e59615bc5,
      0x2e64b98ae5]))) (.leaf 0x2b6b4e0d379)) (.fork (.fork (.leaf 0xff53494d1b)
      (.leaf 0x12fe465901f3b18a912a38a7729288b9)) (.leaf 0x167054210d03da09c9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3d60f563d50f52) (.leaf 0x17e24908f72)) (.leaf 0x164b485517d)) (.fork
      (.fork (.leaf 0x1d2f2ba4aa5) (.leaf 0x11972a508bb050c0c1)) (.leaf 0x2439698da4b))) (.fork
      (.fork (.fork (.leaf 0x1bfd05140c3) (.leaf
      (words [0xa726e09b224788ea, 0x4c822fb8bda2f60b, 0x7c4de53718d5a354, 0xf3fcce8b37e0df63,
      0x18542ed02b4044ff, 0xb565157155c14bad, 0x64d57c75e8d79e5c, 0x28a2]))) (.leaf 0x17bf595d5c1))
      (.fork (.fork (.leaf 0x2a1537d4dcd) (.leaf 0x174c)) (.leaf 0x164858f96344044bda))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3130c4a3120c46) (.leaf 0x2a16a2b90cb32389be))
      (.leaf 0x1bc94225039)) (.fork (.fork (.leaf 0x10d92ce4a49)
      (.leaf 0xecb2aa4a8f23348bb05140c1)) (.leaf 0x1c0b64cd8ab))) (.fork (.fork (.fork
      (.leaf 0x28b2a2c28aea2b28aa) (.leaf 0x64ed5bb5179397407cf5f3238bd9)) (.leaf 0x1b8351ed471))
      (.fork (.fork (.leaf 0x17c737bcd51) (.leaf 0x62bd74157715da5759309459cd4b23b08cd))
      (.leaf 0x57915da574117a4048bdb)))) (.fork (.fork (.fork (.fork (.leaf 0x4c3d30d)
      (.leaf 0xa27a89ca26a896)) (.leaf 0x14554bb52d9)) (.fork (.fork (.leaf 0x16593214bd9)
      (.leaf 0x62791963db4a95)) (.leaf 0x2fcf9d7e74b))) (.fork (.fork (.fork (.leaf 0x3d8c9c1)
      (.leaf 0x3b7cd77)) (.leaf 0x1c1759f55df)) (.fork (.leaf 0x6954ec9) (.leaf 0xca43268bc5))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2928a48) (.leaf 0x15e05758bdd))
      (.leaf 0x5e8d021)) (.fork (.fork (.leaf 0x2cf127249ab)
      (.leaf 0xb959d465f097a25960ed424c492c23348c522ec0c1)) (.leaf 0x2a195f3d7a3))) (.fork (.fork
      (.fork (.leaf 0x1be26f81bde6f71bda) (.leaf 0xc8d320ca2b)) (.leaf 0x17bf53bd459)) (.fork
      (.fork (.leaf 0x14db374cd3d) (.leaf 0x14714c2d2d7404cfff)) (.leaf 0x62d174c4c511ac3b70aa9))))
      (.fork (.fork (.fork (.fork (.leaf 0x432d0c9)
      (.leaf 0xbf3ecfb5f897e15f15664598965657015104e2d3832f7cbd8)) (.leaf 0x1bc947c51a1)) (.fork
      (.fork (.leaf 0x4234c57) (.leaf 0x70650db40e4a99)) (.leaf 0x27376fddbcf))) (.fork (.fork
      (.fork (.leaf 0xb97c143) (.leaf
      (words [0xe72fb891e24708ec, 0xf483afceb53a54d, 0x2d90b43fccf4e3d3, 0x757154e74e591854,
      0x7e15f51664595964, 0xa87993564b5]))) (.leaf 0x1a11575d5d1)) (.fork (.fork
      (.leaf 0x14cd3cb4ea1) (.leaf 0xb3a)) (.leaf 0x43290c042d8ff5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x36f4dbb) (.leaf 0xc4ccb3b2cbc9d3)) (.leaf 0xa8b50df)) (.fork (.fork
      (.leaf 0x16632c9ca71) (.leaf 0x1c196edd8f062b18a64900f702744937248c8ea))
      (.leaf 0x2cdd64b5923))) (.fork (.fork (.fork (.leaf 0x576c0c3)
      (.leaf 0x1935517538245d4ebf3ad4ea93a54e832f10a2d270092324508c5)) (.leaf 0x28af53fd4cd))
      (.fork (.fork (.leaf 0x1bc336ccd6d)
      (.leaf 0x7065ab66ad14694c01246491124343790dc40c0ec83580b3b2aa0aa629c89d3))
      (.leaf 0x4d693504d18e95)))) (.fork (.fork (.fork (.fork (.leaf 0x14ee53b14ea53a14e6)
      (.leaf 0x58d14cc4d90f2c)) (.leaf 0x19214e052f5)) (.fork (.fork (.leaf 0x7074ca5)
      (.leaf 0x576d5d1)) (.leaf 0x56e94524ba901a3ac8919))) (.fork (.fork (.fork (.leaf 0x53e49b7)
      (.leaf 0x6984a8f249c8bb)) (.leaf 0x2fbf59cd663)) (.fork (.leaf 0x91e4f63)
      (.leaf 0x92324824d1cda8))))))

/-- A part of `db8_80`. -/
def db8_80_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493d) (.leaf 0x54490da3dc89d3))
      (.leaf 0x14f142ed009)) (.fork (.fork (.leaf 0x1bf526b4937)
      (.leaf 0x491ced425048cd230c8bb050c12504200c1)) (.leaf 0x28a55f1579d))) (.fork (.fork (.fork
      (.leaf 0x1a666991a626981a5e) (.leaf 0xb9994f54e450da3dc4f53)) (.leaf 0x165353ad44b)) (.fork
      (.fork (.leaf 0x4c34d6d) (.leaf 0x465d02e407ced43b2cca52a40937))
      (.leaf 0x51714524b5916e3a78a6d)))) (.fork (.fork (.fork (.fork (.leaf 0x40a5025)
      (.leaf 0x4e68df834f49ad)) (.leaf 0x189f465d18d)) (.fork (.fork (.leaf 0xd0f2e9cb9d)
      (.leaf 0xbf32fc6761dd657579ab146ad1992aa0a8e)) (.leaf 0x2fc36a95aa3))) (.fork (.fork (.fork
      (.leaf 0x9c7c127) (.leaf 0x12f73afcbef)) (.leaf 0x18a957655c5)) (.fork (.fork
      (.leaf 0x10db3dcce83) (.leaf 0x15d5)) (.leaf 0xadcaa0aa2890bd32089b2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x351cd41) (.leaf 0x59c12e13508a72)) (.leaf 0xa25d0b3)) (.fork
      (.fork (.leaf 0x14e72c4ca67)
      (.leaf 0x6ac5aa969858a25305469518130449011f0407cf703444bd5274498124b48ea))
      (.leaf 0x288f645d903))) (.fork (.fork (.fork (.leaf 0xb976e59) (.leaf 0x407cc8e2f64ba6))
      (.leaf 0x1d5b539d47b)) (.fork (.fork (.leaf 0x193337e4d5b) (.leaf 0x1a12))
      (.leaf 0x1d506fa1a804840c71)))) (.fork (.fork (.fork (.fork (.leaf 0x4e4538b)
      (.leaf 0x5ef90b6356c9ad)) (.leaf 0x165d4e352e3)) (.fork (.fork (.leaf 0x19353234bed)
      (.leaf 0x40a4a95)) (.leaf 0x3131b3eeced))) (.fork (.fork (.fork (.leaf 0x4c5c93f)
      (.leaf 0xdba36c0da628d88ce)) (.leaf 0x28c759f5637)) (.fork (.leaf 0x1bf53d3ced5)
      (.leaf 0x194864f92f5355091c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ba8ae8)
      (.leaf 0x1a546928ecb)) (.leaf 0x646d02b)) (.fork (.fork (.leaf 0xde32c4ca37) (.leaf
      (words [0x2c24a88bb049c0c1, 0x8a9f2a3ca4924dc9, 0xb34d792cbcaa82a9, 0x259613124c00eda3,
      0xbfa6e0daa565197c, 0x1d2f7065]))) (.leaf 0x1a1b62cd89f))) (.fork (.fork (.fork
      (.leaf 0x757dd59) (.leaf 0x2cdd5960c8d2f64b13)) (.leaf 0x1923539d463)) (.fork (.fork
      (.leaf 0x1653378cd43) (.leaf 0xbe8)) (.leaf 0x193e5f592363d98b31)))) (.fork (.fork (.fork
      (.fork (.leaf 0x47dd1f1) (.leaf 0x5ed17b25ec17ae)) (.leaf 0x275f491d1f7)) (.fork (.fork
      (.leaf 0x14592fa4bd5) (.leaf 0x59e166e3500a70)) (.leaf 0x272d7555d37))) (.fork (.fork (.fork
      (.leaf 0xc7126848c5) (.leaf 0x191c64699126441463401cbed2f3891d)) (.leaf 0x1ab159e55cf))
      (.fork (.leaf 0x172d3af4eb3) (.leaf 0x1c046fe9bf0468ca98))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3afcebd) (.leaf 0x48f123a3804d25271c8cf)) (.leaf 0x130b468d167)) (.fork
      (.fork (.leaf 0x6454b09) (.leaf 0x2e64b98ae5e761dbf06ac5663578d5d546b5197437d0132aa0a8e))
      (.leaf 0x1c0f6a95a13))) (.fork (.fork (.fork (.leaf 0x63c4109)
      (.leaf 0x59915bc518d39a45fcf603d78ebf3a54e8b2fb8bc429a89c026f48c5)) (.leaf 0x2e61544d4f1))
      (.fork (.fork (.leaf 0x1d7f382cd77) (.leaf 0xd46)) (.leaf 0x9cba5c69178f4d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x590d63f) (.leaf 0x59d966b53c50113ffcf4f3460ca52f7ca48))
      (.leaf 0x703530b)) (.fork (.fork (.leaf 0x2cdb320cc79) (.leaf 0x5745302465d01f2a3c936))
      (.leaf 0x163253293623ca898b))) (.fork (.fork (.fork (.leaf 0x173d24b4919)
      (.leaf 0x275297d93504d39247437cf683d98dbc36c8ca7)) (.leaf 0x1a4b5dfd73d)) (.fork
      (.leaf 0x2ce73d7cf4b) (.leaf 0x2fccbf0939737e09c0))))))

/-- A part of `db8_80`. -/
def db8_80_80 : Bank ℕ :=
  .fork db8_80_78 db8_80_79

/-- A part of `db8_80`. -/
def db8_80_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d) (.leaf 0x15ce4bf902e3b1892d))
      (.leaf 0x144b404d009)) (.fork (.fork (.leaf 0x1a612604927) (.leaf 0x1be86a009a123b48c5))
      (.leaf 0x1d795f6574d))) (.fork (.fork (.fork (.leaf 0x19266491922648191e)
      (.leaf 0x17c9596d5c1430501f4044c822f68bd826c8143)) (.leaf 0xb97d38d)) (.fork (.fork
      (.leaf 0x10db382cd1b) (.leaf 0x101f3b500c1)) (.leaf 0xd563530d243440a35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3db4f69) (.leaf 0x17d3539d4582fccbdf)) (.leaf 0x167f491d17f)) (.fork
      (.fork (.leaf 0x27592ce4ae9) (.leaf 0xbf32fc6761dc0d6ac5239465d0df3258b2e2a38143))
      (.leaf 0x27596ac5a61))) (.fork (.fork (.fork (.leaf 0x1d6f)
      (.leaf 0x59915c5518d4504e592f745fd01f3d78ebf3ad4df827009be26dc91e)) (.leaf 0x17d1598d5bd))
      (.fork (.fork (.leaf 0xffd3a54e81) (.leaf 0xd6c)) (.leaf 0x1d507519d3c410c93c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3298ca43288ca0) (.leaf 0x7591d5a46acaa4))
      (.leaf 0x1d794345045)) (.fork (.fork (.leaf 0x4da4af7) (.leaf 0x13022a7c936))
      (.leaf 0x1d6164b58b3))) (.fork (.fork (.fork (.leaf 0xade6b73) (.leaf 0x14fd4314f5d))
      (.leaf 0x1bfd53d5473)) (.fork (.fork (.leaf 0x190f373cd57) (.leaf 0x684574d35b8aa92a9092a))
      (.leaf 0x74c1bc869811f04220c51)))) (.fork (.fork (.fork (.fork (.leaf 0x4dc93704db936c)
      (.leaf 0x17d856f4f703da4eab29c8919)) (.leaf 0x14f14e2d2d9)) (.fork (.fork
      (.leaf 0x17bb31ecbe5) (.leaf 0x5d0930a4688ed22a70a95)) (.leaf 0x2e5ba88ea0f))) (.fork (.fork
      (.fork (.leaf 0x11a324cc8ed) (.leaf 0x1bca69851f23158c542a3ca4b)) (.leaf 0x1d7f59e55e7))
      (.fork (.leaf 0x1aa53d9cecd) (.leaf 0x124248e116534908ec)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2a54a8f) (.leaf 0x7019a9e4318c8d)) (.leaf 0x18a740ed029)) (.fork
      (.fork (.leaf 0xc832c6ca2b) (.leaf 0x9d49bcc3b48ecb2aa4a992a3c94124cc8cd22ec143041c0c1))
      (.leaf 0x2cfb5f8d7bb))) (.fork (.fork (.fork (.leaf 0x702dc07)
      (.leaf 0x2b69a27192164699145945644572d20045f50b3)) (.leaf 0x18b351ed45d)) (.fork (.fork
      (.leaf 0x150337e4d3b) (.leaf 0x14694b5901f)) (.leaf 0x19225ee93823d28b13)))) (.fork (.fork
      (.fork (.fork (.leaf 0x45f917c45e9178) (.leaf 0x543150a5421504)) (.leaf 0x1d7f490d1ab))
      (.fork (.fork (.leaf 0x48f4c9b) (.leaf 0x62955cf51b50312f68bd824b4920))
      (.leaf 0x2e597035c01))) (.fork (.fork (.fork (.leaf 0xb2526f48b9) (.leaf
      (words [0xe52f109c026f8923, 0x10073ff4f5e37b8d, 0xb6517d43010bd42d, 0x94e593904e293824,
      0x72d572d4eb517544, 0xb935]))) (.leaf 0x1a9559655d5)) (.fork (.fork (.leaf 0x15bb3accea9)
      (.leaf 0xa71)) (.leaf 0x17d25f217be4614be8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37e8df837d8df4) (.leaf 0x167859c166e3508d40)) (.leaf 0x2e5b434d0c1)) (.fork (.fork
      (.leaf 0x5edcb11) (.leaf
      (words [0x3e24b092a22ec0c1, 0xa8f2924a3425009, 0xce8b302aa0aa62a5, 0x63b70eda3b18d792,
      0x3124bf919745f4f6, 0x7065aa54c51]))) (.leaf 0x1bb36945a13))) (.fork (.fork (.fork
      (.leaf 0x1749) (.leaf 0x166453c5463512d39a45fd0ca3d80f5e3afce953a2cbee2f109c227008c5))
      (.leaf 0x2cf354254e7)) (.fork (.fork (.leaf 0x1d3736f4d77) (.leaf 0x51c9173))
      (.leaf 0x6981a566930ecd2a38926)))) (.fork (.fork (.fork (.fork (.leaf 0x57555cf)
      (.leaf 0x4b5cfff3aacea13518d443464d11)) (.leaf 0x1a954e35301)) (.fork (.fork
      (.leaf 0x75fcca1) (.leaf 0x2aa4937)) (.leaf 0x57394664bf902e3b1892d))) (.fork (.fork (.fork
      (.leaf 0x578493b) (.leaf
      (words [0x392924983248c8bb, 0x9020315cbe82f98b, 0x98194d62cd73c4d7, 0x674d1d2e6f3dbc86,
      0x9d7a75]))) (.leaf 0x18f95e4572d)) (.fork (.leaf 0x289d3d3cf2f)
      (.leaf 0xb3e2cee4e0cde02c409a8))))))

/-- A part of `db8_80`. -/
def db8_80_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b3) (.leaf 0x5e4935a47c8aeb))
      (.leaf 0x165d42f5013)) (.fork (.fork (.leaf 0x1d6726dc941)
      (.leaf 0x6e15a1b684d8b662c12fe3b18d692a3c94124c8927233c8c3)) (.leaf 0x2a055efd7a3))) (.fork
      (.fork (.fork (.leaf 0x6a65a97) (.leaf 0xb9517c9517545937b4c8d2f64bc42e98143))
      (.leaf 0x174d51f5455)) (.fork (.fork (.leaf 0x4e1cde5) (.leaf 0x465d01f3b78ed4))
      (.leaf 0x62797364bf91963b18a95)))) (.fork (.fork (.fork (.fork (.leaf 0x42d50b1) (.leaf
      (words [0xa62c709be26f09b4, 0xde53234bd82f10b, 0xd3ce8337e8df837b, 0x42f90b7407cf533,
      0x4eb4e3538143150c, 0xd59235f157bf594d, 0xb95acdd64]))) (.leaf 0x1a4f477d199)) (.fork (.fork
      (.leaf 0xeb52f94ba9) (.leaf 0x7035bf06ac5a1b53991ab35e4aa82a38143)) (.leaf 0x1d7f7075b83)))
      (.fork (.fork (.fork (.leaf 0x2a0b050c125) (.leaf 0x1633570501f4044bda))
      (.leaf 0x192d59655c5)) (.fork (.fork (.leaf 0x12eb3acce95) (.leaf 0x1c1d))
      (.leaf 0x26f89b426a88eb23108ba))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35b4d69)
      (.leaf 0xae3937b)) (.leaf 0xa7fd0b3)) (.fork (.fork (.leaf 0x15d12a44a73)
      (.leaf 0x594d5d94e193844c251a142c4ff5)) (.leaf 0x2a21650590f))) (.fork (.fork (.fork
      (.leaf 0x1479) (.leaf 0xa25c9ad)) (.leaf 0x1d6553c5481)) (.fork (.fork (.leaf 0x1a8f3794d63)
      (.leaf 0x14724c35173)) (.leaf 0x1d727029aa24328c8d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x518d45f) (.leaf 0x28a137bcdc6)) (.leaf 0x17a54db52eb)) (.fork (.fork
      (.leaf 0x6ad4ca7) (.leaf 0x313175fd948574530540bd01f3dc8ecb3594a8e24a4926))
      (.leaf 0xd4234e0d1a34408cd))) (.fork (.fork (.fork (.leaf 0x5194929)
      (.leaf 0x490ce0b274c8cd)) (.leaf 0x2cdd5975653)) (.fork (.leaf 0x1c173dcced7)
      (.leaf 0x7061c0e4c2cd682a60930)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f44bcf) (.leaf 0x17ae5e910212f88912)) (.leaf 0x1a1140e502f)) (.fork (.fork
      (.leaf 0x102f2a3ca49) (.leaf 0x1bce6f31bc62a6498324cc8bb)) (.leaf 0x1bb7639d8ab))) (.fork
      (.fork (.fork (.leaf 0x923e48d) (.leaf 0x17cc5f157bf4e0901f3d28e953234be32f64bc4))
      (.leaf 0x1a6f533d46b)) (.fork (.fork (.leaf 0x174535b4d51) (.leaf 0xa6b))
      (.leaf 0x35d8d6c3588b9f)))) (.fork (.fork (.fork (.fork (.leaf 0x491d243)
      (.leaf 0x6a39a8c6a29a86)) (.leaf 0xb3cd23d)) (.fork (.fork (.leaf 0x15bb2f8cbd9)
      (.leaf 0x59bcf723db0f6a3da0a72)) (.leaf 0x2e67761dd69))) (.fork (.fork (.fork
      (.leaf 0xe0127248cf) (.leaf 0x15c0407cd3d)) (.leaf 0x1c0b598d5db)) (.fork
      (.leaf 0x18a93b44ebd) (.leaf 0x2b80addab6c483cb0a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b7cedd) (.leaf 0x5f397c45ee8be4)) (.leaf 0x53b5175)) (.fork (.fork
      (.leaf 0x1ab12ce4a8f) (.leaf 0xbf32fc6761dab1465d0df2a38a4b28ac143)) (.leaf 0x1d4f69fda1b)))
      (.fork (.fork (.fork (.leaf 0x69d4125) (.leaf 0x5f217c65f117c2)) (.leaf 0x179958e55bd))
      (.fork (.fork (.leaf 0x289d379cdc7) (.leaf 0x1d65)) (.leaf 0xf3e3cd0f2a3a0cba6)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d4574b) (.leaf
      (words [0xc42e98b1c292ca2a, 0xd3831e0be32f7cb, 0xd30eab3a0cdee37b, 0xa42f50ba42c10113,
      0x4eb51513904e3538, 0xd966b594d5c153c5, 0x2e4f648d7bf59]))) (.leaf 0x75f5317)) (.fork (.fork
      (.leaf 0xe8d3494d11) (.leaf 0x62cd65957a55cb46b4bf32a90aa2))
      (.leaf 0x59814f84e410c03d609b5))) (.fork (.fork (.fork (.leaf 0x189f249c91d)
      (.leaf 0x3b2ca3724d88c522ec0c1)) (.leaf 0x1ab35f8d739)) (.fork (.leaf 0x2fc33db4f61)
      (.leaf 0x130046610303b20d602a40928))))))

/-- A part of `db8_80`. -/
def db8_80_83 : Bank ℕ :=
  .fork db8_80_81 db8_80_82

/-- A part of `db8_80`. -/
def db8_80_84 : Bank ℕ :=
  .fork db8_80_80 db8_80_83

/-- A part of `db8_80`. -/
def db8_80_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x233c8cd) (.leaf 0x15ba4ba901a3ac8915))
      (.leaf 0x13154114fff)) (.fork (.fork (.leaf 0x1949274491d)
      (.leaf 0x1b8362d98b0576130a4c20ed535a8a99250493123a80c1)) (.leaf 0x1d375e5d751))) (.fork
      (.fork (.fork (.leaf 0x62ad8a9) (.leaf
      (words [0x1b29c8a7029a09b5, 0x4c792f68bd82e98b, 0x39d17f3a54d38321, 0x159915c153e14f65,
      0x7cf5f257c25ef567, 0x7ae56b3c193564a9, 0xb9]))) (.leaf 0xb3f5387)) (.fork (.fork
      (.leaf 0x104535d4d1b) (.leaf 0x1c194c150db407cecb3594a9f24dc0c1)) (.leaf 0x247091223a88bb))))
      (.fork (.fork (.fork (.fork (.leaf 0x3d84f5d) (.leaf 0x165253a938242c8f4a26b09aa))
      (.leaf 0x597d17f)) (.fork (.fork (.leaf 0x24392ba4ad5)
      (.leaf 0xbf32fc67035ab145f4d792a38143)) (.leaf 0x25a3698da59))) (.fork (.fork (.fork
      (.leaf 0x7494107) (.leaf 0x64157d25e7572d518d17337e0dc72700923)) (.leaf 0x17c359655c1))
      (.fork (.fork (.leaf 0x2b8337e4ddb) (.leaf 0xa9e)) (.leaf 0x645190a6401029))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3210c82) (.leaf 0x1662596117d)) (.leaf 0x1c11434503b)) (.fork
      (.fork (.leaf 0x4854b0b) (.leaf
      (words [0x73274c94105140c1, 0xd6f351cb392a44a, 0x36101f3da0ed53b2, 0x48e1237466117d4,
      0x4695181300490924, 0xc17c3542547b51dd, 0x7605bf26fb98b662, 0xb992e5eb3eecf0])))
      (.leaf 0x1d3163e58b3))) (.fork (.fork (.fork (.leaf 0x2a1aa862a16a852a12)
      (.leaf 0x17c45ee93972f8cbc5)) (.leaf 0x1bf7539d473)) (.fork (.fork (.leaf 0x18ad35b4d5b)
      (.leaf 0x6a91a11466492a)) (.leaf 0x62c98a8627918c4090bed)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4d4534f) (.leaf 0xb3facfcb3eacf8)) (.leaf 0x14df4ddd2d7)) (.fork (.fork
      (.leaf 0x167d3294bdf) (.leaf
      (words [0x572f60a9529c0923, 0x10103790d643580d, 0x1793904e1919645e, 0x764b589e596d5cf5,
      0x1a9]))) (.leaf 0x2e5ba2ee8a7))) (.fork (.fork (.fork (.leaf 0x42fc9b7) (.leaf 0x3b2cd63))
      (.leaf 0x1d73598d5e7)) (.fork (.leaf 0x1a8d3d3cecb) (.leaf 0x3dc8f683a5cd10)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0x1d2e6f18c55))
      (.leaf 0x17c742fd01f)) (.fork (.fork (.leaf 0xbcf299ca2b) (.leaf
      (words [0x2623348c522ec0c1, 0x51f647d0edf24c49, 0xac5a926985a1b4c3, 0xaa85a75f9c91d466,
      0xb376a2]))) (.leaf 0x2ce75f457b7))) (.fork (.fork (.fork (.leaf 0x6fddbf3) (.leaf
      (words [0xd52e98b1c2c489bc, 0xdf437b0d113208b, 0x7cf623a84e9537e, 0xa43210be42e90b04,
      0x39a4e6138e4e310c, 0xd965053f54f55165, 0x64d192d5f317c25e, 0x56b952ce7b3768a2, 0x2e])))
      (.leaf 0x17cf53fd455)) (.fork (.fork (.leaf 0x14ef3794d3b) (.leaf 0x4c38ed5))
      (.leaf 0x19005e60af7)))) (.fork (.fork (.fork (.fork (.leaf 0x437d0db)
      (.leaf 0x5189460517945c)) (.leaf 0x1c17491d1a3)) (.fork (.fork (.leaf 0x45f4bdd)
      (.leaf 0x1a1b629189f57815cf57215c235bcbdf)) (.leaf 0x2b7b701dbed))) (.fork (.fork (.fork
      (.leaf 0xa9124a48bb) (.leaf 0x166445f8df9)) (.leaf 0x1a7558f55cf)) (.fork (.fork
      (.leaf 0x14f13d5ce9f) (.leaf 0x10d9)) (.leaf 0x5989658593917d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3798de43788de0) (.leaf 0x544950834e0a68)) (.leaf 0xae550df)) (.fork
      (.fork (.leaf 0x5ceca95) (.leaf
      (words [0x9f24f4937249c0c1, 0x4d6d3594d192a90a, 0x5f50303d30ec835d, 0x765198f04c011ab4,
      0xbf19d7f6fb9bb]))) (.leaf 0x2e5f6525931))) (.fork (.fork (.fork (.leaf 0x5964143)
      (.leaf 0x518d1732fb8145)) (.leaf 0x2b7553d54e1)) (.fork (.fork (.leaf 0x1c0937e4d6d)
      (.leaf 0x1ab36a955d851c930a4c2102f3b48ed03584a9e2a70a7024d8934))
      (.leaf 0x17905e1977c3acc912)))) (.fork (.fork (.fork (.fork (.leaf 0x15c056f95bc56e95b8)
      (.leaf 0xb3768a8a29193064a9928648d4eb53414cc51710bb40a50073210bcf26e09b4))
      (.leaf 0x1a4b4d15305)) (.fork (.fork (.leaf 0x74d4c57)
      (.leaf 0xbf32fc6761dc1962b95df57455cb45f50df35e4bf32a7ca71292c0c1))
      (.leaf 0x571945e4bd90263af8923))) (.fork (.fork (.fork (.leaf 0x5724923)
      (.leaf 0x684d5e657812fe40c4ec62aa4a8f2920927)) (.leaf 0x2fcd59e5663)) (.fork
      (.leaf 0x97d4f77) (.leaf 0x28c4a2e93633718af6))))))

/-- A part of `db8_80`. -/
def db8_80_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0x189e4bf91963b18a91)) (.leaf 0x15e3410d011)) (.fork (.fork (.leaf 0x1c0d271c937)
      (.leaf 0x31317065a134918b31292c92923348bb)) (.leaf 0x28c35f85799))) (.fork (.fork (.fork
      (.leaf 0x6a15a81) (.leaf 0xb962cf0598d2373d98c982cbca49)) (.leaf 0x166553f5449)) (.fork
      (.fork (.leaf 0x4d7cdbd) (.leaf 0x7591bfc6a510bc)) (.leaf 0x15c256e0a75)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4111042) (.leaf 0x596d38d4b850c042f9011)) (.leaf 0x64cd18f)) (.fork
      (.fork (.leaf 0xdf7323cb9f)
      (.leaf 0xc4cdd7c75e97d84c5123c48e11ad4344f683b70aa82a98a69250093e24508b9))
      (.leaf 0x1d636fedb83))) (.fork (.fork (.fork (.leaf 0xa214125) (.leaf 0x2fc259950cb3da4f5f))
      (.leaf 0x1913590d5cb)) (.fork (.fork (.leaf 0x11a13b44e8b) (.leaf 0x1313))
      (.leaf 0xadeaa12a2a90c9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x356cd57)
      (.leaf 0x6a91303)) (.leaf 0xa2a50bf)) (.fork (.fork (.leaf 0x15092cc4a69)
      (.leaf 0x4c5ca9f2a3c92c23348bb041c0c1)) (.leaf 0x29ff649d90f))) (.fork (.fork (.fork
      (.leaf 0x2fcebf32fcabf22fc6) (.leaf 0x91c24488ea)) (.leaf 0x1d5b539d481)) (.fork (.fork
      (.leaf 0x1a4b369cd65) (.leaf 0x5d2d741)) (.leaf 0x1d626fe9a9242e8c83)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e6d397) (.leaf 0x28a4a28a8a064557c95cbd5bd4bdd2eb40a50113ffcdf12f68bc4))
      (.leaf 0x172f4bdd2ed)) (.fork (.fork (.leaf 0x699cc55) (.leaf 0x706cd6d2a60930))
      (.leaf 0xa7629b08b9))) (.fork (.fork (.fork (.leaf 0x4e649c3) (.leaf 0xc563130c42))
      (.leaf 0x2a2559d5643)) (.fork (.leaf 0x1c0d3d9ced7) (.leaf 0x6ac9aa84c04d602a40928))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cc4b2f) (.leaf 0x27429768f61))
      (.leaf 0x1933432d029)) (.fork (.fork (.leaf 0x3b54a9d) (.leaf 0x193a5f489c1))
      (.leaf 0x1a9364ad89f))) (.fork (.fork (.fork (.leaf 0x1d7c75e9d7875d9d74) (.leaf
      (words [0x73a54de52f64bc4, 0xd45d4e11382407d0, 0x98d5cb56e94fd53a, 0x4a7fa89ca2597cc5,
      0xadb2a0]))) (.leaf 0x192f53c5463)) (.fork (.fork (.leaf 0x166337ecd41) (.leaf 0x15bf))
      (.leaf 0x93c24c892823b08c5)))) (.fork (.fork (.fork (.fork (.leaf 0x4855211)
      (.leaf 0x64219066411902)) (.leaf 0xa83d20b)) (.fork (.fork (.leaf 0x14eb31ecbd1)
      (.leaf 0x65052413ff0a982a540c1)) (.leaf 0x2b8175c5d53))) (.fork (.fork (.fork
      (.leaf 0xd5f249c8cd) (.leaf
      (words [0xac26a891c24508eb, 0x4e9537b8d5b2f6c9, 0x3210293d60f4a3ad, 0x44e1d382463517d4,
      0x6655715463515539, 0x7993b648d7bb5cb5, 0xbf22e62b9]))) (.leaf 0x1bfd59655d9)) (.fork
      (.leaf 0x17a33ce4eb5) (.leaf 0x1d7275a1d5e46b4aa8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b54ed1) (.leaf 0x45f9174)) (.leaf 0x146f4685173)) (.fork (.fork
      (.leaf 0x1a4f2b5ca91) (.leaf 0x75f917d29248cd22ec0c1)) (.leaf 0x1c176ac5a13))) (.fork (.fork
      (.fork (.leaf 0x1937) (.leaf
      (words [0xee2f68bd82f4091e, 0xd011401cde53544b, 0x7054eb515d44b40a, 0xe648d7995cb56515,
      0x2b6ca8129f]))) (.leaf 0x173957455bd)) (.fork (.fork (.leaf 0x8654de5) (.leaf 0x15cb))
      (.leaf 0x2c28b002bd8a49)))) (.fork (.fork (.fork (.fork (.leaf 0x5995663)
      (.leaf 0xbf32fc643690c53d8cca5)) (.leaf 0x1d294d45315)) (.fork (.fork (.leaf 0x2e4f323cc85)
      (.leaf 0x15d14c0901f)) (.leaf 0x59494ea4e090b23d289ab))) (.fork (.fork (.fork
      (.leaf 0x179d2634915) (.leaf 0x1aa948f1199271c929)) (.leaf 0x1a9f5f3d739)) (.fork
      (.leaf 0x2e593da4f55) (.leaf 0x2920a3428a88b8))))))

/-- A part of `db8_80`. -/
def db8_80_87 : Bank ℕ :=
  .fork db8_80_85 db8_80_86

/-- A part of `db8_80`. -/
def db8_80_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930)
      (.leaf 0x16504e010b03d209af)) (.leaf 0x14e742d5007)) (.fork (.fork (.leaf 0x1ab12744927)
      (.leaf 0x23148bb050c125041c0c1)) (.leaf 0x28975efd799))) (.fork (.fork (.fork
      (.leaf 0x193a64e193664d1932) (.leaf 0x517116e404d0093a54a67)) (.leaf 0xbf3539b)) (.fork
      (.fork (.leaf 0x11ab35ccd23) (.leaf 0x1c0c4bfcecb)) (.leaf 0x10284078a4b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4021006) (.leaf 0x5f4cd513234bde2f10ba6)) (.leaf 0x179d47f5185))
      (.fork (.fork (.leaf 0x2ce72c9cb13) (.leaf
      (words [0x633260b302aa0a95, 0xd0df42d8ff535e4d, 0x74147d4c65237465, 0x1686d67157815d25,
      0xd8775e5c0d6fc1ab, 0x32fc6b992e62b979, 0xbf]))) (.leaf 0x2cf56ab5a8f))) (.fork (.fork (.fork
      (.leaf 0x968c109) (.leaf 0x3d7cbd82f10ba6)) (.leaf 0x17d959c55bd)) (.fork (.fork
      (.leaf 0x10453b74e83) (.leaf 0x1c1b)) (.leaf 0xadaaa02a2690b331e89aa))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3490d22) (.leaf 0x2e54b3b123b)) (.leaf 0x9c95089)) (.fork
      (.fork (.leaf 0x146d2a54a6d) (.leaf 0x648189f59615e757655cb53c119945f4bec2a389ac))
      (.leaf 0x1d7764fd8b3))) (.fork (.fork (.fork (.leaf 0x2cfeb3f2cfab3e2cf6)
      (.leaf 0x17985cbd45d407d0093af4be52f64bc5)) (.leaf 0x1c19544d46f)) (.fork (.fork
      (.leaf 0x1923378cd57) (.leaf 0x1a11465c93624d0927)) (.leaf 0x1d3a6f49a6a47e8c5b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e0d381) (.leaf 0xf543d489b7)) (.leaf 0x15d14c052e3)) (.fork
      (.fork (.leaf 0x62b4bf3) (.leaf 0x18b25d2931246a8eda2aa0aa6)) (.leaf 0x2fcfae5eb83))) (.fork
      (.fork (.fork (.leaf 0x1237271c8eb) (.leaf 0x6954eca)) (.leaf 0x28975945635)) (.fork
      (.leaf 0x6f0ced5) (.leaf 0x167859b92e13500a70)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2aa0aa62a90aa2) (.leaf 0x58816163aa4a72)) (.leaf 0x641d02b)) (.fork (.fork
      (.leaf 0xd612a44a37) (.leaf 0x94024d892c)) (.leaf 0x2e635f8d7c5))) (.fork (.fork (.fork
      (.leaf 0x74a5d27) (.leaf 0x17c33234bd92f1cba9)) (.leaf 0x19155385461)) (.fork (.fork
      (.leaf 0x15df35bcd47) (.leaf 0x102b)) (.leaf 0x19345f313943d70b25)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4661196) (.leaf 0x593164a5919644)) (.leaf 0x25f7491d1ed)) (.fork (.fork
      (.leaf 0x12f72fbcbc7) (.leaf 0x18a4465d1732a540c1)) (.leaf 0x2fc97065c05))) (.fork (.fork
      (.fork (.leaf 0xbe3244c8c3) (.leaf
      (words [0xd02f389ac26a0914, 0xd021401cc782f90b, 0x18d45548f518d42c, 0x95cb5651591d5c55,
      0x91c646991264417d, 0x2a22a87193f648d]))) (.leaf 0x1a9d598d5d5)) (.fork (.fork
      (.leaf 0x165b3d4cea9) (.leaf 0x1a1a)) (.leaf 0x1a9e6a51a8a465ca90))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a30e8a) (.leaf 0x16703508a72)) (.leaf 0x2fc943650c5)) (.fork (.fork
      (.leaf 0x629ca9f) (.leaf 0xbf32fc6b3c1d877065c117015bf248dd0df4344c982cc0a9a))
      (.leaf 0x1bf76a1da13))) (.fork (.fork (.fork (.leaf 0x5f0c143)
      (.leaf 0x64a97c259755124e4538e4e31167437ce8b37c0d3829c88ea)) (.leaf 0x2cfb544d4eb)) (.fork
      (.fork (.leaf 0x1d7137e4d77) (.leaf 0x117c)) (.leaf 0x74d1d2a7480edb2a9893e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15e857995e457895e0) (.leaf
      (words [0x7229c0a67292c9a8, 0xc782f68bd82c6ca, 0xd24e95378cd56351, 0xe43010be407d0113,
      0x2f748e917f45c116, 0x7945c515139a4e61, 0x57054ff53c54eb51, 0x3564b17c45efd5c5,
      0xb3f2cf5b3c19]))) (.leaf 0x6aad305)) (.fork (.fork (.leaf 0x25f7329cc4d)
      (.leaf 0x5745302465d01f2a44927)) (.leaf 0x578947a4c490423b6893b))) (.fork (.fork (.fork
      (.leaf 0x59649b9) (.leaf 0x1c1e70712424368e0b35b8d6c329c93624d092923340c1))
      (.leaf 0x19155ebd72f)) (.fork (.leaf 0x2a053d3cf39) (.leaf 0xb98ae584e34dec2c709b4))))))

/-- A part of `db8_80`. -/
def db8_80_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bf) (.leaf 0x64f92363d98b31))
      (.leaf 0x173540bd01f)) (.fork (.fork (.leaf 0x2439260496d) (.leaf 0x1d6b))
      (.leaf 0x2a0f5f257a3))) (.fork (.fork (.fork (.leaf 0x6acdab1)
      (.leaf 0x2e545f24ded3234bd92f10ba6)) (.leaf 0x17a3535d459)) (.fork (.fork
      (.leaf 0x1463356cd3d) (.leaf 0x57695d045e90122f78bdc)) (.leaf 0x62a17404c211a03b40a9f))))
      (.fork (.fork (.fork (.fork (.leaf 0x43050bd) (.leaf 0x1671433cd383468d10))
      (.leaf 0x1aa548f5197)) (.fork (.fork (.leaf 0xf5d3234ba7) (.leaf 0x7035a1b2a540c1))
      (.leaf 0x24316f05bb7))) (.fork (.fork (.fork (.leaf 0x2b7f) (.leaf
      (words [0x9627189ad247891c, 0xf663a54e8b3440c, 0x90d0d243410113da, 0x965219355f6166b5,
      0x2e56a87a8a]))) (.leaf 0x193b598d5c5)) (.fork (.fork (.leaf 0x138b3d4ce95) (.leaf 0x1247))
      (.leaf 0xf5e3d50f4a3a2cba8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35dcd75)
      (.leaf 0x43790d4)) (.leaf 0xa84d0c7)) (.fork (.fork (.leaf 0x15e12a94a77)
      (.leaf 0x11972a5092c23348bb041c0c1)) (.leaf 0x2b7364c5915))) (.fork (.fork (.fork
      (.leaf 0x53cc143) (.leaf 0x19345f314fd43290c83d88f603d70e83)) (.leaf 0x2463539d4b1)) (.fork
      (.fork (.leaf 0x1aa337e4d63) (.leaf 0x1c195ce130040c4ec8329493d))
      (.leaf 0x7609c1a6ac92424368ca7)))) (.fork (.fork (.fork (.fork (.leaf 0x520547d)
      (.leaf 0x2cdda29a8a2a2828965f157bf4084def379cdc7)) (.leaf 0x5f552eb)) (.fork (.fork
      (.leaf 0x7034c99) (.leaf 0x62e55d1407c926)) (.leaf 0x117e45d08ed))) (.fork (.fork (.fork
      (.leaf 0x52ac96f) (.leaf 0x7065ab66ad1a1343790dc3b2ce0b2924a35)) (.leaf 0x2e5959bd659))
      (.fork (.leaf 0x1d7f3ddcedb) (.leaf 0x7611d7a4c4cd762a9893e)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f94be3) (.leaf 0x27249c6908d)) (.leaf 0x1aa5434d02f)) (.fork (.fork
      (.leaf 0x108b2baca4b)
      (.leaf 0x7605d646acdaa9686d75057995e04c012fe465cec83b18d562aa4a8f249c922))
      (.leaf 0x1be764558ad))) (.fork (.fork (.fork (.leaf 0x274a9d227469d12742)
      (.leaf 0x14eb51894544b60f5d3afce972fb8bd5)) (.leaf 0x1a9353c546b)) (.fork (.fork
      (.leaf 0x1799371cd51) (.leaf
      (words [0x8e292893a24700c3, 0x50d535b8aa92a6ca, 0x7815d65191316466, 0x76ab58b062995e65,
      0xb969d797595c1]))) (.leaf 0x148051d946c45d0bcf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c0d301) (.leaf 0x75f1d7a75e1d76)) (.leaf 0xbf0d23d)) (.fork (.fork
      (.leaf 0x5784bdf) (.leaf 0x16592a540c1)) (.leaf 0x313175fdd79))) (.fork (.fork (.fork
      (.leaf 0x3b7c941) (.leaf 0xecb2a40a8e)) (.leaf 0x1c1159c55db)) (.fork (.leaf 0x19413da4ebf)
      (.leaf 0xbefae56b3b923d3258b2e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3d10f423d00f3e) (.leaf 0x1669)) (.leaf 0x1515491d173)) (.fork (.fork
      (.leaf 0x1bcb2baca9b) (.leaf 0x75f88cd22ec0c1)) (.leaf 0x1d7d6a95a1d))) (.fork (.fork (.fork
      (.leaf 0x1bbd04240c1) (.leaf
      (words [0xd82f409b726d091e, 0x4d513210bee2f68b, 0x450073ad4e95379, 0xe4b8d20042ed02b4,
      0x5c153ad458514138, 0x8d7995cb565d5945, 0x2cdda8329fe64]))) (.leaf 0x17a3590d5bb)) (.fork
      (.fork (.leaf 0x28a937c4dc9) (.leaf 0x174b577c936)) (.leaf 0x13764db13623ffcbc4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17c85f197c45f097c0) (.leaf 0x2e62b96138e4e30dec2c709b4))
      (.leaf 0x289f4e1d369)) (.fork (.fork (.leaf 0xf2b370cd0f)
      (.leaf 0x1ab36a95940465cf68357ca92250092a24788b9)) (.leaf 0x59994fe4e590c63d789bf))) (.fork
      (.fork (.fork (.leaf 0x18b1250491f) (.leaf 0x1a134665031)) (.leaf 0x1bfb5f0d741)) (.fork
      (.leaf 0x11a340ecff5) (.leaf 0x134a478907a36a8c42))))))

/-- A part of `db8_80`. -/
def db8_80_90 : Bank ℕ :=
  .fork db8_80_88 db8_80_89

/-- A part of `db8_80`. -/
def db8_80_91 : Bank ℕ :=
  .fork db8_80_87 db8_80_90

/-- A part of `db8_80`. -/
def db8_80_92 : Bank ℕ :=
  .fork db8_80_84 db8_80_91

/-- A part of `db8_80`. -/
def db8_80_93 : Bank ℕ :=
  .fork db8_80_77 db8_80_92

/-- A part of `db8_80`. -/
def db8_80_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x424107) (.leaf 0x4e410c03d60df026e0143))
      (.leaf 0x12414364ff3)) (.fork (.fork (.leaf 0x1917267c91d)
      (.leaf 0xae5e75f9c91d877065bfa6fb1bdc6f2524747d91f4423908c3fd4a9824c00c1))
      (.leaf 0x1c0d5f65747))) (.fork (.fork (.fork (.leaf 0x5f457cd)
      (.leaf 0x598165e59615bc517117a45b8f533a54ded3518d443464d1129dca67)) (.leaf 0x2a0d4e3536f))
      (.fork (.fork (.leaf 0xf73382cd11) (.leaf
      (words [0x9224f893724a80c1, 0xeda35e4d5f2a7ca, 0x65d01f3da0f663b7, 0x36a958b24c513124,
      0x75e9c197045ab]))) (.leaf 0x167054210d03da09c7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d3cf4b) (.leaf 0x15ca518902a2488920)) (.leaf 0x162f47dd17f)) (.fork (.fork
      (.leaf 0x1c192ce4a99) (.leaf 0x57a15de575117e2f78bdc)) (.leaf 0x24316955a4b))) (.fork (.fork
      (.fork (.leaf 0x6fc40c1)
      (.leaf 0x5efd72d57154f153ad4634e39381407d0113ff4e953a0cde534f4bdf26dc91e))
      (.leaf 0x17a359055c1)) (.fork (.fork (.leaf 0x2a1137bcdd1) (.leaf 0x577c937))
      (.leaf 0x14e053594cc4024bd0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fccbef)
      (.leaf 0x2a16a2b90c732389be)) (.leaf 0x1b83410d039)) (.fork (.fork (.leaf 0x10cf2cbca49)
      (.leaf 0x7561c0d5f657c25d2d4f0515945046ad0d040a4f683594bdc2a889ac)) (.leaf 0x1c0164c58af)))
      (.fork (.fork (.fork (.leaf 0x289ea27289aa262896) (.leaf 0x1397431cf5f))
      (.leaf 0x1aa5542546d)) (.fork (.fork (.leaf 0x17bf379cd51) (.leaf 0x6a91a114664929))
      (.leaf 0x15e857795d445f8bd9)))) (.fork (.fork (.fork (.fork (.leaf 0x4c3530b)
      (.leaf 0x9d527529d4274e)) (.leaf 0x14494b852d7)) (.fork (.fork (.leaf 0x165131e4bd9)
      (.leaf 0x1a9d6a2989e51b13984664f6c3b54dee2a5492d24a8926)) (.leaf 0x2fcf9d76743))) (.fork
      (.fork (.fork (.leaf 0x3d649b7) (.leaf 0x6acdaa53590d622a3ca3523348bb))
      (.leaf 0x1c1759dd5df)) (.fork (.leaf 0x692cecd) (.leaf 0xbf1ae5eb3d9245)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x28d8a34) (.leaf 0x15da574117a4048bd9))
      (.leaf 0x5ea501f)) (.fork (.fork (.leaf 0x2a1526f4995)
      (.leaf 0x130c3b40d6c2a78a9c24d893424cc92c23348c322ec0c1)) (.leaf 0x2a155f3d7a3))) (.fork
      (.fork (.fork (.leaf 0x6f35bc9) (.leaf 0x64a97c24e4538e4e30df037b0d0f))
      (.leaf 0x17bb539d459)) (.fork (.fork (.leaf 0x14cd3714d39) (.leaf 0x1b83684d19940bcff5))
      (.leaf 0x18b65d393163b78aa5)))) (.fork (.fork (.fork (.fork (.leaf 0x43250c7)
      (.leaf 0xb95ae54b3757e35eed4554e0d0c13ad4de22c489aa)) (.leaf 0x1b8346ad1a1)) (.fork (.fork
      (.leaf 0x40a4bf3) (.leaf 0x15da51c930a40e8ed224d8934)) (.leaf 0x27276f9dbc9))) (.fork (.fork
      (.fork (.leaf 0xb93c145) (.leaf 0x64c166b26b4922)) (.leaf 0x194f59fd5cb)) (.fork (.fork
      (.leaf 0x145f3afcea1) (.leaf 0xc9c)) (.leaf 0x43290c042d8ff3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x36ccdb1) (.leaf 0x3290c9a)) (.leaf 0xa89d0db)) (.fork (.fork
      (.leaf 0x16592c6ca73) (.leaf 0x18f0639891e)) (.leaf 0x2b976525915))) (.fork (.fork (.fork
      (.leaf 0x15cd) (.leaf 0x5cb55cb53ad45d51253984e593944e292d945f50b7401cdee2f10923))
      (.leaf 0x28a153e54cd)) (.fork (.fork (.leaf 0x1bbb36a4d6d)
      (.leaf 0x75fdd777065b836ad15d04c00f723b2cd7835d8aa82a9894024ec8b9))
      (.leaf 0x36f0db236a0d11)))) (.fork (.fork (.fork (.fork (.leaf 0x53854df)
      (.leaf 0x19145cbd2eb40a4dc62fb4bc7)) (.leaf 0x19154ddd2f7)) (.fork (.fork (.leaf 0x705cca3)
      (.leaf 0x2cf2b3b1aad650566357451972fb8a8e)) (.leaf 0x57014584080915))) (.fork (.fork (.fork
      (.leaf 0x53c49b5) (.leaf 0x13173b50a3523148bb050c125041c0c1)) (.leaf 0x2e6159e565b)) (.fork
      (.leaf 0x9194f4f) (.leaf 0x7609d784c64d742a9093c))))))

/-- A part of `db8_80`. -/
def db8_80_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x59b90ce3d989c9)) (.leaf 0x14f14305007)) (.fork (.fork (.leaf 0x1bcb260c933)
      (.leaf 0x12473b2caa925048cd230c8bb050c12504200c1)) (.leaf 0x28a75f25799))) (.fork (.fork
      (.fork (.leaf 0x1a526941a4e6931a4a) (.leaf
      (words [0x7229c0a4826c8143, 0xc822f68bd82c90a, 0xd98f6037d0ded351, 0xf43050ba407d0113,
      0x5c5570539a4e6117, 0x64f99355f25]))) (.leaf 0x1657539d449)) (.fork (.fork (.leaf 0x4c0cd65)
      (.leaf
      (words [0x9a2a60a6d29240c3, 0x4d65351cd373294a, 0x10d01f3fd0ecb35b, 0xf572d47a51cd46d4,
      0xa8662a58a15f615d, 0x75fdc197045]))) (.leaf 0x518945845d0a69)))) (.fork (.fork (.fork (.fork
      (.leaf 0x407d01d) (.leaf 0x17d33234bcf2f10ba6)) (.leaf 0x17d948e5185)) (.fork (.fork
      (.leaf 0x31312ce4b2f) (.leaf 0x2cfcb3b1d79756daa9686d4e751e931243410423da0eda2a54a68250093e))
      (.leaf 0x2fc36a95a9d))) (.fork (.fork (.fork (.leaf 0x2711) (.leaf
      (words [0x6a26fc9b426c8143, 0xf483a0cdec3234a, 0x44f5e3d70f4e3d3, 0xc45fd0b642d101f4,
      0x664539d3964e5138, 0x19205f25]))) (.leaf 0x189f573d5c5)) (.fork (.fork (.leaf 0x10c73d7ce83)
      (.leaf 0x15d8)) (.leaf 0x2b76a83a8a642ec9b6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3518d443508d40) (.leaf 0x54412d734d8a66)) (.leaf 0x275f437d08f)) (.fork (.fork
      (.leaf 0x147d2a94a69) (.leaf 0x2a6093623348bb041c0c1)) (.leaf 0x1d87653d8b9))) (.fork (.fork
      (.fork (.leaf 0xb966e57) (.leaf 0x145d4bb52d73ff4ea1)) (.leaf 0x1c17544d477)) (.fork (.fork
      (.leaf 0x193137c4d5b) (.leaf 0x92b)) (.leaf 0x1d506fa1a804840c6f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e3538b)
      (.leaf 0x2e59648d7d85f3966557115c0517138b4090e95356cbe42f88bdf26dc922))
      (.leaf 0x16594e352e1)) (.fork (.fork (.leaf 0x191731bcbed) (.leaf 0x3b7ca95))
      (.leaf 0x2fc1b3c6ce7))) (.fork (.fork (.fork (.leaf 0x4c34935)
      (.leaf 0x922643174d1bcc6f29ab16965a4b4d78ecb36f8c563150a4b23148bb)) (.leaf 0x28b959c5635))
      (.fork (.leaf 0x6f34ed7) (.leaf 0x17e05f592ed3528912)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b58ad4) (.leaf 0x1a606958ec72a38926)) (.leaf 0x6475029)) (.fork (.fork
      (.leaf 0xdd92c24a37) (.leaf 0x1aa9686da1343510d23b7cdff35a4a99292ca37))
      (.leaf 0x1a1162a589f))) (.fork (.fork (.fork (.leaf 0x1d5e7571d5a7561d56)
      (.leaf 0x17c43234bd92f10ba6)) (.leaf 0x192353ad45f)) (.fork (.fork (.leaf 0x1643374cd47)
      (.leaf 0xd5a)) (.leaf 0x193e5f592363d98b2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x47891e047791dc) (.leaf 0x5d4174e5d3174a)) (.leaf 0x9d0d1f7)) (.fork (.fork
      (.leaf 0x13953234bc5) (.leaf 0x1aa95744ff53444a9529dc0c1)) (.leaf 0x271574edd2f))) (.fork
      (.fork (.fork (.leaf 0xc67265c8c5) (.leaf 0x19172fb491d)) (.leaf 0x1aa559bd5d5)) (.fork
      (.fork (.leaf 0x166f3d9cea9) (.leaf 0x193e)) (.leaf 0x1c066ff1bf24684a9a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3ad0eb2) (.leaf 0xc4cd66e3d98b2f292c9c9))
      (.leaf 0x13014665167)) (.fork (.fork (.leaf 0x642caff) (.leaf 0x1c1924d08cd22ec0c1))
      (.leaf 0x1c0d6aada13))) (.fork (.fork (.fork (.leaf 0x62ac0c3) (.leaf
      (words [0xbe26a091423b48b9, 0x8de43558d10323c9, 0xd24eb53a54e8b37d, 0x54e3517f407cf683,
      0x7cf5efd664596939, 0x1]))) (.leaf 0x2e5954254f5)) (.fork (.fork (.leaf 0x1d7f382cd73)
      (.leaf 0xa6c)) (.leaf 0x9cca5ca9188f492c489aa)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1642590163e58f163a) (.leaf 0xb3b4c7b)) (.leaf 0x1bf34e0d30b)) (.fork (.fork
      (.leaf 0x29f731bcc65) (.leaf 0x703d94164d167157455cb51b545f48f519745f501f3258b2e))
      (.leaf 0x578947a4c490423b68941))) (.fork (.fork (.fork (.leaf 0x59dc9d3)
      (.leaf 0x1a4b4c58ecb36cca3523148bb050c125041c0c1)) (.leaf 0x1a135d0d739)) (.fork
      (.leaf 0x2cdd3d54f4b) (.leaf 0xbf22fbe4e5cdf42c909bc))))))

/-- A part of `db8_80`. -/
def db8_80_96 : Bank ℕ :=
  .fork db8_80_94 db8_80_95

/-- A part of `db8_80`. -/
def db8_80_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464915) (.leaf 0x15ce4bf902e3b18929))
      (.leaf 0x1397431cfff)) (.fork (.fork (.leaf 0x1a4f25bc929)
      (.leaf 0x1d7f7079c1c6e0dab143790dc35e0d762aa0aa62a6494024f88cd22ec0c1))
      (.leaf 0x1d655f1574d))) (.fork (.fork (.fork (.leaf 0x1912644190e643190a)
      (.leaf 0x16514e050b1)) (.leaf 0xb96d391)) (.fork (.fork (.leaf 0x10cf37fcd19)
      (.leaf 0x62792fe4658ecb)) (.leaf 0xbf22fa0a2d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3da4f67) (.leaf 0x17d353fd4584e693903544c8d2f7ca2d)) (.leaf 0x59a517f)) (.fork
      (.fork (.leaf 0x27252c2caeb) (.leaf 0x2fccbf1ae64b98ae5eb935d877035ab1598d4f0465d0df42d8a8e))
      (.leaf 0x27456a75a61))) (.fork (.fork (.fork (.leaf 0x7584143)
      (.leaf 0x5f3d7a35991463514139b4bad17f3afceb52f8c9c026f892323b48c5)) (.leaf 0x17d3598d5bb))
      (.fork (.fork (.leaf 0xff33a2ce81) (.leaf 0xd77)) (.leaf 0x1be66f71bd240e4930))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x326cc99) (.leaf 0x6a71a92465ca8e)) (.leaf 0x7535045))
      (.fork (.fork (.leaf 0x4c5caa9) (.leaf 0x14c052d8a66)) (.leaf 0x1d5564758b9))) (.fork (.fork
      (.fork (.leaf 0x2b78addab74adcab70) (.leaf 0x14ff4e5d0c7)) (.leaf 0x1bfd53c5471)) (.fork
      (.fork (.leaf 0x18fd36f4d5b) (.leaf 0x18a05ce13004660ec8)) (.leaf 0x7491bbc6950c4b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4da5363) (.leaf 0x5f0966557215c254093964e50f5c3a84bdf2c94a67))
      (.leaf 0x14eb4e0d2d9)) (.fork (.fork (.leaf 0x179d3174be5) (.leaf 0x17394664edf2a5493e))
      (.leaf 0x2cf3a88ea07))) (.fork (.fork (.fork (.leaf 0x119924a48ed)
      (.leaf 0x6f29a6247c908a3158c54)) (.leaf 0x1d7f59fd5e3)) (.fork (.leaf 0x1aa53db4ecb)
      (.leaf 0x10da4340fff3468a4a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a50a922a40a8e) (.leaf 0x7561bf042c0c79)) (.leaf 0x17db435501f)) (.fork (.fork
      (.leaf 0xc792c44a2b) (.leaf 0x17924d691f2)) (.leaf 0x2cf55f6d7bd))) (.fork (.fork (.fork
      (.leaf 0x701dc05) (.leaf 0x2e4f53f54f54e349c1)) (.leaf 0x18a951c545d)) (.fork (.fork
      (.leaf 0x14f137b4d3d) (.leaf 0x40e901f)) (.leaf 0x19265ef93863d38b11)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45d5171) (.leaf 0x53b94ec53a94e6)) (.leaf 0x1d7748dd1ab)) (.fork (.fork
      (.leaf 0x47dcc55) (.leaf 0x191562955cf572d0314044bda2f60926)) (.leaf 0x2e597045bfd))) (.fork
      (.fork (.fork (.leaf 0xaeb260c8bb)
      (.leaf 0x1948648d66457215c24e292eb45fd01f3afceb526b091e24708eb)) (.leaf 0x1a9959655d1))
      (.fork (.fork (.leaf 0x15113dc4e9f) (.leaf 0x1471)) (.leaf 0x17cc5f097b84614be2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x37bcded) (.leaf 0x3298c9c)) (.leaf 0x2cff437d0b7))
      (.fork (.fork (.leaf 0x5e64af3) (.leaf 0x248291f1c114c58eca358894104240c1))
      (.leaf 0x1b83686da11))) (.fork (.fork (.fork (.leaf 0x5cfc0c3)
      (.leaf 0x596d5bc53c54eb51713984e5917342c0f603d78e9529a89c227009ac)) (.leaf 0x2ce753f54e7))
      (.fork (.fork (.leaf 0x1d2f36ecd77) (.leaf 0x1c1a6e14ca5)) (.leaf 0x6981a566930ec92a38926))))
      (.fork (.fork (.fork (.fork (.leaf 0x15d457495d057395cc) (.leaf 0x17c33234bc72ea4a2d))
      (.leaf 0x1a8b4e0d301)) (.fork (.fork (.leaf 0x75ecc9d) (.leaf 0x62c98a95745303407ca9f))
      (.leaf 0x15d251a93023b28929))) (.fork (.fork (.fork (.leaf 0x5774937) (.leaf
      (words [0xc522ec143041c0c1, 0x8c543148a90249c8, 0xb84ecb382cd60315, 0x4692d3184c590313,
      0x75f9d3]))) (.leaf 0x18a15ce572f)) (.fork (.leaf 0x9d5cf77) (.leaf 0x2cfcb3c938137909ac))))))

/-- A part of `db8_80`. -/
def db8_80_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2)
      (.leaf 0x174c4c511ac3b70aa9)) (.leaf 0x165342cd013)) (.fork (.fork (.leaf 0x1d2f260493d)
      (.leaf 0xed423348bb050c125041c0c1)) (.leaf 0x29ff5efd7a3))) (.fork (.fork (.fork
      (.leaf 0x6a65a93) (.leaf 0x59494ea4e090b23d289ac)) (.leaf 0x174751dd459)) (.fork (.fork
      (.leaf 0x4df4ddb) (.leaf 0x1c0c3b2cc9b)) (.leaf 0x62817384c011983b20a91)))) (.fork (.fork
      (.fork (.fork (.leaf 0x423d08d) (.leaf 0x2cf1594d4eb4340f68)) (.leaf 0x1a1d46b5199)) (.fork
      (.fork (.leaf 0xea92f64ba7) (.leaf 0x1c0d46b4a9524640c1)) (.leaf 0x1d7f705db83))) (.fork
      (.fork (.fork (.leaf 0x28bf) (.leaf 0x648d2f73afc9ad)) (.leaf 0x192159455c5)) (.fork (.fork
      (.leaf 0x12e13aa4e95) (.leaf 0x1304)) (.leaf 0xae4aa2aa3090d932889d2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3594d63) (.leaf 0x9d5935d)) (.leaf 0xa3150df)) (.fork (.fork
      (.leaf 0x5724a77) (.leaf 0xbf32fc6761dc196fc1662577d17d437ca9829c4a4b))
      (.leaf 0x2a1764ed90b))) (.fork (.fork (.fork (.leaf 0x51bc0c3) (.leaf 0x17ba45f4a7429c0922))
      (.leaf 0x1d6953c547f)) (.fork (.fork (.leaf 0x1a6536f4d63) (.leaf 0x6e157505d0d5e3576d5c0))
      (.leaf 0x1d6c7011a9c4310c8d)))) (.fork (.fork (.fork (.fork (.leaf 0x517d45d)
      (.leaf 0x2cdda29689ca2597c55efd021)) (.leaf 0x17994da52eb)) (.fork (.fork (.leaf 0x6ab4c9b)
      (.leaf 0x407cf663294a72)) (.leaf 0xbd82f38bc42e988c5))) (.fork (.fork (.fork
      (.leaf 0x5184923) (.leaf
      (words [0x563150a3523148bb, 0xecb36f8dbd3580c, 0xc0124649110de437, 0x66ad1a59692da134,
      0xd347065bcc6f29ab, 0x923a48c90c5]))) (.leaf 0x2b9159e5647)) (.fork (.leaf 0x1c1d3ddced5)
      (.leaf 0x7069c104c24d6a2a68932)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f1cbc5) (.leaf 0x58f9634404cbda)) (.leaf 0x194d437d029)) (.fork (.fork
      (.leaf 0x3cc4af7) (.leaf 0x1d466a497c25e8965858f8ed52aa48cd22ec0c1)) (.leaf 0x1ab1652589f)))
      (.fork (.fork (.fork (.leaf 0x2484920a48091fa47c) (.leaf
      (words [0xee2fb0bd9247891c, 0xd0073a54def3544b, 0xe693984e310c740a, 0xb56e945d51654494,
      0x7c55ea97a85e655c, 0xb936b7464ad]))) (.leaf 0x1a1351cd469)) (.fork (.fork
      (.leaf 0x16713804d43) (.leaf 0x1745)) (.leaf 0x35d8d6c3588b9d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x490d241) (.leaf 0x6999a646989a60)) (.leaf 0xb3b5239)) (.fork (.fork
      (.leaf 0x1505326cbd5) (.leaf 0x19412a540c1)) (.leaf 0x2e5f75fdd69))) (.fork (.fork (.fork
      (.leaf 0xdf726fc8cf) (.leaf 0x5f8d7c9596151151514504904ca22ce89b7)) (.leaf 0x1c0b598d5d9))
      (.fork (.leaf 0x17d93da4eb5) (.leaf 0xa84aa08a7f9209))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b7cedb) (.leaf 0xc4ccb392cbc8b9)) (.leaf 0x53bd173)) (.fork (.fork
      (.leaf 0x1aa52cbca91) (.leaf 0x684d314465cedc2aa0aa62a64a72292494024f88bb))
      (.leaf 0x1d2f6985a1d))) (.fork (.fork (.fork (.leaf 0x1a5f) (.leaf
      (words [0xe534f4bda2f6091e, 0x53814b6501f4044d, 0xcb55c553ad463512, 0xca2719235efd7985,
      0x2b6]))) (.leaf 0x174d57855c1)) (.fork (.fork (.leaf 0x2757382cdbd) (.leaf 0x143))
      (.leaf 0x3768dd03718d1b)))) (.fork (.fork (.fork (.fork (.leaf 0x17465d117425d0173e)
      (.leaf 0x166e4338f66)) (.leaf 0x1d734e6d319)) (.fork (.fork (.leaf 0xe83346cd11)
      (.leaf 0x18a84c211a03b40a9924d8934244c8ed)) (.leaf 0x59814f84e410c03d609b3))) (.fork (.fork
      (.fork (.leaf 0x17d92724915) (.leaf
      (words [0xc7250492823140c1, 0x4a9a292ca3728ac9, 0xb2cd6e35b0b2f2aa, 0xb4c012fe48f0f663,
      0xc4cdc0d6aa5a1]))) (.leaf 0x1aa55f6573b)) (.fork (.leaf 0x2fbf3d9cf5d)
      (.leaf 0x4080d502fa0918))))))

/-- A part of `db8_80`. -/
def db8_80_99 : Bank ℕ :=
  .fork db8_80_97 db8_80_98

/-- A part of `db8_80`. -/
def db8_80_100 : Bank ℕ :=
  .fork db8_80_96 db8_80_99

/-- A part of `db8_80`. -/
def db8_80_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23148c3)
      (.leaf 0x4e6937c4d79318051012604200c2)) (.leaf 0x130b40ecfff)) (.fork (.fork
      (.leaf 0x193b270c923) (.leaf 0x329ca3523148bb050c125041c0c1)) (.leaf 0x1d315e4574b))) (.fork
      (.fork (.fork (.leaf 0x629589f) (.leaf 0x2e5eb962e5664a97c2598165e53e14f648f50be2c6c9b5))
      (.leaf 0xb3b5387)) (.fork (.fork (.leaf 0x103935a4d19) (.leaf
      (words [0x7724f893724a80c1, 0xcec63438a9f2a3ca, 0x65d0de4371045407, 0x36ad9ab459b92fe4,
      0x1c197045b8]))) (.leaf 0x247891423b08b9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d88f603d78f5c) (.leaf 0x64d17cc4e50f5c)) (.leaf 0x598517d)) (.fork (.fork
      (.leaf 0x1d7f2ce4aa5) (.leaf 0x761dc194664c9b2a60a8e050c0c1)) (.leaf 0x248b6ac5a4b))) (.fork
      (.fork (.fork (.leaf 0x706c0c3) (.leaf 0x28a0641546345ccdef371cbee)) (.leaf 0x17c359655bf))
      (.fork (.fork (.leaf 0x2b7937bcddb) (.leaf 0xaa7)) (.leaf 0x5eb97a45e690212f88912))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31c0c6e) (.leaf 0x14f05399173)) (.leaf 0x1c0d4345039))
      (.fork (.fork (.leaf 0x4804af7) (.leaf
      (words [0x91274c94123a80c1, 0xcd47348cbd52ce4a, 0xda0f663b54ec835b, 0x845b90d8407cff23,
      0x24048e1237466117, 0xdd46951813004909, 0x5f0950953b147b51, 0xf26fb992c62d98b0,
      0xb3eecf07605b]))) (.leaf 0x1c1765258ad))) (.fork (.fork (.fork (.leaf 0x2a10a83aa0ca82aa08)
      (.leaf 0x15bb407cc8e2f64ba6)) (.leaf 0x1bf353ad473)) (.fork (.fork (.leaf 0x18a13584d57)
      (.leaf
      (words [0x7424dc93023ac0c3, 0xca23280c9d2a90a, 0x91924446b10ce3fd, 0x8629930a4c153024,
      0x18a]))) (.leaf 0x17505d1973c4080be5)))) (.fork (.fork (.fork (.fork (.leaf 0x4c65317)
      (.leaf 0xae5ab94ae42b8e)) (.leaf 0x14cd4d952d9)) (.fork (.fork (.leaf 0x1673326cbdf)
      (.leaf 0x1a93653194664c55cf51750c03ddced537c4d643294a95)) (.leaf 0x2cfba30e89b))) (.fork
      (.fork (.fork (.leaf 0x42d49af) (.leaf 0x3b54ecb23140c1)) (.leaf 0x1d73598d5e3)) (.fork
      (.leaf 0x6994ecd) (.leaf 0xf763db0e95)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29aca69) (.leaf 0x1bca69891f24228c51)) (.leaf 0x17bf42d501f)) (.fork (.fork
      (.leaf 0xb9d28d4a2b) (.leaf 0x6e0caa82a98a99250093e24c48bb)) (.leaf 0x2cdd5f257b7))) (.fork
      (.fork (.fork (.leaf 0x6fcdbf1) (.leaf
      (words [0x822f54ba62c70b12, 0x4e9537e0dec3444c, 0x2e90b0407cf623a8, 0x14e390ca43210be4,
      0x65053f54f5516539, 0xd192d5f317c25ed9, 0xb952ce7b3768a264, 0x2e56]))) (.leaf 0x17c953e5459))
      (.fork (.fork (.leaf 0x14eb378cd39) (.leaf 0x51c52d7407cffd))
      (.leaf 0x641979e4d991fe3cb8af3)))) (.fork (.fork (.fork (.fork (.leaf 0x436d0d9) (.leaf
      (words [0xe23234bdf2f60a2d, 0x4f593d24e953a0cd, 0x3290c643050b640a, 0x5572d4ff53c138b4,
      0xb9659345f357c]))) (.leaf 0x1c1749051a3)) (.fork (.fork (.leaf 0x45ccbd3)
      (.leaf 0x51a530140c4ffd)) (.leaf 0x28c3706dbd5))) (.fork (.fork (.fork (.leaf 0xa37233c8bb)
      (.leaf 0x192a5f095ba53c938e4e3138a4bad01f3d50e953a2c9ac)) (.leaf 0x1a6158a55cf)) (.fork
      (.fork (.leaf 0x14eb3d2cea1) (.leaf 0x10d1)) (.leaf 0x53f14f253a11752f38a66))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3770dda3760dd6) (.leaf 0x64c17c84e40f58))
      (.leaf 0xae3d0db)) (.fork (.fork (.leaf 0x5cd4a8f)
      (.leaf 0x6fd9bf06fb9a8f53b14e651cd46d3788de035b4d65)) (.leaf 0x2e59650592d))) (.fork (.fork
      (.fork (.leaf 0x1649) (.leaf 0x15ba4bad1753afceb52700913)) (.leaf 0x2b6b53ad4e1)) (.fork
      (.fork (.leaf 0x1bff37bcd6d) (.leaf 0x761dc196acdaa545cd02f3590aa82a980c1))
      (.leaf 0x162a58816163aa4a72)))) (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0x649992458fd5ba517144b4e052d940a50073a54bcf)) (.leaf 0x651d2f5)) (.fork (.fork
      (.leaf 0x74bcc53) (.leaf 0x62e58a95745196407ca9f)) (.leaf 0x15c25168921))) (.fork (.fork
      (.fork (.leaf 0x570c91f) (.leaf 0xc56315098323148bb)) (.leaf 0x2fc559d566b)) (.fork
      (.leaf 0x9784f63) (.leaf 0x9d7a7544d6cdbe))))))

/-- A part of `db8_80`. -/
def db8_80_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2658994) (.leaf 0x15bc4b8917a3aa8a77))
      (.leaf 0x15cf40bd011)) (.fork (.fork (.leaf 0x1c0d271c933) (.leaf 0xc4c4e0923348bb))
      (.leaf 0x28b35f35799))) (.fork (.fork (.fork (.leaf 0x6a05a7f)
      (.leaf 0x2e56b952cf1b3757c95ef94f551750bc37b4d543234c852fccbd92f10ba6))
      (.leaf 0x166153c544b)) (.fork (.fork (.leaf 0x4d2cda9) (.leaf
      (words [0xa42a4093624d00c3, 0xd0d543290313b48a, 0x39947d51b530a465, 0xa75e5a9e6a3d4ec5,
      0x2e5]))) (.leaf 0x57215be45f0a73)))) (.fork (.fork (.fork (.fork (.leaf 0x40e9038)
      (.leaf 0x9be26d09aa247091223108b9)) (.leaf 0x64a518d)) (.fork (.fork (.leaf 0xdeb320cb9d)
      (.leaf 0x17be5ef17ba)) (.leaf 0x1d596fc5b83))) (.fork (.fork (.fork (.leaf 0x274d)
      (.leaf 0x3550d4a3488d0e)) (.leaf 0x190b58f55cb)) (.fork (.fork (.leaf 0x118f3afce8d)
      (.leaf 0x1316)) (.leaf 0x2b82a86a8b243149c2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x355cd55) (.leaf 0x1ab04bfcd5e2a38926)) (.leaf 0xa29d0bf)) (.fork (.fork
      (.leaf 0x14fd2c94a67) (.leaf 0x93623348bb041c0c1)) (.leaf 0x2a01648d90b))) (.fork (.fork
      (.fork (.leaf 0xbf16fbf) (.leaf 0x512d2e34b5d013)) (.leaf 0x1d5f539d47f)) (.fork (.fork
      (.leaf 0x1a5336a4d63) (.leaf 0x75b1d627560aa2)) (.leaf 0x1d5a6fc9a8a42c8c7b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e6d395) (.leaf 0x19155cbd2f74bad0293ffcdc63464bc4))
      (.leaf 0x59dd2e3)) (.fork (.fork (.leaf 0x6954c4d) (.leaf 0x15ce4c0902e24dc929))
      (.leaf 0x29c0a6629208b9))) (.fork (.fork (.fork (.leaf 0x4e449b7)
      (.leaf 0x1bb26928ed536f0d6f358c0c1)) (.leaf 0x2a1359ad63f)) (.fork (.leaf 0x1c0d3db4ed5)
      (.leaf 0x6ad1aaa4bfcd622a4892a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c9cb25) (.leaf 0x272496f0f43)) (.leaf 0x1931430502b)) (.fork (.fork
      (.leaf 0x3b2ca93) (.leaf 0x3b54aa92a60a8f23340c1)) (.leaf 0x1a7f64558a5))) (.fork (.fork
      (.fork (.leaf 0x1d7275c1d6e75b1d6a) (.leaf
      (words [0xe53718d472f40bce, 0x53974e050c7401cd, 0x72d4eb533145d512, 0x4644190a5f3d7995,
      0xb6ca8129fe646991, 0x2]))) (.leaf 0x192b53c5463)) (.fork (.fork (.leaf 0x165937b4d47)
      (.leaf 0x1451)) (.leaf 0x93c24c892823b08c3)))) (.fork (.fork (.fork (.fork (.leaf 0x48051fb)
      (.leaf 0x62e18b662c98b0)) (.leaf 0xa81520b)) (.fork (.fork (.leaf 0x51d4bd5)
      (.leaf 0x19412a6ca9529b00c1)) (.leaf 0x2a1975c5d49))) (.fork (.fork (.fork
      (.leaf 0xd2323ac8cd) (.leaf
      (words [0x6626b091f2450912, 0x8bdb2f40bce29a0a, 0xad4e95356cd472fb, 0xa4bad18d45d50293,
      0x5c55705463515538, 0x172d59796565951]))) (.leaf 0x1bf159455d9)) (.fork (.leaf 0x179d3cb4eb5)
      (.leaf 0x1d6c7589d5846b4aa2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b34ecb)
      (.leaf 0xd233464d0f)) (.leaf 0x14694665171)) (.fork (.fork (.leaf 0x1a1b2a8ca8f)
      (.leaf 0x75f919745f48cd22ec0c1)) (.leaf 0x1c176adda11))) (.fork (.fork (.fork (.leaf 0x191f)
      (.leaf 0x64e97d45f31664518d39a4bdd17f3afceb52f10913)) (.leaf 0x2fc954454fd)) (.fork (.fork
      (.leaf 0x80dcdef) (.leaf 0xd41)) (.leaf 0x9d7a5f69238f77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x598565d) (.leaf
      (words [0x1c299ca4b28a89c0, 0x4c782f7cbd82e98b, 0xe0901f3a78e9534f, 0x35f497bf59ad6644,
      0x2e4f64d592]))) (.leaf 0x707530d)) (.fork (.fork (.leaf 0x2cfb328cc7b)
      (.leaf 0x7605d766ad1aaa6a918b357452fe465902f3b2cd422a78a9c29d8923))
      (.leaf 0x59494ea4e090b23d289a9))) (.fork (.fork (.fork (.leaf 0x17512504919)
      (.leaf 0x1a1b465d02f)) (.leaf 0x1a955f15739)) (.fork (.leaf 0x2e4f3d7cf55)
      (.leaf 0x2e5aa83a8a6975a46e867a0367b39bfe6a597c653d8145))))))

/-- A part of `db8_80`. -/
def db8_80_103 : Bank ℕ :=
  .fork db8_80_101 db8_80_102

/-- A part of `db8_80`. -/
def db8_80_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b4929) (.leaf 0x16504e010b03d209a9))
      (.leaf 0x5325007)) (.fork (.fork (.leaf 0x1aa92724929)
      (.leaf 0x9c95d346f9dbcc6991a6236f4c54)) (.leaf 0x28915ec579d))) (.fork (.fork (.fork
      (.leaf 0x64c592b) (.leaf 0xb96d7d45f2567257050cf42ed01f4044c822f689b626c8143))
      (.leaf 0xbf3d399)) (.fork (.fork (.leaf 0x1197357cd23) (.leaf 0x119740bd01f3b2ca9124d80c3))
      (.leaf 0x409101a3ff0ff23a00a4b)))) (.fork (.fork (.fork (.fork (.leaf 0x3fd4ff3)
      (.leaf 0x40a101e)) (.leaf 0x179947ed185)) (.fork (.fork (.leaf 0x2cdd2c74b13) (.leaf
      (words [0x982cc0aa82a549ad, 0xd0df42d8ff5358cc, 0x1f538e4c65237465, 0xb59c55e057495d05,
      0xd797035bf06ac5a1, 0xbf32fc6761d]))) (.leaf 0x2b916ac5a7f))) (.fork (.fork (.fork
      (.leaf 0x247f) (.leaf 0xb376b70adbab6c6481651591d38b4e1938442d90b43d38f4c3a54e8337bcddb))
      (.leaf 0x17cf598d5c1)) (.fork (.fork (.leaf 0x102f3b1ce81) (.leaf 0xd6f))
      (.leaf 0x2b6ca81289c42c49ac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3444d0f)
      (.leaf 0x2fbeb9592373258b2e)) (.leaf 0x248f437d07b)) (.fork (.fork (.leaf 0x14652a3ca6d)
      (.leaf 0xedf24d893123348bb041c0c1)) (.leaf 0x1d7364ed8b9))) (.fork (.fork (.fork
      (.leaf 0x2cf4b3cacf0b3bacec) (.leaf
      (words [0xee2fb0bde247891c, 0xd0134024def3544b, 0x3d545d516544940a, 0x35e6565b572d5bd5,
      0x64ad7c]))) (.leaf 0x1c0d5425477)) (.fork (.fork (.leaf 0x19153764d5b)
      (.leaf 0x1d795d2d67851e924346b50d03dc8f6c3da8f682aa4a70)) (.leaf 0x74c1bc869811f04220c57))))
      (.fork (.fork (.fork (.fork (.leaf 0x4df537b) (.leaf 0x3d70f523d20ba6))
      (.leaf 0x15bd4bb52e3)) (.fork (.fork (.leaf 0x628cbf3) (.leaf 0x6ac5243465d0de437102f))
      (.leaf 0x2cddadd6b6b))) (.fork (.fork (.fork (.leaf 0x120526548eb)
      (.leaf 0x1a606958eca2a38926)) (.leaf 0x275f59fd62f)) (.fork (.leaf 0x6eeced5)
      (.leaf 0x151054192d934d8a66)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b)
      (.leaf 0x53014b63a7ca66)) (.leaf 0x641d029)) (.fork (.fork (.leaf 0xd1b292ca37)
      (.leaf 0x130c3b2c936)) (.leaf 0x2e5d5f757c9))) (.fork (.fork (.fork (.leaf 0x7075c19)
      (.leaf 0x2e55)) (.leaf 0x190b535d463)) (.fork (.fork (.leaf 0x15cf357cd41) (.leaf 0x101f))
      (.leaf 0x192c5f1138c3d50b1d)))) (.fork (.fork (.fork (.fork (.leaf 0x4611182)
      (.leaf 0x58b962c58a1626)) (.leaf 0x248f491d1e3)) (.fork (.fork (.leaf 0x12eb2f8cbc5)
      (.leaf 0x62855ca465d01f2a540c1)) (.leaf 0x2fc17035c0b))) (.fork (.fork (.fork
      (.leaf 0xb9d23348c3) (.leaf 0x5f852364614ff33ad4e953550914)) (.leaf 0x1aa3598d5d1)) (.fork
      (.fork (.leaf 0x16533d2ceab) (.leaf 0x1199)) (.leaf 0x193a64c1926463cbf2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3828e08) (.leaf 0x15124368f72)) (.leaf 0x2fc143450c7)) (.fork
      (.fork (.leaf 0x629ca99) (.leaf
      (words [0x49250093e22ec0c1, 0xcaa82a98a982a3ca, 0xd98edc3b68b3a2cb, 0x96a953144c491733,
      0x1c1]))) (.leaf 0x1bdd69d5a11))) (.fork (.fork (.fork (.leaf 0x17ad) (.leaf
      (words [0xbe26d091e2450143, 0xd4c323cc832c709, 0x304f543ad4df6378, 0xf539d3954e313834,
      0x2e5a64b57c]))) (.leaf 0x2cfb545d4e7)) (.fork (.fork (.leaf 0x1d6937bcd77)
      (.leaf 0x4c31173)) (.leaf 0x6f21bbe6ed0ed72a60930)))) (.fork (.fork (.fork (.fork
      (.leaf 0x577d5d9) (.leaf 0x64f923c48e90cf3d98d25346ca35)) (.leaf 0x6a95301)) (.fork (.fork
      (.leaf 0x248f3294c41) (.leaf 0x15d14c09197407cecb2a44a8e249c8b9)) (.leaf 0x15d651b8935)))
      (.fork (.fork (.fork (.leaf 0x59649b3) (.leaf
      (words [0xc522ec143041c0c1, 0x4c522a6ca9024a08, 0xc58ecb382cdbe359, 0xe74b9d2a692d3184,
      0x1d7]))) (.leaf 0x190d5e8d72f)) (.fork (.leaf 0x29ff3d3cf35)
      (.leaf 0x2e66b97138b37c09b8))))))

/-- A part of `db8_80`. -/
def db8_80_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27049bd) (.leaf 0x5f393963d78b27))
      (.leaf 0x16794365011)) (.fork (.fork (.leaf 0x1d7f274493d) (.leaf 0x9c9233c8bb))
      (.leaf 0x2a0d5f257a3))) (.fork (.fork (.fork (.leaf 0x1aac6aa9aa86a99aa4)
      (.leaf 0x5f117ba53f54554e693983d88f602f1cba9)) (.leaf 0x17a3535d457)) (.fork (.fork
      (.leaf 0x145d3554d37) (.leaf 0x101f3b78ed4)) (.leaf 0x62a97424c291a23b48a9b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43050bb) (.leaf 0x1664594d38b4e0d17f2f60a70)) (.leaf 0x6a45199))
      (.fork (.fork (.leaf 0xf53320cba7) (.leaf 0x1c0d686d1992a540c1)) (.leaf 0x1d81705db85)))
      (.fork (.fork (.fork (.leaf 0xadc4143)
      (.leaf 0xb9599355714f683d98ebf3aace953a2cc9629c89c724788eb)) (.leaf 0x193559955c5)) (.fork
      (.fork (.leaf 0x13813d24e95) (.leaf 0xb39)) (.leaf 0x37e0dee3790d25))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x35dcd73) (.leaf 0x2fc04e6cdf62c989be)) (.leaf 0xa83d0c1)) (.fork
      (.fork (.leaf 0x15e32a8ca71) (.leaf
      (words [0x9a2a50a8f2924929, 0xd17d3d98ec62cbca, 0x3c147351b52fe465, 0x7045aa559615e75,
      0x2cf]))) (.leaf 0x2b696485917))) (.fork (.fork (.fork (.leaf 0x14e9) (.leaf 0x193445cc913))
      (.leaf 0x1d7f5445481)) (.fork (.fork (.leaf 0x1a9937c4d65) (.leaf 0x1d7735cc93b))
      (.leaf 0x75e1c106aa12384340c9d)))) (.fork (.fork (.fork (.fork (.leaf 0x148051f947c51e9478)
      (.leaf 0x40a4dc63708d1b2e708cc)) (.leaf 0x17cd4e552eb)) (.fork (.fork (.leaf 0x6f3cc55)
      (.leaf 0x65215d1490d0da407cf722a3c93724a4915)) (.leaf 0x45e116e4590ff23a288ed))) (.fork
      (.fork (.fork (.leaf 0x51d4937)
      (.leaf 0x1c196ad9ab4684d300491924443790dc3b20e0b3580a9024b092a24a08cd))
      (.leaf 0x2e4f5995659)) (.fork (.leaf 0x1d713d84ee1) (.leaf 0x7601d764c4cd722a8893a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f7cbdb) (.leaf 0x7519d3c411493c))
      (.leaf 0x69a5031)) (.fork (.fork (.leaf 0x107f2b7ca49) (.leaf 0x8cd22ec143041c0c1))
      (.leaf 0x1beb64558a9))) (.fork (.fork (.fork (.leaf 0x9cde733)
      (.leaf 0x51894604b5cebf3a84e97)) (.leaf 0x1a9953c5465)) (.fork (.fork (.leaf 0x1799370cd51)
      (.leaf 0x75d98b362b98a64c591962a8893a24700c3)) (.leaf 0x4c5930c4c08bc7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4c0d2ff) (.leaf 0x7579d5c7569d58)) (.leaf 0xb97d247)) (.fork (.fork
      (.leaf 0x575cbdf) (.leaf 0xc4c5940542124649110d03dc8f683528a7324788b9))
      (.leaf 0x2fcf761dd73))) (.fork (.fork (.fork (.leaf 0x3b54937) (.leaf 0xede3b50eca))
      (.leaf 0x1c0f59bd5d9)) (.fork (.leaf 0x19353d74ebd) (.leaf 0x2fc4b972cf448e4c9c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3ce8f383cd8f34) (.leaf 0x192940a49b7))
      (.leaf 0x540d173)) (.fork (.fork (.leaf 0x1bc12b84a9b) (.leaf 0x75f9b8323348bb050c0c1))
      (.leaf 0x1d796aa5a1d))) (.fork (.fork (.fork (.leaf 0x6e140c3) (.leaf 0xb374c852c74b11))
      (.leaf 0x179958dd5c1)) (.fork (.fork (.leaf 0x28a937bcdc7) (.leaf 0x15c0))
      (.leaf 0x13784db93643ff4bc6)))) (.fork (.fork (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6)
      (.leaf 0x2e5959755c553d50d5)) (.leaf 0x25cb4e0d351)) (.fork (.fork (.leaf 0xebf355cd11)
      (.leaf 0x6acdaa53584a9224a88b9)) (.leaf 0x59a15004e610c83d809bd))) (.fork (.fork (.fork
      (.leaf 0x18af24dc923) (.leaf 0x1c066a790c6)) (.leaf 0x1bf55ef5745)) (.fork
      (.leaf 0x119940c4ff5) (.leaf 0x131246a90423b68d722a8893a))))))

/-- A part of `db8_80`. -/
def db8_80_106 : Bank ℕ :=
  .fork db8_80_104 db8_80_105

/-- A part of `db8_80`. -/
def db8_80_107 : Bank ℕ :=
  .fork db8_80_103 db8_80_106

/-- A part of `db8_80`. -/
def db8_80_108 : Bank ℕ :=
  .fork db8_80_100 db8_80_107

/-- A part of `db8_80`. -/
def db8_80_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x514143)
      (.leaf 0x12384340f683800c982cc09c8)) (.leaf 0x12e14044ffd)) (.fork (.fork
      (.leaf 0x192d26d491f) (.leaf 0x1b8357995e05764aa92a64a48)) (.leaf 0x1c175f9d743))) (.fork
      (.fork (.fork (.leaf 0x17e65f917e25f817de) (.leaf 0x3fd4d563530d1b3440a4b))
      (.leaf 0xae5537d)) (.fork (.fork (.leaf 0x10113504d19) (.leaf
      (words [0x9129a093724a80c1, 0xec63500b3b2a7ca, 0x5f50db407cf703b2, 0x54213004bf91974,
      0xd777065ab457515c, 0x75fd]))) (.leaf 0x167a54490da3dc89d1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d5cf53) (.leaf 0x2488918)) (.leaf 0x595d17d)) (.fork (.fork (.leaf 0x1d772cbcaa3)
      (.leaf
      (words [0x982a40a4b249c0c1, 0xcaa82a98aa22a68a, 0x65cedc3b20d72326, 0xd594d3194c513004,
      0xd727579c196fc9a1, 0xb989d8775d9]))) (.leaf 0x247d6aa5a4b))) (.fork (.fork (.fork
      (.leaf 0x701c0c3) (.leaf
      (words [0xe32f1cb0a23a88c5, 0x8de53748dc63568b, 0xffcff33a2cdf837d, 0x44dd936848191fa3,
      0x7b25ea17a758f14d, 0xd591d644190f5ed1, 0xa822a02a8029fe64, 0x2b76a84aa0a])))
      (.leaf 0x17c559655bb)) (.fork (.fork (.leaf 0x2b6d379cddb) (.leaf 0x1d5b))
      (.leaf 0x164658f1632404cbd8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50)
      (.leaf 0x2b86a8790d132589c6)) (.leaf 0x6f4503b)) (.fork (.fork (.leaf 0x45cca6b)
      (.leaf 0x1b8357613083fd4ed535a8d68292094123a80c1)) (.leaf 0x1c0f64fd8a9))) (.fork (.fork
      (.fork (.leaf 0x28c6a3128c2a3028be) (.leaf 0x3d88f5c3d54ba6)) (.leaf 0x1bf7539d46f)) (.fork
      (.fork (.leaf 0x17cd37d4d4b) (.leaf 0x68453054c091994338f772a3c927))
      (.leaf 0x57815d65730bdd)))) (.fork (.fork (.fork (.fork (.leaf 0x4c5d313)
      (.leaf 0xa2f28baa2e28b4)) (.leaf 0x14694c052d9)) (.fork (.fork (.leaf 0x16653234bd9)
      (.leaf 0x18a15ce5199)) (.leaf 0x2a21a2e6887))) (.fork (.fork (.fork (.leaf 0x407c919)
      (.leaf 0x4c08edf35e0b9f)) (.leaf 0x1d6359655e9)) (.fork (.leaf 0x6974ecb)
      (.leaf 0xca43268bc7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66)
      (.leaf 0x174a5d011824068be3)) (.leaf 0x5ecd01f)) (.fork (.fork (.leaf 0x2fbf271c9bd)
      (.leaf 0x2e5675197c25e896583b2ca8f24c492c23348c322ec0c1)) (.leaf 0x2a215f657a7))) (.fork
      (.fork (.fork (.leaf 0x6fa5be7) (.leaf 0x2e58b95ae5453d539142f90ba3dc8dec2c709b4))
      (.leaf 0x17c953c5457)) (.fork (.fork (.leaf 0x14e3376cd3d) (.leaf 0x130e4c313083b540c3))
      (.leaf 0x18fa5e4935a47c8ae9)))) (.fork (.fork (.fork (.fork (.leaf 0x43450cf)
      (.leaf 0xbf32fc6b3ed7e25f617cd5f156645989656544138b4e0d0292f7cbd8)) (.leaf 0x6fbd1a3)) (.fork
      (.fork (.leaf 0x434cc9b) (.leaf 0x62a51a32a60a6c24540c1)) (.leaf 0x27457015bc9))) (.fork
      (.fork (.fork (.leaf 0x2fbd) (.leaf 0x56e92ea3ac8915)) (.leaf 0x1a1b578d5cf)) (.fork (.fork
      (.leaf 0x14e73d2ce9f) (.leaf 0x123c)) (.leaf 0x4e693904e19165))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36fcdbd) (.leaf 0x491923c)) (.leaf 0xaded0c7)) (.fork (.fork
      (.leaf 0x16632c94a73) (.leaf 0x2fcebf21d7f544d4f1490cb38)) (.leaf 0x2cf16505923))) (.fork
      (.fork (.fork (.leaf 0x5884109) (.leaf 0x648cf493afcde63790d57)) (.leaf 0x2a0353ad4d7))
      (.fork (.fork (.leaf 0x1bbd36ccd6f) (.leaf 0x1b8351c91733b2cd6e)) (.leaf 0x4d693504d18e97))))
      (.fork (.fork (.fork (.fork (.leaf 0x53e54f3) (.leaf 0x4b65011401cffd))
      (.leaf 0x192b4e2d2f5)) (.fork (.fork (.leaf 0x707cca5) (.leaf 0x574946a3b1c927))
      (.leaf 0x572946240a891d))) (.fork (.fork (.fork (.leaf 0x54149c7) (.leaf 0x1a1d684d031))
      (.leaf 0x2fc159bd663)) (.fork (.leaf 0x920cf6d) (.leaf 0x97d25ea4d44db2))))))

/-- A part of `db8_80`. -/
def db8_80_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25b896c) (.leaf 0x145c4b5916e3a78a69))
      (.leaf 0x14fd4315007)) (.fork (.fork (.leaf 0x1c0126dc935)
      (.leaf 0x74bdbfa6ef92473b50b9f2a3c940230c8bb04940c1)) (.leaf 0x28ad5f3d799))) (.fork (.fork
      (.fork (.leaf 0x6995a61) (.leaf 0x165042d90b242c0f4a3d20de231e8b1226b09aa))
      (.leaf 0x165d53c5449)) (.fork (.fork (.leaf 0x4c3cd6d)
      (.leaf 0x62cd65957a55cb45f4bf32a90aa2)) (.leaf 0x57115ba4b811783aa0a71)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40ad027) (.leaf
      (words [0x1c26f09b4247891c, 0xcdf437b0bdf2c90b, 0xe6d38d49190b73d3, 0x35f8967659ad5c54,
      0x2cdd64d592]))) (.leaf 0x18a9468518d)) (.fork (.fork (.leaf 0xdb13124b9f)
      (.leaf 0x1d8775f1d7a7579ab16aa54e74c4923c46ad1993da0eda2a98a9c2a540c1))
      (.leaf 0x31316acdaa5))) (.fork (.fork (.fork (.leaf 0x272f)
      (.leaf 0x5f096654e5939445ccf5c3a84c8f2f44a2d)) (.leaf 0x18b3578d5c5)) (.fork (.fork
      (.leaf 0x11673a5ce8d) (.leaf 0xd79)) (.leaf 0xadc2a08a2810bf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3534d4b) (.leaf 0x5f812eb3528912)) (.leaf 0xa2750b7)) (.fork (.fork
      (.leaf 0x14eb2c4ca69) (.leaf 0x1d586fc10b0)) (.leaf 0x28a364ad903))) (.fork (.fork (.fork
      (.leaf 0xb99ee61) (.leaf 0x2e4db394c8d)) (.leaf 0x1d59539d47d)) (.fork (.fork
      (.leaf 0x193b37ecd5b) (.leaf 0x1d6957a54f14c30df135b8aa8)) (.leaf 0x1d586fc1a8842c0c79))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e4538f) (.leaf 0x5cb55c451712eb4090e952488920))
      (.leaf 0x16654e552e1)) (.fork (.fork (.leaf 0x194d3294bf3) (.leaf 0x250092c24a0926))
      (.leaf 0x2fbfb95ee4d))) (.fork (.fork (.fork (.leaf 0x4e149ad) (.leaf 0x4c30d7935b0b9f))
      (.leaf 0x29ff594563f)) (.fork (.leaf 0x1c013d64ed7) (.leaf 0x194864f92f7355091c)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c30b0a2c20b06) (.leaf 0x1d287478edb2a9093c))
      (.leaf 0x192742d5029)) (.fork (.fork (.leaf 0xdff2cbca35) (.leaf 0x2cdd2c94a2b))
      (.leaf 0x1a4f639d8a1))) (.fork (.fork (.fork (.leaf 0x1d687599d647589d60)
      (.leaf 0x2e5942f4c9b2c74a49)) (.leaf 0x192b53cd45d)) (.fork (.fork (.leaf 0x165b37acd41)
      (.leaf 0xd55)) (.leaf 0x19485f812403dc0b39)))) (.fork (.fork (.fork (.fork (.leaf 0x47dd1f3)
      (.leaf 0x5f497d05f397cc)) (.leaf 0xa275201)) (.fork (.fork (.leaf 0x14632fccbd5)
      (.leaf 0x59bcf673444a72)) (.leaf 0x274975c5d37))) (.fork (.fork (.fork (.leaf 0xc8d26f48c3)
      (.leaf 0xb98ae6064b17c459b939148d91854304eb53a54df037a8914)) (.leaf 0x1b8357855df)) (.fork
      (.leaf 0x17993cb4eb3) (.leaf 0x1c0a7001bf6468ca9e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b2cec7) (.leaf 0x64c90c9292c9bd24748bb)) (.leaf 0x131546b5167)) (.fork (.fork
      (.leaf 0x64ccb27) (.leaf 0x15d5466517d2a38143)) (.leaf 0x1c136a95a13))) (.fork (.fork (.fork
      (.leaf 0x1901) (.leaf 0x17d45f3d66459694634e692f745fcf5e3afceb52f8cbc427009be26f0913))
      (.leaf 0x2e67544d4f1)) (.fork (.fork (.leaf 0x7b14de5) (.leaf 0xa69))
      (.leaf 0x9d7a5f69238f71)))) (.fork (.fork (.fork (.fork (.leaf 0x16565951652594164e)
      (.leaf 0x2a125efd5c14dc136642f50b1407d0113d3cc782f68a4b28a89ac26a08b8)) (.leaf 0x705530d))
      (.fork (.fork (.leaf 0x2ce53234c79) (.leaf 0x15d14c09197407ca8f))
      (.leaf 0x163253293623ca898d))) (.fork (.fork (.fork (.leaf 0x174324cc915)
      (.leaf 0x3b50a3523148bb050c125041c0c1)) (.leaf 0x1a715e8573d)) (.fork (.leaf 0x2cf93dc4f49)
      (.leaf 0xbf22fbe4e6cdf42c909bc))))))

/-- A part of `db8_80`. -/
def db8_80_111 : Bank ℕ :=
  .fork db8_80_109 db8_80_110

/-- A part of `db8_80`. -/
def db8_80_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c91f) (.leaf 0x147c4c510443b7093d))
      (.leaf 0x147140e5007)) (.fork (.fork (.leaf 0x1a8f26bc92d)
      (.leaf 0x75dd8b662c15e657812364338f662cbca48)) (.leaf 0x1d815f8574b))) (.fork (.fork (.fork
      (.leaf 0x649d921) (.leaf
      (words [0xd82c44a7726c8143, 0xd0b1407cc822f68b, 0x7053864e1138245f, 0x25f257ba59916565,
      0x192]))) (.leaf 0xb995391)) (.fork (.fork (.leaf 0x1183352cd23)
      (.leaf 0x75fdc197045c066fc18a959f55df572d47351b524348f517d2fccb382a68a98))
      (.leaf 0xd563530d243440a37)))) (.fork (.fork (.fork (.fork (.leaf 0x3dccf71)
      (.leaf 0x5f4d4ff516139a3544c8d2f7cbc42e98a2d)) (.leaf 0x172f463d185)) (.fork (.fork
      (.leaf 0x28af2c9caf5) (.leaf 0x2fccbf1ae64b98ae5eb935d877035ab153c1197437d0b62a389ac))
      (.leaf 0x2a156a75a75))) (.fork (.fork (.fork (.leaf 0x1d83) (.leaf 0x14ff53d4bd1))
      (.leaf 0x17cd598d5bf)) (.fork (.fork (.leaf 0x10073a7ce81) (.leaf 0x15d7))
      (.leaf 0x9ca271e9c5108b3148982))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3294ca3)
      (.leaf 0x27429ce11f5)) (.leaf 0x1d814365043)) (.fork (.fork (.leaf 0x5144a6d)
      (.leaf 0x9ce1bf66fc9a9f6985a13597965858bd5cf46851973d38ed72a78a9a2a38145))
      (.leaf 0x1d6964c58b9))) (.fork (.fork (.fork (.leaf 0xae36b87)
      (.leaf 0x19345f497d15f3145f5165175431d01f3d74f493af4e973a04bc5)) (.leaf 0x1c0153c5475))
      (.fork (.fork (.leaf 0x190b373cd5b) (.leaf 0x1a11329ca9f)) (.leaf 0x74d1bcc69911f44230c51))))
      (.fork (.fork (.fork (.fork (.leaf 0x4dcd371) (.leaf 0x19405f615bd4918eab29c8919))
      (.leaf 0x14f14e452d9)) (.fork (.fork (.leaf 0x17cd3234be3) (.leaf 0x62916624664a95))
      (.leaf 0x2e5ba88ea11))) (.fork (.fork (.fork (.leaf 0x11ad24f48ed) (.leaf 0x13584d39344))
      (.leaf 0x1d7f59e55e9)) (.fork (.leaf 0x1aa53dacecd) (.leaf 0x124048d916734888ea)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a54a93) (.leaf 0x1c0c6a90c9b))
      (.leaf 0x18b14115029)) (.fork (.fork (.leaf 0xc8d2c94a2b)
      (.leaf 0x3b2ca9e24c08cd22ec143041c0c1)) (.leaf 0x2e595f657c5))) (.fork (.fork (.fork
      (.leaf 0x7045c0d) (.leaf
      (words [0xce2e98b1c2c44143, 0xd473210c782f40b, 0x1cf623a54df837b, 0xa43210be42cd01f4,
      0x38e4e3138245f50c, 0x2d4f5512539a4e61, 0x64d17c45ed965157]))) (.leaf 0x190d535545d)) (.fork
      (.fork (.leaf 0x15bd3534d43) (.leaf 0x2e5940c501f)) (.leaf 0x192a5f0938a3d48b1b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x45fd179) (.leaf 0x57015be56f15ba)) (.leaf 0x1d7f49051ad))
      (.fork (.fork (.leaf 0x491cca5) (.leaf 0x572902934f4920)) (.leaf 0x2e617065bfb))) (.fork
      (.fork (.fork (.leaf 0xb2f271c8b9) (.leaf 0x56e8ebf3ac8923)) (.leaf 0x1a9f598d5cf)) (.fork
      (.fork (.leaf 0x15c53af4ea9) (.leaf 0x1030)) (.leaf 0x193664b19224634bee))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37ecdf5) (.leaf 0x13904300f5837c09b8)) (.leaf 0x2e63436d0bd))
      (.fork (.fork (.leaf 0x5f04b1b) (.leaf 0x1a134664aa82a98a8f)) (.leaf 0x1bb7693da13))) (.fork
      (.fork (.fork (.leaf 0x5e1c107) (.leaf 0x64a97c24e28f52)) (.leaf 0x2cf154254eb)) (.fork
      (.fork (.leaf 0x1d5d3794d77) (.leaf 0x6e15173)) (.leaf 0x6f31bc26ee0ed12a70934)))) (.fork
      (.fork (.fork (.fork (.leaf 0x57555d1)
      (.leaf 0x166456f14f1517117f45b8f493a54de13518d442f60b1129dca67292c9b7))
      (.leaf 0x1a9d4e552ff)) (.fork (.fork (.leaf 0x75fcca7) (.leaf 0x62c95d14c0d01f))
      (.leaf 0x57614704c210383b40931))) (.fork (.fork (.fork (.leaf 0x5784941)
      (.leaf 0x275e97da48e3dd8f74)) (.leaf 0x19035e6572f)) (.fork (.leaf 0x28a53d54f2d)
      (.leaf 0x2cf6b3b1385))))))

/-- A part of `db8_80`. -/
def db8_80_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b5) (.leaf 0x6450b0b))
      (.leaf 0x16654315011)) (.fork (.fork (.leaf 0x1d73270c941)
      (.leaf 0x684d3004bf8ecb2a3ca482504932249c8c3)) (.leaf 0x2a0b5f157a3))) (.fork (.fork (.fork
      (.leaf 0x6a7da9d) (.leaf 0x5f116584e30bd92ea4145)) (.leaf 0x17995335457)) (.fork (.fork
      (.leaf 0x4e44def) (.leaf 0x407cede3b50937)) (.leaf 0x62a17404c211a03b40a99)))) (.fork (.fork
      (.fork (.fork (.leaf 0x42d50b3) (.leaf
      (words [0x1226f09aa247891c, 0xdec3788bdf2c70b, 0x3450bd42dcf4f37d, 0x553c539b4e353814,
      0x9235f1567659ad5c, 0xb396cdd64d5]))) (.leaf 0x1a6347cd199)) (.fork (.fork
      (.leaf 0xebf2fbcba9) (.leaf 0x1c0d68751732a540c1)) (.leaf 0x1d817065b83))) (.fork (.fork
      (.fork (.leaf 0xa85c127) (.leaf 0x15c1407d0112f68127)) (.leaf 0x193159655c5)) (.fork (.fork
      (.leaf 0x12f53af4e95) (.leaf 0x1c17)) (.leaf 0x26f09b226a08ed23088b8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35b4d6b) (.leaf 0xb3b1385)) (.leaf 0xa8150b7)) (.fork (.fork
      (.leaf 0x15d92a64a71) (.leaf 0x27386fc9bc96a55a8e597965858bd5d9465cf4e3b34a9a2a60a9405140c1))
      (.leaf 0x2a2d652590b))) (.fork (.fork (.fork (.leaf 0x52dc107) (.leaf 0x1934649cbf3))
      (.leaf 0x1d7f544d47b)) (.fork (.fork (.leaf 0x1a8f379cd65) (.leaf 0x130c3b50941))
      (.leaf 0x1d6e7019a9e4318c8f)))) (.fork (.fork (.fork (.fork (.leaf 0x51b5469)
      (.leaf 0xb9619305f395bd4e2d0293238bcf2f10ba6)) (.leaf 0x17af4ddd2eb)) (.fork (.fork
      (.leaf 0x6eccc3d) (.leaf 0xb96aa0ea29a5d691ba19e80d9ece6ff9a965f194f6))
      (.leaf 0xd4234e0d1a34408cf))) (.fork (.fork (.fork (.leaf 0x51ac92d)
      (.leaf 0x75ddc196f25a624c5d300491924447c8ecb382cdbd315ca4b23148bb050c0c1))
      (.leaf 0x2cf159c5653)) (.fork (.leaf 0x74d4ee1) (.leaf 0x7071c124c2cd6c2a70934)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f54bd1) (.leaf 0x190e641102b2fb891e))
      (.leaf 0x1a1b410d02f)) (.fork (.fork (.leaf 0x10392a64a49) (.leaf 0x9769a9e4e609bf2604933))
      (.leaf 0x1be1642d8a9))) (.fork (.fork (.fork (.leaf 0x973e5cb) (.leaf 0xc8e2f10ba6))
      (.leaf 0x1a8d539d469)) (.fork (.fork (.leaf 0x174f35dcd51) (.leaf 0x598c9c0))
      (.leaf 0x3b78ed43b28ba7)))) (.fork (.fork (.fork (.fork (.leaf 0x4b892e0)
      (.leaf 0x6ab1aaa6aa1aa4)) (.leaf 0xb955237)) (.fork (.fork (.leaf 0x15c32fccbd9)
      (.leaf 0xff32a54a7729c80c1)) (.leaf 0x2fbf75ddd6d))) (.fork (.fork (.fork
      (.leaf 0xe0b274c8cf) (.leaf 0xbefee57)) (.leaf 0x1c0b598d5dd)) (.fork (.leaf 0x19033cacebd)
      (.leaf 0xbf02e58b3c12373260b30))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b84edf)
      (.leaf 0x5f897d83530914)) (.leaf 0x53e5173)) (.fork (.fork (.leaf 0x1b832a8ca99)
      (.leaf 0x75f9a1b465c8cd22ec0c1)) (.leaf 0x1d656a55a1d))) (.fork (.fork (.fork
      (.leaf 0x6a4c143) (.leaf 0xb3b123b)) (.leaf 0x179958d55bf)) (.fork (.fork
      (.leaf 0x28a137bcdc3) (.leaf 0x5d2d5e92aa49c1)) (.leaf 0x120e48111fa3fcc8ea)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5e4d791) (.leaf 0x1462516117429b0a6a)) (.leaf 0x75fd313)) (.fork
      (.fork (.leaf 0xea134e4d11) (.leaf 0x1d6364d18b35f494f653c14ec539947d517d4592fa0aa4))
      (.leaf 0x59714f44e310bc3d509b9))) (.fork (.fork (.fork (.leaf 0x18a524b4923)
      (.leaf 0xc4cdd7f7038ca0)) (.leaf 0x1b855d35743)) (.fork (.leaf 0x2fcf3ddcf63)
      (.leaf 0x4c291a240e8ed235a8a9a24c80c1))))))

/-- A part of `db8_80`. -/
def db8_80_114 : Bank ℕ :=
  .fork db8_80_112 db8_80_113

/-- A part of `db8_80`. -/
def db8_80_115 : Bank ℕ :=
  .fork db8_80_111 db8_80_114

/-- A part of `db8_80`. -/
def db8_80_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23b48eb) (.leaf 0x15ba4ba901a3ac8919))
      (.leaf 0x138342ccfff)) (.fork (.fork (.leaf 0x1a1324cc929)
      (.leaf 0x75fdd777079c1c6e0dab149192442aa0aa6250093e24c48cd22ec0c1)) (.leaf 0x1d3d5e6574f)))
      (.fork (.fork (.fork (.leaf 0x62e58b3)
      (.leaf 0x2cf064b57cf5f257c25ee966b3214bd82f10ba62c70b1229a09c0)) (.leaf 0x2e4f4e5d38d))
      (.fork (.fork (.leaf 0x10bb37acd19) (.leaf 0x130c3b50d77)) (.leaf 0x92224608bb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3d84f5f) (.leaf 0xb39d665594cc7b2f78bdc)) (.leaf 0x598d17b))
      (.fork (.fork (.leaf 0x24892ce4ad5)
      (.leaf 0x2fccbf1ae64b98ae5eb935d877035ab153c1197437d0b63508d402a389ac))
      (.leaf 0x25f36acda59))) (.fork (.fork (.fork (.leaf 0x1d33) (.leaf 0x53fd4f5320cbd1))
      (.leaf 0x17c959855c1)) (.fork (.fork (.leaf 0x2e63382cded) (.leaf 0xed5))
      (.leaf 0x646190e641102b2fb891e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3238c8c)
      (.leaf 0x5f317c2460cbe2)) (.leaf 0x1c17436503b)) (.fork (.fork (.leaf 0x4c0ca95)
      (.leaf 0xede2a7c936)) (.leaf 0x1d4b642d8b3))) (.fork (.fork (.fork
      (.leaf 0x2a24a88aa20a87aa1c) (.leaf 0x19204e00f48)) (.leaf 0x1bf1539d477)) (.fork (.fork
      (.leaf 0x18b135dcd5b) (.leaf 0x5ee974d5cf4d6f2a90a74)) (.leaf 0x62c98a8627918c4090bef))))
      (.fork (.fork (.fork (.fork (.leaf 0x4d6d359) (.leaf 0xbf3afccbf22fc6))
      (.leaf 0x14e74e0d2d7)) (.fork (.fork (.leaf 0x5cecbe9) (.leaf 0x2a54941))
      (.leaf 0x2e5ba2ee8a9))) (.fork (.fork (.fork (.leaf 0x43249c1) (.leaf 0x1bc06ef9bbc36ccd6d))
      (.leaf 0x1d71598d5e9)) (.fork (.leaf 0x1a993d64ecd) (.leaf 0x10d84338ffd3460a48)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71) (.leaf 0x74e9bd247e8c5b))
      (.leaf 0x17c942fd01f)) (.fork (.fork (.leaf 0xbd929c4a2b) (.leaf 0x1d3a6f491fa))
      (.leaf 0x2cf55f657b7))) (.fork (.fork (.fork (.leaf 0x7005bfb)
      (.leaf 0xbf02e58b3c123c48e8b30)) (.leaf 0x17dd5435459)) (.fork (.fork (.leaf 0x14e7378cd3d)
      (.leaf 0x407c0c1)) (.leaf 0x190a5e88b01)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45d117245c116e) (.leaf 0x520147e51f147a)) (.leaf 0x75851ab)) (.fork (.fork
      (.leaf 0x4784c41) (.leaf 0x686d8a462898a057815cf57215c235bcbdf)) (.leaf 0x2cf17045bf3)))
      (.fork (.fork (.fork (.leaf 0xa9b24cc8bb)
      (.leaf 0x19315f1d7c459913964bd117f3afceb537e0be427009b7248c915)) (.leaf 0x1a8b594d5d1))
      (.fork (.fork (.leaf 0x14f13d4cea1) (.leaf 0x1d76)) (.leaf 0x599965c594917f2f68a72)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x379cde5) (.leaf 0xbf3efc53d889c1))
      (.leaf 0x2ce7431d0b3)) (.fork (.fork (.leaf 0x5cfca9b) (.leaf
      (words [0x3e24b08cd22ec0c1, 0x4aa82a98a9f25009, 0xb70ecb35d4d6d359, 0x44c511973dc8f703,
      0xd7f75dd35c4d1934, 0x9231]))) (.leaf 0x2fbf64fd935))) (.fork (.fork (.fork (.leaf 0x1667)
      (.leaf 0x14ff53d4a69)) (.leaf 0x2cdd53c54e7)) (.fork (.fork (.leaf 0x1c0f37fcd69)
      (.leaf 0x3131761dd77706daa5686d94c651902f3d98a98)) (.leaf 0x17905e1977c3ad4912)))) (.fork
      (.fork (.fork (.fork (.leaf 0x57055bd) (.leaf 0x5f4966259755cb56ed4494e292d945ccf622f88bc4))
      (.leaf 0x1a554d3d305)) (.fork (.fork (.leaf 0x7584c85) (.leaf 0x1c0464d18a92fcca9f05140c3))
      (.leaf 0x57414684c010303b20927))) (.fork (.fork (.fork (.leaf 0x575492b)
      (.leaf 0x271a9685d346f31a6447d0c563150b0b23148bb)) (.leaf 0x2fcf59f5663)) (.fork
      (.leaf 0x9d0cf5f) (.leaf 0x2a2ca88936d3740b00))))))

/-- A part of `db8_80`. -/
def db8_80_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49a9) (.leaf 0x189e4bf91963b18a95))
      (.leaf 0x58ed013)) (.fork (.fork (.leaf 0x1c192744931) (.leaf
      (words [0x2c24a88cd230c8bb, 0x4d753580c542a3c9, 0x84d3004918ec836f, 0x76f31b8369d1a646,
      0x72674ddd347065be, 0xc4c6]))) (.leaf 0x28c35f9d799))) (.fork (.fork (.fork (.leaf 0x6a3da8b)
      (.leaf 0x2cdd596d65345f4b13)) (.leaf 0x1671542544b)) (.fork (.fork (.leaf 0x4da4dc7) (.leaf
      (words [0xd737e0d512a90aa2, 0x519743550ca3d88e, 0xa2d4f64e6930548f, 0x975b1aaa6a91aa26,
      0x1d7]))) (.leaf 0x57195bc4b8917a3aa8a77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x423908c4229088) (.leaf
      (words [0x4826f09b4247891c, 0xca52f7cb242c70a, 0x2dd0113ff4f4f37b, 0xb571539b4e350c54,
      0x935648d7e259d966, 0xb375]))) (.leaf 0x1949490518d)) (.fork (.fork (.leaf 0xe952f14ba7)
      (.leaf 0xc4cdd7c75e9aa95f6131448f11ad4344f683b70aa82a98a72250093e24508b9))
      (.leaf 0x1d73700db83))) (.fork (.fork (.fork (.leaf 0xa284145)
      (.leaf 0x5f357c259955ba4e592f43d70ebf3ad49ad)) (.leaf 0x191559355c5)) (.fork (.fork
      (.leaf 0x11fb3cace8b) (.leaf 0x1319)) (.leaf 0xae1aa1ea2d90cf32589c6))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x358cd5f) (.leaf 0x1d784c4cd742a9093c)) (.leaf 0xa2d50cf))
      (.fork (.fork (.leaf 0x15112ce4a67) (.leaf
      (words [0x9f2a38a48249c0c1, 0x90303b20ca62ce4a, 0x9051f7465d17d423, 0x651d146e4d793004,
      0xcfe9d7e73c698567, 0x2]))) (.leaf 0x2a0d64c590b))) (.fork (.fork (.fork (.leaf 0xc4cb130)
      (.leaf 0x11833accd4b)) (.leaf 0x1d6953c547b)) (.fork (.fork (.leaf 0x1a5b36ccd63)
      (.leaf 0x1d635eed173)) (.leaf 0x1d687001a984300c83)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5129448) (.leaf 0xb9657ce4e2d0b63238bd82f10ba6)) (.leaf 0x17414c252eb)) (.fork
      (.fork (.leaf 0x6a94c99) (.leaf 0x31336a9566e40bcf662a3c9c9)) (.leaf 0x29c8a6829288bb)))
      (.fork (.fork (.fork (.leaf 0x5144913) (.leaf 0x7065ab3684d0de4371031))
      (.leaf 0x2b73596d647)) (.fork (.leaf 0x1c0d3daced7) (.leaf 0x1aae6a91303)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e78b9c) (.leaf 0x25f29228f772ce89d2))
      (.leaf 0x1939432d029)) (.fork (.fork (.leaf 0x3b7caa7)
      (.leaf 0x75cd8b95f497ce4c0d0c835dc941)) (.leaf 0x1a9d64d589f))) (.fork (.fork (.fork
      (.leaf 0x1d867611d827601d7e) (.leaf
      (words [0xee2fb0bd9247891c, 0x502b401cdef3544b, 0x175459512538b4b6, 0x85e6565b572d5ba5,
      0xb7464ad7c55ea97a, 0x2]))) (.leaf 0x1941542545f)) (.fork (.fork (.leaf 0x166b37e4d45)
      (.leaf 0xbe5)) (.leaf 0xaa22a60a8e2920a2b)))) (.fork (.fork (.fork (.fork (.leaf 0x48e5237)
      (.leaf 0x64999246489920)) (.leaf 0xadb5215)) (.fork (.fork (.leaf 0x14f1320cbd1)
      (.leaf 0x6504a982a540c1)) (.leaf 0x2cf175e5d5b))) (.fork (.fork (.fork (.leaf 0xd6b24cc8cf)
      (.leaf 0x15ba3afceb2)) (.leaf 0x1bfb59655db)) (.fork (.leaf 0x17bb3d2ceb5)
      (.leaf 0x9d1a73c9cc91f73148aea))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b54ed3)
      (.leaf 0x192c6488bee)) (.leaf 0x14c747dd175)) (.fork (.fork (.leaf 0x1a612ba4a8f)
      (.leaf 0x194849192444900e0b24708cd)) (.leaf 0x1c1b6acda13))) (.fork (.fork (.fork
      (.leaf 0x68440c1) (.leaf 0x48dd0da433cffd3494a4a)) (.leaf 0x1743576d5bd)) (.fork (.fork
      (.leaf 0x86a4df9) (.leaf 0x1454)) (.leaf 0x2c28b002bd8a4b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59c566f) (.leaf 0xbefee58b3c193543510d24314f663260a4b)) (.leaf 0x1d2f4d6d319))
      (.fork (.fork (.leaf 0x2e553274c85) (.leaf 0x1ab33584a91)) (.leaf 0x164e53989ad))) (.fork
      (.fork (.fork (.leaf 0x17a7265c915) (.leaf 0xd7835b8d64)) (.leaf 0x1aa55f55739)) (.fork
      (.leaf 0x2e5d3db4f59) (.leaf 0xbc42e98b9c28a88c2))))))

/-- A part of `db8_80`. -/
def db8_80_118 : Bank ℕ :=
  .fork db8_80_116 db8_80_117

/-- A part of `db8_80`. -/
def db8_80_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d4931) (.leaf 0x14fe4e590c63d789bf))
      (.leaf 0x14e742c5009)) (.fork (.fork (.leaf 0x1b8324ec931) (.leaf
      (words [0xbb050c12504200c1, 0x892c24a88cd230c8, 0xaa4a8f271c94124c, 0x63804d7235acd602,
      0x24743410393b20ec, 0xe5aa94c353004bf9, 0x1d8175]))) (.leaf 0x289d5efd799))) (.fork (.fork
      (.fork (.leaf 0x650593f) (.leaf
      (words [0x2a27009b626d0143, 0x8be32f7cbd82e98a, 0xa54dec3790d38320, 0x7517945c515138c3,
      0x66b57054fc53d54e, 0x897d45f257c25ee9, 0xb952cf164d592a64]))) (.leaf 0x163d5355449)) (.fork
      (.fork (.leaf 0x12393804d25) (.leaf 0x1a1d51a531440c4edc250093e))
      (.leaf 0x51714524b5916e3a78a67)))) (.fork (.fork (.fork (.fork (.leaf 0x404d011)
      (.leaf 0x1029351cbd4)) (.leaf 0x17a34825185)) (.fork (.fork (.leaf 0x2e4f2c9cb1d)
      (.leaf 0x465d0b722ec0c1)) (.leaf 0x2e5d6a95a95))) (.fork (.fork (.fork (.leaf 0x971c109)
      (.leaf 0x17d25f391853d20eb53544be82f909ad)) (.leaf 0x17db59d55bf)) (.fork (.fork
      (.leaf 0x10b33d2ce83) (.leaf 0xc2)) (.leaf 0xad9a9fea2590b5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x34e4d37) (.leaf 0x2e62b3e92413288b3a)) (.leaf 0x9c9508f)) (.fork (.fork
      (.leaf 0x14732a6ca69) (.leaf 0x5ce546a51914565140be92f54a95)) (.leaf 0x1d7f65358b3))) (.fork
      (.fork (.fork (.leaf 0xb3fecfb) (.leaf
      (words [0x9737bcbe52f64bc5, 0x101f404cf5d3acce, 0x1253974e350ca432, 0x3572d5ba53ad45e5,
      0x64ad7c]))) (.leaf 0x1c175445473)) (.fork (.fork (.leaf 0x1927379cd5b)
      (.leaf 0x6844aa429d092a)) (.leaf 0x1d3a6f49a6a47e8c5d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e1d381) (.leaf 0xebd3a54e8b)) (.leaf 0x161f4d3d2e1)) (.fork (.fork
      (.leaf 0x62dcbf3) (.leaf 0x173d3b7ca95)) (.leaf 0x2e4db396cdb))) (.fork (.fork (.fork
      (.leaf 0x124127448eb) (.leaf 0x1bca69651f23b2cc563150a4b24a48bb)) (.leaf 0x28a15985633))
      (.fork (.leaf 0x6ef4ed7) (.leaf 0x167859b92e33500a70)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2aa4aa3) (.leaf 0x5e417863acc912)) (.leaf 0x644d029)) (.fork (.fork
      (.leaf 0xd6b2a6ca37) (.leaf 0x18b262a189e46310242fc8bf0)) (.leaf 0x2fc35f6d7d1))) (.fork
      (.fork (.fork (.leaf 0x74f5d3b) (.leaf 0x17c1)) (.leaf 0x19155385463)) (.fork (.fork
      (.leaf 0x15e935e4d47) (.leaf 0x923)) (.leaf 0x193a5f4939a3d88b25)))) (.fork (.fork (.fork
      (.fork (.leaf 0x46891a0) (.leaf 0x166a5991662)) (.leaf 0x9ce51f7)) (.fork (.fork
      (.leaf 0x136f319cbc7) (.leaf 0x5d091a12a5491f23ac0c1)) (.leaf 0x3133705dc0f))) (.fork (.fork
      (.fork (.leaf 0xbef247c8c5) (.leaf
      (words [0xac26a89a824508eb, 0xbce29a0a6626d09, 0x438c8431e0bdb2f4, 0x9401ce9f3a0cd5b3,
      0x24446350c142cd02, 0x115c5518d4554e1d, 0x5f817bb5cb565159, 0x74652193f64c5923,
      0x2e62b376b]))) (.leaf 0x1aa559c55cf)) (.fork (.fork (.leaf 0x165d3d54eab) (.leaf 0xf68))
      (.leaf 0x1a9c6a49a884664a8e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e9e)
      (.leaf 0xdf837b8de4)) (.leaf 0x12eb460d165)) (.fork (.fork (.leaf 0x62c4aa3)
      (.leaf 0xbf32fc6761dc197015bf26a29a13465d0df2a68a90)) (.leaf 0x1bfd6a55a13))) (.fork (.fork
      (.fork (.leaf 0x17d7) (.leaf
      (words [0xbe26a091423b48b9, 0x4df63790d56323c9, 0xd98f493ad4eab3a5, 0xf459d01f4044f683,
      0x65a4e5538d48dd17, 0x17cf5efd6645981]))) (.leaf 0x2e4f53fd4f5)) (.fork (.fork
      (.leaf 0x1d7337e4d77) (.leaf 0xa77)) (.leaf 0x74d1d2a7480edd2a9893e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x162e58b162a58a1626) (.leaf 0x15bc53c545c45cd0133a54a6727009ac))
      (.leaf 0x6add303)) (.fork (.fork (.leaf 0x2757329cc55)
      (.leaf 0x7605c0f6e0d94849192443fd4a9e2a70a4b27449c924708bb))
      (.leaf 0x578947a4c490423b6893d))) (.fork (.fork (.fork (.leaf 0x598c9bd)
      (.leaf 0x275e97da48e3da0f66)) (.leaf 0x192b5f0d72d)) (.fork (.leaf 0x2b733d4cf3f)
      (.leaf 0xb98ae584e44dec2c709b4))))))

/-- A part of `db8_80`. -/
def db8_80_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9c1) (.leaf 0x5f892423dc8b3b))
      (.leaf 0x5e7d01f)) (.fork (.fork (.leaf 0x274326fc981)
      (.leaf 0x3b54d6a35a0a48250493123a80c1)) (.leaf 0x2a115f1d7a3))) (.fork (.fork (.fork
      (.leaf 0x1bba6ee1bb66ed1bb2) (.leaf 0x2fb0be22f10ba6)) (.leaf 0x17bb53ad455)) (.fork (.fork
      (.leaf 0x147735bcd3d) (.leaf 0x2cf17045c06650566f572d50d51cd23745f4c9c2fb8a9a))
      (.leaf 0x62d174c4c511ac3b70aa3)))) (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4)
      (.leaf 0xb98ee5ba8ad5c14dc1208430501f4044def3208bda292ca2a26c891522e0143))
      (.leaf 0x1aa548f5199)) (.fork (.fork (.leaf 0xf73328cba9) (.leaf 0x7034a9523b40c1))
      (.leaf 0x24857045bb3))) (.fork (.fork (.fork (.leaf 0x2b93)
      (.leaf 0x652192d5f8972d59ad63e57051854044ebf3aace953a2cbee26b491c24548eb))
      (.leaf 0x1935598d5cb)) (.fork (.fork (.leaf 0x13973d7ce97) (.leaf 0x1ab7))
      (.leaf 0xf5c3d48f483a34ba6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35e4d77)
      (.leaf 0x2e67b9750c1)) (.leaf 0xa8650cb)) (.fork (.fork (.leaf 0x16392be4a77)
      (.leaf 0x2a5092c23348bb041c0c1)) (.leaf 0x2b7964bd915))) (.fork (.fork (.fork (.leaf 0x1507)
      (.leaf 0x64d193264ad7cc4bd11753af0e953a0cbce2f10a662704923)) (.leaf 0x248b544d4af)) (.fork
      (.fork (.leaf 0x1aa337ecd65) (.leaf
      (words [0x762a68a9825000c1, 0x8f703b70ecb35e0d, 0x1f13144c011733dc, 0x6ad17d85d0d5d95,
      0xd777065c0c6fc9bf, 0x75fd]))) (.leaf 0x3158c4c3108ba9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14d053394cc53294c8)
      (.leaf 0xb9619345f395bb53fd38b4e0d02934f4c8e2fb8bdf2f60bc72e98a2d)) (.leaf 0x18a14c052f7))
      (.fork (.fork (.leaf 0x704cc9b) (.leaf 0xc4c5c1965218ae627d199407cca5249c8bb))
      (.leaf 0x56f14544bb101c3ad0913))) (.fork (.fork (.fork (.leaf 0x539c9a9)
      (.leaf 0x6f25a624c5cecb36f4a3523148bb050c125041c0c1)) (.leaf 0x2e5d59c5659)) (.fork
      (.leaf 0x1d7f3ddcedf) (.leaf 0x7609d784c54d742a9093c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2fa4be5) (.leaf 0x2b68a8010b331e09a8)) (.leaf 0x1aa5433d031)) (.fork (.fork
      (.leaf 0x10b32c4ca4b) (.leaf 0x1d817591ab36aa5a1b4c012fe465d0293b20ec62aa4a8f2504927))
      (.leaf 0x1be764558af))) (.fork (.fork (.fork (.leaf 0x275e9d7275a9d62756)
      (.leaf 0x64699145e8d5cb56ed45d51650114024bd9)) (.leaf 0x1a9553c546d)) (.fork (.fork
      (.leaf 0x17a3373cd51) (.leaf 0x75e5aa4684594062c18a65d0546446650382a60a8e24c491c))
      (.leaf 0x148051d946c45d0bd1)))) (.fork (.fork (.fork (.fork (.leaf 0x4c15303)
      (.leaf 0x9212482920247c)) (.leaf 0xbf1d241)) (.fork (.fork (.leaf 0x16273154bdf)
      (.leaf 0x598d5d54664a95)) (.leaf 0x2b979d7e72d))) (.fork (.fork (.fork (.leaf 0x3d349af)
      (.leaf 0x130d3b540c1)) (.leaf 0x1c0d59c55dd)) (.fork (.leaf 0x692cec7)
      (.leaf 0x2fceb99acfe4904ca6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d38f4c3d28f48)
      (.leaf 0xa7229a0a4a)) (.leaf 0x15d94685179)) (.fork (.fork (.leaf 0x1c0d2cc4a99)
      (.leaf 0x2aa493622ec0c1)) (.leaf 0x1d7f6ad5a1b))) (.fork (.fork (.fork (.leaf 0x6f1c0c1)
      (.leaf
      (words [0xe53740c8329a491e, 0x8f343ad4e953a2cd, 0x5fd01f3d78f4a3cf, 0x1482920047f91fc4,
      0x4f153ad45c514138, 0xa99235f0972d5991, 0xada2a04a7fa89664, 0x2b6a]))) (.leaf 0x17a358fd5bf))
      (.fork (.fork (.leaf 0x28c13824dc3) (.leaf 0x5d00937)) (.leaf 0x14de53514ca401cbce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5f257c3)
      (.leaf 0x2e6264b55c553d538c45fcf723d98f4b3a54dec2f68b1c29c89b4247891c))
      (.leaf 0x28af4e5d365)) (.fork (.fork (.leaf 0xf493784d0f)
      (.leaf 0x1ab362cd3144c0d01f3b70d5f2a7c93e24dc0c1)) (.leaf 0x166253e89c1))) (.fork (.fork
      (.fork (.leaf 0x18f9260491d)
      (.leaf 0xae52b8e9d7e724761dab16a49a746985a13491d1f647d10312a38926)) (.leaf 0x1c015f25747))
      (.fork (.leaf 0x11ad4114ff5) (.leaf 0x135e47d908e36f8c56))))))

/-- A part of `db8_80`. -/
def db8_80_121 : Bank ℕ :=
  .fork db8_80_119 db8_80_120

/-- A part of `db8_80`. -/
def db8_80_122 : Bank ℕ :=
  .fork db8_80_118 db8_80_121

/-- A part of `db8_80`. -/
def db8_80_123 : Bank ℕ :=
  .fork db8_80_115 db8_80_122

/-- A part of `db8_80`. -/
def db8_80_124 : Bank ℕ :=
  .fork db8_80_108 db8_80_123

/-- A part of `db8_80`. -/
def db8_80_125 : Bank ℕ :=
  .fork db8_80_93 db8_80_124

/-- A part of `db8_80`. -/
def db8_80_126 : Bank ℕ :=
  .fork db8_80_62 db8_80_125

/-- The clauses of the refutation of the board 8_80. -/
def db8_80 : Bank ℕ :=
  db8_80_126

end RACatalog.S4N0.RA2997
