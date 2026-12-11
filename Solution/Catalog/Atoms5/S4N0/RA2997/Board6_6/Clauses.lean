/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_6 of $2997_{3013}$

The board of the chart 6 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_6.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_6. -/
def board6_6 : Board :=
  ⟨34,
    (words [0x2842108410842101, 0xc6110c6110c6110c, 0x820a086110c6110, 0x7bdef7ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bdeb5ad, 0x3def7bdef7bdef7b,
        0x7ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bdeb5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef7ad6b, 0xf7bdef7bdef7bde,
        0x841906306d6b5ad, 0x8c637bdef7bdef21, 0x5ad6b40c637bdef1, 0x4211ef78c831826b,
        0x6318def7bdef7bc8, 0xc131ad6b5ad0f7bc, 0x10847bdef7bde418, 0x40c637bdef7bdef2,
        0x318c6098c8b5ad6b, 0x84211ef7bdef7bc6, 0xd6b5ad0f7bdef7bc, 0x8c637bde304c641a,
        0x210847bdef7bdef1, 0x320c8b5ad6b43def, 0x6318def7bc631826, 0xc24211ef7bdef7bc,
        0x8c1378def23def7b, 0xfffffffffffffff9, 0xf7bdef1bffffffff, 0xffffe6098de37bc8,
        0xffffffffffffffff, 0x8def23def7bc4fff, 0xffffffffff84c637, 0xf0bfffffffffffff,
        0xffffc6f791ef7bde, 0xffffffffffe63183, 0xbdef7bc6ffffffff, 0x98c137ffff1bde47,
        0xffffffffffffffff, 0x6f791ef7bdef1bff, 0xfffffe6098dffffc, 0xbc4fffffffffffff,
        0x7ffff1bde47bdef7, 0xfffffffffff84c63, 0xef7bdef0bfffffff, 0x3ffffffffcdef23d,
        0xfffffffffffe6318, 0x7bc8f7bdef7bc6ff, 0xf98c137ffffffff3, 0xef1bffffffffffff,
        0xffffcdef23def7bd, 0xffffffe6098dffff, 0x7bdef7bc4fffffff, 0x37ffffffff37bc8f,
        0xffffffffffff84c6, 0xde47bc6f7bdef0bf, 0x83ffffffffffffff, 0x7bc6ffffffffe631,
        0xffffff791ef1bdef, 0xff98c137ffffffff, 0xc6f7bdef1bffffff, 0xfffffffffffde47b,
        0xfffffffe6098dfff, 0xf791ef1bdef7bc4f, 0x637fffffffffffff, 0xdef0bffffffff84c,
        0xffffffc8f78def7b, 0x183fffffffffffff, 0x37bdef7bc6fffe63, 0xffffffffffff23de,
        0xfff98c137fffffff, 0xfc8f78def7bdef1b, 0xffffffffffffffff, 0xf7bc4fffe6098dff,
        0xfffffff23de37bde, 0xc637ffffffffffff, 0xbc6f7bdef0bfff84, 0xfffffffffffd1ef1,
        0x3183ffffffffffff, 0xf47bc6f1bdef7bc6, 0xffffffffffffffff, 0xbdef10c137ffffff,
        0xffffffd1ef1bc6f7, 0xffffffffffffffff, 0x98df]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x1e80000000000, 0x0, 0x0, 0x78400000, 0x0, 0x0, 0x1e02, 0x0, 0x780004000000000,
        0x0, 0x0, 0x1e000020000, 0x0, 0x1400000000000000, 0x380000])⟩

/-- A part of `db6_6`. -/
def db6_6_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0xaf3e92ba4867ba36e4125))
      (.fork (.leaf 0x27cf3504d1f) (.leaf 0x252b3ec890c))) (.fork (.fork (.leaf 0x349c92b)
      (.leaf 0x99a0fc42f3ca7d249891d)) (.fork (.leaf 0x2a6f99d6667) (.leaf 0x0)))) (.fork (.fork
      (.fork (.leaf 0x3eecfb7) (.leaf 0x24f73a64bed2ed0947245c90c)) (.fork (.leaf 0xa45cfcf)
      (.leaf 0xa46a51d3ef0fba2fbc920))) (.fork (.fork (.leaf 0x266b2a1ca69)
      (.leaf 0x25289434fba3ec0d1c3420bbe243411d)) (.leaf 0x94a251e9450fad2ec0908)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2ed4bb3) (.leaf 0xfbc3470d082f00922246090e)) (.fork (.leaf 0xa48ce9b)
      (.leaf 0x2bcda9ee669945cfc53498bdb2a14a6924f490a))) (.fork (.fork (.leaf 0x291924f4927)
      (.leaf 0xa4467ce9ef27ba9eccfc53ef0fb23a3cd123420bc829e8145)) (.leaf 0x2a799f3e7bf))) (.fork
      (.fork (.fork (.leaf 0x93dc11b) (.leaf 0x2bcf3f14fba3eb8e903440bef)) (.fork
      (.leaf 0x2919949650d) (.leaf 0x27d33470920))) (.fork (.fork (.leaf 0x26552f14bbb)
      (.leaf 0x94a251e3ef0d263448d082f00bbe2460916)) (.leaf 0x251c9448fb1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x24ac929)
      (.leaf 0xa9e692ba4729129f4a7bf9eea7b399c8fc63f10fba3a14dbb3470bc8248811b)) (.fork
      (.leaf 0x99ece95) (.leaf 0x291ca448fce3f14bb4246090e))) (.fork (.fork (.leaf 0x265f249c913)
      (.leaf 0x291c9f226749480a90)) (.leaf 0x29139efe7b5))) (.fork (.fork (.fork (.leaf 0x99ce671)
      (.leaf 0x2bcfa48e7ce99f4fc73a64d122ef8918)) (.fork (.leaf 0x2671948e4f9)
      (.leaf 0x27d23ee8d1c))) (.fork (.fork (.leaf 0x29232a6ca7b)
      (.leaf 0x2bcd94acfae3418a9b24f4909)) (.leaf 0xfae3418bb2297890a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3454d0f) (.leaf 0xd1c3420bc82ed0920243011d)) (.fork (.leaf 0x99c4fb7)
      (.leaf 0x267c3f3cfba))) (.fork (.fork (.leaf 0x3a64a9f) (.leaf 0xaf3652b9484bb3))
      (.leaf 0xd263470d123420c5b))) (.fork (.fork (.fork (.leaf 0x99f212c841)
      (.leaf 0xa9e652b945cfae3a14d062a18932)) (.fork (.leaf 0x27c1999e657) (.leaf 0x27d7995c913)))
      (.fork (.fork (.leaf 0x2a6f2f8cbd9) (.leaf 0x94acfc43ec8fb13474bbe))
      (.leaf 0xa9c692ba486912999cd28349ca8529e8a67)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x245c913) (.leaf 0x292ba46a91399d25173ee8920243011d)) (.fork (.leaf 0x948ce8f)
      (.leaf 0x94ae51e3ee8d09))) (.fork (.fork (.leaf 0x24f7244c909) (.leaf 0x9f3cfc4))
      (.leaf 0x2a7b99ee669))) (.fork (.fork (.fork (.leaf 0x940a500)
      (.leaf 0x93dcfc43ec0fae3a64d08245890e2430143)) (.fork (.leaf 0x266194364f9)
      (.leaf 0x9984a69))) (.fork (.fork (.leaf 0x27bb2a14a73) (.leaf 0x9f3a67a3a64d27))
      (.leaf 0x9f527ca9f00fc12f20920)))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc9)
      (.leaf 0x24f9049411b)) (.fork (.leaf 0x9474faf) (.leaf 0x2913a4426683ee811d))) (.fork (.fork
      (.leaf 0xbbb299c99f) (.leaf 0xfbd3ec4d1d)) (.leaf 0x2a79a48e913))) (.fork (.fork (.fork
      (.leaf 0x99fc11d) (.leaf 0xa4aa928a492922)) (.fork (.leaf 0x2bcd94ae51d) (.leaf 0x920)))
      (.fork (.fork (.leaf 0x27bd2f64bc5) (.leaf 0xa4427bc94ace84)) (.leaf 0x27b3942ca7b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a2ca89) (.leaf 0x25289478fae2ed4a5e)) (.fork
      (.leaf 0x9f34e8f) (.leaf 0x29113f44fc53ee8143))) (.fork (.fork (.leaf 0x27b524a491f)
      (.leaf 0x2928a48a7c83ee8fb034f4d082f24a84299c90e)) (.leaf 0x2a719f167bb))) (.fork (.fork
      (.fork (.leaf 0x27d69f527d29f427ce) (.leaf 0x2bcf3ef0fba)) (.fork (.leaf 0x27c5947e503)
      (.leaf 0x2681))) (.fork (.fork (.leaf 0x3f44bd3)
      (.leaf 0x2bcd9f2666c99aa65594a0fc53ef4d08243011d)) (.leaf 0x3a28d362f88a8e24e8145)))) (.fork
      (.fork (.fork (.fork (.leaf 0x351cd41) (.leaf 0xa9e667f99acbbd)) (.fork (.leaf 0x9f0cfc5)
      (.leaf 0x2913944cfba3498921))) (.fork (.fork (.leaf 0x25132a2ca5d)
      (.leaf 0x2bcd99f667199a493b)) (.leaf 0xa4727c899d25203a3ca90))) (.fork (.fork (.fork
      (.leaf 0xbbb244c84b) (.leaf 0x29259f1e7b33f14bcf2a6ca7024f4127)) (.fork (.leaf 0x2915999e65f)
      (.leaf 0x11a))) (.fork (.fork (.leaf 0x267134dcd15) (.leaf 0x252b3f3cfc43ec8d12))
      (.leaf 0x2bcf2f6c933))))))

/-- A part of `db6_6`. -/
def db6_6_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x242c909)
      (.leaf 0x27d29f227be3f18fc42f1891e)) (.fork (.leaf 0x944ce81)
      (.leaf 0x9f1e7bd94ae5032470145))) (.fork (.fork (.leaf 0x3eec919)
      (.leaf 0x27bd3f10fba29cc92a2474127)) (.leaf 0x2a7199c666d))) (.fork (.fork (.fork
      (.leaf 0x3f14fc3) (.leaf 0x27ce9f1a7bc9ece6573a64d243420bc929c4a69248090c)) (.fork
      (.leaf 0xa48cfcb) (.leaf 0x291a9434fba))) (.fork (.fork (.leaf 0x267b2a7ca69)
      (.leaf 0x2bcd94ae51c93dc916243011d)) (.leaf 0x99f267299a0fb92ee8912)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2f04bbd) (.leaf 0xaf3e4f93f44fc63ec8e983a14d1c)) (.fork (.leaf 0x250d3f34faf)
      (.leaf 0x29109ef26683ee8e84))) (.fork (.fork (.leaf 0x2923251c92d) (.leaf 0xaf367c92f1c91f))
      (.leaf 0x2bcf9f5e7c5))) (.fork (.fork (.fork (.leaf 0x998411d) (.leaf 0xaf3cfbd2ed4947))
      (.fork (.leaf 0x2a719496513) (.leaf 0x265f299c92c24a8913))) (.fork (.fork
      (.leaf 0x26752f94bbd) (.leaf 0x2a71a48a7c49ef8fc43ee8fb23ec0d262a3890c051411b))
      (.leaf 0xaf3e5299484be52ed8bb4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc)
      (.leaf 0x2bcf9efce983a14d1c2ed492a)) (.fork (.leaf 0x9eece87) (.leaf 0xa7b))) (.fork (.fork
      (.leaf 0x267524f4915) (.leaf 0x3ee0fb13440a68)) (.leaf 0x29239f567b3))) (.fork (.fork (.fork
      (.leaf 0x27c29f027be9ef27ba) (.leaf 0x3ef0d1c3420bc0248090c)) (.fork (.leaf 0x27bb945e501)
      (.leaf 0x917))) (.fork (.fork (.leaf 0x3eecbbf) (.leaf 0x9eece84))
      (.leaf 0x3f00d182f10a702470127)))) (.fork (.fork (.fork (.fork (.leaf 0x347cd1b)
      (.leaf 0x29cc125)) (.fork (.leaf 0x9a04fbb) (.leaf 0x942c92c24a8909))) (.fork (.fork
      (.leaf 0x24f7299ca5d) (.leaf 0x94ae4f93ec411d)) (.leaf 0x290e9eea6669448e85))) (.fork (.fork
      (.fork (.leaf 0xa8524c4841) (.leaf 0x3f14d2624b090d)) (.fork (.leaf 0x27d599ee655)
      (.leaf 0x913))) (.fork (.fork (.leaf 0x250d3494d07) (.leaf 0x9f227be94acfcf3f10fb2))
      (.leaf 0x27d394a650b3420bb62ed0a7d29a4a5d251c91c244890e243084d)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x248c91d) (.leaf 0xaf3e92ba484125)) (.fork (.leaf 0x99b4e85)
      (.leaf 0x3f14d082ed0917))) (.fork (.fork (.leaf 0x251724cc90b) (.leaf 0xfc63f10d1c24ac922))
      (.leaf 0x2bcf9a06671))) (.fork (.fork (.fork (.leaf 0x94b652b) (.leaf 0xaf3e4f73eecd1d))
      (.fork (.leaf 0x266d944e4f9) (.leaf 0xfbc349cbce2ef8926245890c))) (.fork (.fork
      (.leaf 0x27cf2a6ca71) (.leaf 0x99fa67499a8fba3ec0d0924b092a))
      (.leaf 0xa49a91ca448fcb2f40928)))) (.fork (.fork (.fork (.fork (.leaf 0x2f90be2)
      (.leaf 0x2bcf9f4a67e3f1ce983a14bb4)) (.fork (.leaf 0x26573f0cfb9)
      (.leaf 0xaf3691b9f4cfc23468a9b24b092a2474125))) (.fork (.fork (.leaf 0xbef2a6c9a1)
      (.leaf 0x267499aa4f73ec4d1c2ec411d)) (.leaf 0x2bcfa9eea71))) (.fork (.fork (.fork
      (.leaf 0x9f3c125) (.leaf 0x944ca89)) (.fork (.leaf 0x27bb99ae655) (.leaf 0x90d))) (.fork
      (.fork (.leaf 0x29112f64bcf) (.leaf 0x291ca448fce3ec4d263448d08))
      (.leaf 0xa4ae921a44a7bf99acd283420a7a299c91c2134841))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a74a9b) (.leaf 0xfbc3ec8bc9245890c)) (.fork (.leaf 0xa45ce85)
      (.leaf 0xaf3e9243ee8920))) (.fork (.fork (.leaf 0x27d1251491d)
      (.leaf 0x9ef4fcf3f10fc03460a70)) (.leaf 0x2a799f3e7bb))) (.fork (.fork (.fork
      (.leaf 0xa48691d) (.leaf 0x99e8fba3ec0e99342094524ac90e)) (.fork (.leaf 0x2911944e50d)
      (.leaf 0x9f4cd1c2ed0920243011d))) (.fork (.fork (.leaf 0x25172f6cbb3)
      (.leaf 0x267e99d266a3ee8d263420bbf24b090e)) (.leaf 0x29109ef26683a1ca84)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a68e983a58e94) (.leaf 0xa5c)) (.fork (.leaf 0x9f2cfc7)
      (.leaf 0x9f4a7c89efa51c9404fc73ee8d1d29cc91e))) (.fork (.fork (.leaf 0x265729cca69)
      (.leaf 0xfba3ec0d092ef8916)) (.leaf 0x2a70a922a209bd))) (.fork (.fork (.fork
      (.leaf 0x342490f) (.leaf 0x2925a444bcf)) (.fork (.leaf 0x291d99c665f) (.leaf 0x250c))) (.fork
      (.fork (.leaf 0x27c534f4d1b) (.leaf 0x250d3ef0d1c3448d082f38bbe29e892a2498916))
      (.leaf 0x9f427c69ef0fc42f1091c))))))

/-- A part of `db6_6`. -/
def db6_6_2 : Bank ℕ :=
  .fork db6_6_0 db6_6_1

/-- A part of `db6_6`. -/
def db6_6_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210c841) (.leaf 0x24b0922246090e))
      (.fork (.leaf 0x2923351cd23) (.leaf 0x9f227be94ae5033f18fc4347091c))) (.fork (.fork
      (.leaf 0x3ec490d) (.leaf 0x2bcd9f4a5249488e982a68917242c143)) (.leaf 0x2a7199e6667))) (.fork
      (.fork (.fork (.leaf 0x3ef4fbb) (.leaf 0x2f4c92b)) (.fork (.leaf 0xa47cfcf)
      (.leaf 0x267c3ec4d1c2484143))) (.fork (.fork (.leaf 0x26712a54a69)
      (.leaf 0x27d194ae5183eb8e85341811d)) (.leaf 0x94a251e9450fb32ec0908)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2ef4bbb) (.leaf 0x267f245c143)) (.fork (.leaf 0x24f73edcfad)
      (.leaf 0x291099a26669448e85))) (.fork (.fork (.leaf 0x29232514929) (.leaf 0x29ec125))
      (.leaf 0x2bcd9f4e7c5))) (.fork (.fork (.fork (.leaf 0x947c143)
      (.leaf 0xaf3e7cf3f18fba3ec0bef2f20bc72ed0920)) (.fork (.leaf 0x292394a650d)
      (.leaf 0x267f99c411b))) (.fork (.fork (.leaf 0x26692f64bbb) (.leaf 0x94ae5123eecfad3498d08))
      (.leaf 0x2922a460fcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a)
      (.leaf 0xaf3e92ba484d27)) (.fork (.leaf 0x9a04e9b)
      (.leaf 0xa9c6928a48a9119998fce3f28fc53a38d2729e8145))) (.fork (.fork (.leaf 0x266b24cc915)
      (.leaf 0x94a8fb83ec4d102a68a68)) (.leaf 0x29219f167b3))) (.fork (.fork (.fork
      (.leaf 0x26829a0267e99f267a) (.leaf 0xfbc3eccd263420bd224a8916)) (.fork (.leaf 0x267d94a64f7)
      (.leaf 0xfba))) (.fork (.fork (.leaf 0xe8b2f8cb07) (.leaf 0xaf3652b9470fbb342411d))
      (.leaf 0x3ed8d0e2ee8a66244811d)))) (.fork (.fork (.fork (.fork (.leaf 0x3478d1c3468d18)
      (.leaf 0xaf3cfb23a60e852f20bb4243011b)) (.fork (.leaf 0x99c4fbd) (.leaf 0x2bcda9e4bed)))
      (.fork (.fork (.leaf 0xfb929a49bf) (.leaf 0x291ca44892b)) (.leaf 0xfce3f10fba3ec0dbb)))
      (.fork (.fork (.fork (.leaf 0xa692454843)
      (.leaf 0xa4967cf94a4fd03f14fba3ec0d262fbcbc72ef8bb42a6c143)) (.fork (.leaf 0x27c799c6657)
      (.leaf 0x995c913))) (.fork (.fork (.leaf 0x2bcd2fb4be3)
      (.leaf 0x9f227be3f10d132ed090e243011b))
      (.leaf 0xa9c692ba4869129efe667943650134a0d082a1491c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2464917) (.leaf 0xa4729129ed4fce3474a7d268484d)) (.fork (.leaf 0x94bce99)
      (.leaf 0xfc43ee8fb33420920))) (.fork (.fork (.leaf 0x250b249c909) (.leaf 0x9f54e863474a88))
      (.leaf 0x2bcd99ee671))) (.fork (.fork (.fork (.leaf 0x948651d) (.leaf 0xaf3e4f73f3cfae))
      (.fork (.leaf 0x266794664f9) (.leaf 0x94a0e99))) (.fork (.fork (.leaf 0x27c52a54a71)
      (.leaf 0x252b94624f73f14fae3a38d062ef8bb4243011d)) (.leaf 0x9f3a7c49ee8fc5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f4cbd1) (.leaf 0x2bcf999a4f93f18e983a14d1c)) (.fork (.leaf 0x948cfb3)
      (.leaf 0x99a0fcf3ee8145))) (.fork (.fork (.leaf 0xbd129f49a1) (.leaf 0x267594824f73ec411d))
      (.leaf 0x2bcda49691b))) (.fork (.fork (.fork (.leaf 0x27c50514125) (.leaf 0x93dca67)) (.fork
      (.leaf 0x2bcd94a651f) (.leaf 0xd1f))) (.fork (.fork (.leaf 0x27cf2fbcbc5)
      (.leaf 0x94acfb23ec0fae)) (.leaf 0xd132450912))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a4ca91) (.leaf 0x3470d122ef8bb4245890f)) (.fork (.leaf 0x9f54e99)
      (.leaf 0x267f99f267299a0fc53ee8d262a6ca67251c916))) (.fork (.fork (.leaf 0x27c724ec91d)
      (.leaf 0x27d19f167bd3a28d362a38145)) (.leaf 0x2a6f9f167bf))) (.fork (.fork (.fork
      (.leaf 0xa44e911) (.leaf 0xaf3cbe5)) (.fork (.leaf 0x27d194a6501) (.leaf 0xd11))) (.fork
      (.fork (.leaf 0x25032f1cbb3) (.leaf 0xa44e6693f3cfba3ec0d133420bba243011d))
      (.leaf 0x29109ef26683a04a84)))) (.fork (.fork (.fork (.fork (.leaf 0x3a1ce85)
      (.leaf 0x942ca5f)) (.fork (.leaf 0x9f14fc3) (.leaf 0x291399f0fba2f2491e245c11b))) (.fork
      (.fork (.leaf 0x251d2a54a5d) (.leaf 0xfbc3470d122f38bbe29e892a24989162428908))
      (.leaf 0xa49a7d299fa52a3a5ca9a))) (.fork (.fork (.fork (.leaf 0xbe524f484d)
      (.leaf 0x9f0a7c09ef27ba99a0a9b249c91f)) (.fork (.leaf 0x291999c665f) (.leaf 0xa66))) (.fork
      (.fork (.leaf 0x267b351cd13) (.leaf 0x2a71a492922a486912999cfd13448d082ef8bb42a1411b))
      (.leaf 0xa4467ba99cce852a1c143))))))

/-- A part of `db6_6`. -/
def db6_6_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90b) (.leaf 0x2f48bc82ef8bb4))
      (.fork (.leaf 0x946ce85) (.leaf 0x252b3eec920))) (.fork (.fork (.leaf 0x3f1c921)
      (.leaf 0xaf36a7994a8fbb3a60127)) (.leaf 0x2a799a06667))) (.fork (.fork (.fork
      (.leaf 0x3f3cfcb) (.leaf 0x2bcf93dcfae3a64d07)) (.fork (.leaf 0xa48cfd1) (.leaf 0xa468fba)))
      (.fork (.fork (.leaf 0x27bb2a1ca71) (.leaf 0x9f267b399ea52b3ef0e8e3470d082f0093d243811d))
      (.leaf 0x99f267299a0fbd2ee8912)))) (.fork (.fork (.fork (.fork (.leaf 0x2f24bc5)
      (.leaf 0x2bcf93e4fc63a60e853470917)) (.fork (.leaf 0x946cfb1) (.leaf 0x3f3cfba3424917)))
      (.fork (.fork (.leaf 0x2a7b251c933) (.leaf 0x3a38a91)) (.leaf 0x2a71a466911))) (.fork (.fork
      (.fork (.leaf 0x2673050c11b) (.leaf 0x2bcf3ee8e90)) (.fork (.leaf 0x2a7994b6513)
      (.leaf 0x9f48920))) (.fork (.fork (.leaf 0x267b2fb4bbf)
      (.leaf 0x2bcda4a29229f227c43f28fc5348811b)) (.leaf 0x27d299fa52a3a60a9a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29f0a7a) (.leaf 0x2bcfa444e983a14d1c2ed492a)) (.fork
      (.leaf 0x9f14e8d) (.leaf 0x9ef0fd13f14fba24f4143))) (.fork (.fork (.leaf 0x267b2514917)
      (.leaf 0xfc73ee8fb02f20bb424a890c)) (.leaf 0x292b9f3e7b3))) (.fork (.fork (.fork
      (.leaf 0x27cc9f2a7c89f1a7c4) (.leaf 0x2bcfa4967cf99f4fb33418a9e2a70920243890c)) (.fork
      (.leaf 0x27bf945e503) (.leaf 0x266d))) (.fork (.fork (.leaf 0x3f14bcb)
      (.leaf 0x99565283f14fba3ec0fae342011d)) (.leaf 0xe8234b8bda2a18932)))) (.fork (.fork (.fork
      (.fork (.leaf 0x34a4d23) (.leaf 0x3474bc9)) (.fork (.leaf 0x27b33f2cfc1)
      (.leaf 0x291ca44a50b3ee8bb1))) (.fork (.fork (.leaf 0x250b29eca5d)
      (.leaf 0x99ea5283ec0d1d050c11d)) (.leaf 0xa4727c899d25203a2ca90))) (.fork (.fork (.fork
      (.leaf 0xa992514841) (.leaf 0x3f14fba3ec0bef2f20bbe2ed0a9b2a24945)) (.fork
      (.leaf 0x27d599ee657) (.leaf 0x2655))) (.fork (.fork (.leaf 0x252334f4d09)
      (.leaf 0x27c89efa52b3f10fb2)) (.leaf 0xa4467bf9ecce852a14a69)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x24b092a24a0926) (.leaf 0x292ba48492b)) (.fork (.leaf 0x99c4e91)
      (.leaf 0x94acd08))) (.fork (.fork (.leaf 0x25292514909) (.leaf 0x29ec11b))
      (.leaf 0x2bcd99ee675))) (.fork (.fork (.fork (.leaf 0x266e99b266a99a2666)
      (.leaf 0x27ce947a50d3ee8faf3a64916)) (.fork (.leaf 0x267194964f7) (.leaf 0xfb12484143)))
      (.fork (.fork (.leaf 0x27cf2a7ca73) (.leaf 0xaf3667b99d26693eec11d))
      (.leaf 0xa4a291ea450fcd2f4892a)))) (.fork (.fork (.fork (.fork (.leaf 0x342cd07)
      (.leaf 0x27d32484143)) (.fork (.leaf 0x99b4fbb) (.leaf 0x99fe67c99ca6683ef4d102fbca9b)))
      (.fork (.fork (.leaf 0x3a3ca93) (.leaf 0x9f4a67e94a8a9a)) (.leaf 0x92a24809162430861)))
      (.fork (.fork (.fork (.leaf 0xa474145) (.leaf 0x947ca8f)) (.fork (.leaf 0x27bb999e657)
      (.leaf 0xbca))) (.fork (.fork (.leaf 0x29252fb4bcf) (.leaf 0x27d29f227be2f2491e))
      (.leaf 0x250d29f4929243890c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ed8bb42ec8bb0)
      (.leaf 0x3ef0d142f00918)) (.fork (.leaf 0xa47ce8f) (.leaf 0x3f38fc53ee8143))) (.fork (.fork
      (.leaf 0x27cf251c921) (.leaf 0x3ef0fba3a6ce8f2f20a672458145)) (.leaf 0x2a7b9f3e7bb))) (.fork
      (.fork (.fork (.leaf 0xa4ae929) (.leaf 0x2bcf3f10fba3ec0bef248085f)) (.fork
      (.leaf 0x291d947650b) (.leaf 0xa4967d194a6503))) (.fork (.fork (.leaf 0x251d2f8cbb3)
      (.leaf 0x2bcd94a24f93eecd26342011d)) (.leaf 0x27d299fa52a3a64a9a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ec4faf) (.leaf 0x2ed890d)) (.fork (.leaf 0x9f5cfc5) (.leaf 0x291ca468fba)))
      (.fork (.fork (.leaf 0x26672a24a67) (.leaf 0xa4727ce9f127b33f38fba3ec0d262ef890d))
      (.leaf 0x3a60e8e3a10db9))) (.fork (.fork (.fork (.leaf 0x3454917) (.leaf 0xfb12f3c91d))
      (.fork (.leaf 0x292599f665f) (.leaf 0x27d5))) (.fork (.fork (.leaf 0x27cf351cd19)
      (.leaf 0x94acfb23448d08)) (.leaf 0x24a8920245890c))))))

/-- A part of `db6_6`. -/
def db6_6_5 : Bank ℕ :=
  .fork db6_6_3 db6_6_4

/-- A part of `db6_6`. -/
def db6_6_6 : Bank ℕ :=
  .fork db6_6_2 db6_6_5

/-- A part of `db6_6`. -/
def db6_6_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x49c11d)) (.fork
      (.leaf 0x291934dcd29) (.leaf 0xaf367c79ef4fc5247011b))) (.fork (.fork (.leaf 0x34a492b)
      (.leaf 0x25132a18a84)) (.leaf 0x2a7199ce667))) (.fork (.fork (.fork (.leaf 0x3eecfb9)
      (.leaf 0x93dcfae3a64d082484143)) (.fork (.leaf 0xa464fcb) (.leaf 0xa46a50d3ee8bb1))) (.fork
      (.fork (.leaf 0x26712a3ca69) (.leaf 0x94a24f73ee8fb03470bbe245811d))
      (.leaf 0x94b25229460faf2ed090c)))) (.fork (.fork (.fork (.fork (.leaf 0x2edcbb5)
      (.leaf 0x9f4cfc62484143)) (.fork (.leaf 0xa4a4e9b)
      (.leaf 0xaf36a6f99d266994865173f14fba2a1492b))) (.fork (.fork (.leaf 0x2923251c927)
      (.leaf 0x9f2a7c89ef4fc43ee8fb03a6cd3d3448d082f20a70)) (.leaf 0x2a799f3e7c3))) (.fork (.fork
      (.fork (.leaf 0x2515) (.leaf 0x2bcfa48cfba3ec0bef2ed4a7d267c92a2184842)) (.fork
      (.leaf 0x292394ae50b) (.leaf 0xa9c667f99ca6673a6011b))) (.fork (.fork (.leaf 0x265f2f3cbbb)
      (.leaf 0x94ac11d)) (.leaf 0x291ca448fcb2f40928))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24b492b) (.leaf 0xa4729123f38d1c3448bd32488918)) (.fork (.leaf 0x99ece9b)
      (.leaf 0x291ca46e9113f38fc53ee8a7a))) (.fork (.fork (.leaf 0x266924c4913)
      (.leaf 0x2bcd999a52b3ee0fb13440a68)) (.leaf 0x29199f267b3))) (.fork (.fork (.fork
      (.leaf 0x99d6673) (.leaf 0xaf3e9239f4667a94a0fb33a64d06243890c)) (.fork (.leaf 0x267394764f9)
      (.leaf 0x3ee8d1d))) (.fork (.fork (.leaf 0x29232a74a7d) (.leaf 0x94acd092a6c947))
      (.leaf 0x3ee0d102ef0a68245011b)))) (.fork (.fork (.fork (.fork (.leaf 0x3454d11)
      (.leaf 0xaf3ce983a14d1c)) (.fork (.leaf 0x99dcfbb) (.leaf 0x291a9f1a6723ee8e8e))) (.fork
      (.fork (.leaf 0xfad29749bd) (.leaf 0xaf3652b9484fb1)) (.leaf 0xfce3f10fba3ec0db9))) (.fork
      (.fork (.fork (.leaf 0xa5d2424841) (.leaf 0x2bcf3ee8bef2f24a9b)) (.fork (.leaf 0x27c599c6655)
      (.leaf 0xaf36657244c11b))) (.fork (.fork (.leaf 0x2a792fb4bd9)
      (.leaf 0x94acfce3f10fb23ec4d12)) (.leaf 0xa9c692ba486912999e50d9404d283420a852470843))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x245c915)
      (.leaf 0x2bcfa4467d09f1a7bc3f10d1c3420a8529c4a69267c912)) (.fork (.leaf 0x9494e8f)
      (.leaf 0x9f227c69f10fc5))) (.fork (.fork (.leaf 0x25012474909) (.leaf 0x2bcd2f8c93b))
      (.leaf 0x2a7999ee66d))) (.fork (.fork (.fork (.leaf 0x251a94625169452512)
      (.leaf 0x2bcf93dcfae2a2c916)) (.fork (.leaf 0x266b944e4f7) (.leaf 0x3f28d222f38926))) (.fork
      (.fork (.leaf 0x27bf2a1ca73) (.leaf 0xaf3652b94724f7342011d))
      (.leaf 0x9f4a7c89ef8fc32f1891e)))) (.fork (.fork (.fork (.fork (.leaf 0x2f4cbcf)
      (.leaf 0x2bcf99fe66b3ee0d1029a0933)) (.fork (.leaf 0x9494fb1)
      (.leaf 0x9f227bd944cfcf3f10fb2342011b))) (.fork (.fork (.leaf 0xbc529c499f)
      (.leaf 0x93dcd1329a4909)) (.leaf 0x2a79a48e917))) (.fork (.fork (.fork (.leaf 0x9ef4125)
      (.leaf 0x2ec499f)) (.fork (.leaf 0x2bcf94b651d) (.leaf 0x923))) (.fork (.fork
      (.leaf 0x27c72f8cbc5) (.leaf 0x27c89ef8fc4344cbd22ed092c243811b)) (.leaf 0xd1d247891c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a4ca8f) (.leaf 0x2bcf3a60e853470bb5)) (.fork
      (.leaf 0x9f3ce97) (.leaf 0xaf369229ee8fd03f14fba24a8143))) (.fork (.fork
      (.leaf 0x27bb24c491f) (.leaf 0x3f3cfc63498d082f20bb4)) (.leaf 0x2a6f9f1e7bd))) (.fork (.fork
      (.fork (.leaf 0x9f567d3) (.leaf 0x9474e8e)) (.fork (.leaf 0x27c99486503) (.leaf 0xd14)))
      (.fork (.fork (.leaf 0x24f92ef4bb3) (.leaf 0x2bcd9f4a65594a0fc53ee8fb0342011d))
      (.leaf 0xe943500bec2a60944)))) (.fork (.fork (.fork (.fork (.leaf 0x3a18e843a08e80)
      (.leaf 0x2bcfa4ae51c)) (.fork (.leaf 0x9f04fc7) (.leaf 0x2913944cfba349892a))) (.fork (.fork
      (.leaf 0x25172a1ca5f) (.leaf 0x3eecd1c248890d)) (.leaf 0xa4727c899d25203a44a90))) (.fork
      (.fork (.fork (.leaf 0xbdb24cc84d) (.leaf 0x2a6ca85)) (.fork (.leaf 0x2911999e661)
      (.leaf 0xa69))) (.fork (.fork (.leaf 0x267b351cd0f) (.leaf 0x94acfc43ee8fb2))
      (.leaf 0xaf3e92ba48691236e4a85))))))

/-- A part of `db6_6`. -/
def db6_6_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c909) (.leaf 0xa44e7bf3a14127))
      (.fork (.leaf 0x944ce87) (.leaf 0x27c79ef652b3ee891c))) (.fork (.fork (.leaf 0x3f14921)
      (.leaf 0xaf367be3f38fc73eecbd029cc93324a091e0514127)) (.leaf 0x2a7999ee667))) (.fork (.fork
      (.fork (.leaf 0x3f1cfc5) (.leaf 0xaf3e4f73eb8e99341c90c)) (.fork (.leaf 0xa4a4fcf)
      (.leaf 0xa46a7d33ee8920))) (.fork (.fork (.leaf 0x27b329eca71)
      (.leaf 0x9f2667a94acfbc3a38d1c3420bc0251493d243811d)) (.leaf 0x9a0267699b0fb92ef8916))))
      (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4) (.leaf 0x2bcf93e4fd13f18e983a14d1c))
      (.fork (.leaf 0x944cfaf) (.leaf 0x99a4fba245c145))) (.fork (.fork (.leaf 0x2a7124f4933)
      (.leaf 0x3a64a91)) (.leaf 0x2bcd9f3e7c9))) (.fork (.fork (.fork (.leaf 0x999c11d)
      (.leaf 0x99ea52993e4fba3ec0e993420bed2f4c947)) (.fork (.leaf 0x2a71947651b)
      (.leaf 0x27d22ed0920))) (.fork (.fork (.leaf 0x267d2fb4bbb)
      (.leaf 0x947e50d3f3cfc43ee8fad3498d08243011b)) (.leaf 0x29219f1a6729478a8e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29a0a66) (.leaf 0x9eee667)) (.fork (.leaf 0x9f0ce85)
      (.leaf 0x2a719998fc53a1493d))) (.fork (.fork (.leaf 0x267d2514913) (.leaf 0x99f8e992a68a67))
      (.leaf 0x29259f467b3))) (.fork (.fork (.fork (.leaf 0x9efe7bd)
      (.leaf 0x2bcfa4967cf3ef0d1c3420920)) (.fork (.leaf 0x27bb944e503) (.leaf 0xbbf))) (.fork
      (.fork (.leaf 0x3ef4bbf) (.leaf 0x99fa67499a8fc53ef0fba3ec890c))
      (.leaf 0xfca3488bce29e8926)))) (.fork (.fork (.fork (.fork (.leaf 0x34a0d263490d22)
      (.leaf 0xaf3ce983a14bc82ed090c)) (.fork (.leaf 0x99ecfbd) (.leaf 0x291ca46a918947650b)))
      (.fork (.fork (.leaf 0x250129c4a5d) (.leaf 0xfba3ec0d1d2ed092a2430125))
      (.leaf 0xa4427bc99a25143a1ca84))) (.fork (.fork (.fork (.leaf 0xa8f24ec841)
      (.leaf 0x3a3ca9b)) (.fork (.leaf 0x27cf99f6657) (.leaf 0x9f4e671))) (.fork (.fork
      (.leaf 0x251334bcd0b) (.leaf 0x9f227be94acfc43ec890d)) (.leaf
      (words [0x12243890c2134143, 0xa7d29a4a5d24749, 0xa14db93420bb62ed, 0x29f527b5942cfce3,
      0xa47291]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248c91f)
      (.leaf 0x99f2672245c11b)) (.fork (.leaf 0x99c4e8b) (.leaf 0x252b3eec945))) (.fork (.fork
      (.leaf 0x251d24ec90b) (.leaf 0x267f94a64f93ec4bbd)) (.leaf 0x2bcd99f6673))) (.fork (.fork
      (.fork (.leaf 0x995a654) (.leaf 0x267b3ef0fba)) (.fork (.leaf 0x267194864f7)
      (.leaf 0xa46a9113f3c145))) (.fork (.fork (.leaf 0x27cf2a64a73)
      (.leaf 0xa462520947250393e4e8f)) (.leaf 0xa49291aa440fcd2f38926)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3170c5a) (.leaf 0xaf3e4f93a60e853470125)) (.fork (.leaf 0x999cfb7)
      (.leaf 0x26693f3cfba))) (.fork (.fork (.leaf 0x3a14a8b) (.leaf 0x99d24f73ec4d1c2efc11d))
      (.leaf 0x92c2488918243885f))) (.fork (.fork (.fork (.leaf 0x290f) (.leaf 0x9474a93)) (.fork
      (.leaf 0x27bd99a6655) (.leaf 0x27bb))) (.fork (.fork (.leaf 0x291b2f8cbcf)
      (.leaf 0x9efe52b3ec8fb1)) (.leaf 0xe903a14db934f0143))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca9d) (.leaf 0xfd03f18fb22f20bb4248090c)) (.fork (.leaf 0xa464e8d)
      (.leaf 0xa48cfce))) (.fork (.fork (.leaf 0x27d3251c91f)
      (.leaf 0xfc43ef0fba3a6ce8f2f20a672458145)) (.leaf 0x2a799f567bb))) (.fork (.fork (.fork
      (.leaf 0x292aa4a2926a492922) (.leaf 0xe9a3a40e86)) (.fork (.leaf 0x2915944e50d)
      (.leaf 0xa47a91ca4629119f1266b9470e8f347092a2428908))) (.fork (.fork (.leaf 0x25132f6cbb5)
      (.leaf 0x3f3cfbc3448d082ef8916)) (.leaf 0x27d299fa52a3a5ca9a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a6ce99) (.leaf 0x252a94a0e99)) (.fork (.leaf 0x9f3cfc3)
      (.leaf 0x291399f25133ee811b))) (.fork (.fork (.leaf 0x266129f4a69) (.leaf 0x3f3cfbc2ef890d))
      (.leaf 0x2a70a922a209bf))) (.fork (.fork (.fork (.leaf 0x344c917)
      (.leaf 0x29113f3cfba2f3c926)) (.fork (.leaf 0x292199c665f) (.leaf 0x265e))) (.fork (.fork
      (.leaf 0x27cb34f4d1d) (.leaf 0x94acfbc3ec8d123420bb5)) (.leaf 0x3f18bca2484125))))))

/-- A part of `db6_6`. -/
def db6_6_9 : Bank ℕ :=
  .fork db6_6_7 db6_6_8

/-- A part of `db6_6`. -/
def db6_6_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218085e) (.leaf 0x2528947890d)) (.fork
      (.leaf 0x2923351cd27) (.leaf 0x3eecfb32f20920))) (.fork (.fork (.leaf 0x3ecc90d)
      (.leaf 0xaf3652e94b2524948a51c2ecc90b)) (.leaf 0x2a7199c6669))) (.fork (.fork (.fork
      (.leaf 0x3f14fc1) (.leaf 0x24f73a64bd3248090c)) (.fork (.leaf 0xa464fd1)
      (.leaf 0xa46a51d3ee8d1c))) (.fork (.fork (.leaf 0x267b2a64a69)
      (.leaf 0x99c2520947250d940ce8f)) (.leaf 0x99fa67499a8fb72ef0914)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2f04bbb) (.leaf 0x267c99ca6683ef0fba2ee8912)) (.fork (.leaf 0x25033f0cfaf)
      (.leaf 0xfce3f14fba))) (.fork (.fork (.leaf 0x2923251c92b) (.leaf 0xa440fcf2f6cbce))
      (.leaf 0x2bcf9f467c5))) (.fork (.fork (.fork (.leaf 0x2655049411b) (.leaf 0x94a251e2ed4908))
      (.fork (.leaf 0x2a71947e513) (.leaf 0x99fe6723a6011b))) (.fork (.fork (.leaf 0x26732f8cbbb)
      (.leaf 0x252b3eecfb23ec0fae)) (.leaf 0xe983a38e84))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x251c945) (.leaf 0x3424bb5)) (.fork (.leaf 0x9eece81)
      (.leaf 0x291aa4466663f38fc53ec8a7a2430145))) (.fork (.fork (.leaf 0x267324ec913)
      (.leaf 0x944ca84)) (.leaf 0x29219f167b5))) (.fork (.fork (.fork (.leaf 0x9a0667f)
      (.leaf 0x2bcf9f38fbc3ee8e99)) (.fork (.leaf 0x27b3942e501) (.leaf 0xfb9))) (.fork (.fork
      (.leaf 0x3ec4bb7) (.leaf 0x2bcd94ae51c342411d)) (.leaf 0x3f08d1a2f18a722478125)))) (.fork
      (.fork (.fork (.fork (.leaf 0x347cd19) (.leaf 0x9f4e529940c91f243890c)) (.fork
      (.leaf 0x99ecfb7) (.leaf 0xa472912942cfb13470bb1248011d))) (.fork (.fork (.leaf 0xfc329cc9bf)
      (.leaf 0x29129f2651f944e50b3ec4bb1247811d)) (.leaf 0xa4427bc99a25143a04a84))) (.fork (.fork
      (.fork (.leaf 0xa73247c843) (.leaf 0x9f1e7bd24f491d)) (.fork (.leaf 0x27d199f6655)
      (.leaf 0x27d299ea655))) (.fork (.fork (.leaf 0x24f93444d07)
      (.leaf 0x252b3f3cfc43ec8d12248090c)) (.leaf 0xaf3e92ba4869129eea51236e4a85)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x247c91d) (.leaf 0x2bcfa4ae921a448125)) (.fork
      (.leaf 0x999ce83) (.leaf 0x27c69ef652b))) (.fork (.fork (.leaf 0x251324cc909)
      (.leaf 0x3f18fb12f20920)) (.leaf 0x2bcf99ee671))) (.fork (.fork (.fork
      (.leaf 0x252e94b252a94a2526) (.leaf 0xaf3e4f73eecbb5)) (.fork (.leaf 0x2669944e4f9)
      (.leaf 0xaf367d299c4e98))) (.fork (.fork (.leaf 0x27c52a3ca73)
      (.leaf 0x99fa67499a8fbc3ee8917)) (.leaf 0x9f4a7c89ef8fc72f1891e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2f54bd3) (.leaf 0xaf3e667995e52b93e4fae3a14d06)) (.fork (.leaf 0x94bcfb1)
      (.leaf 0xfcf3ee8145))) (.fork (.fork (.leaf 0xbe32a3c99f) (.leaf 0x93dcfbd3ec411d))
      (.leaf 0x2bcda48e91d))) (.fork (.fork (.fork (.leaf 0x27c5050c127) (.leaf 0x942ca7b)) (.fork
      (.leaf 0x27b3997e655) (.leaf 0xfc7))) (.fork (.fork (.leaf 0x27cf2fb4bc9)
      (.leaf 0x291ca448fce3f10fb13474bc8)) (.leaf 0x291ca448fce2f40928))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2a54a93) (.leaf 0x2f24921)) (.fork (.leaf 0x9f5ce99)
      (.leaf 0xaf369223f40fc53ee8143))) (.fork (.fork (.leaf 0x27c924f491f) (.leaf 0x3a3ca85))
      (.leaf 0x2a719f167c1))) (.fork (.fork (.fork (.leaf 0xa47691b)
      (.leaf 0x9470fba2f64bbe2ecc916)) (.fork (.leaf 0x27d394ae503)
      (.leaf 0x2bcda48a91099e8e8424ec11d))) (.fork (.fork (.leaf 0x250d2f44bb3)
      (.leaf 0xa44e6693f3cfba3ec0d082ee8916243011d)) (.leaf 0x9eea6669448e85)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a3ce8b) (.leaf 0x9434a5f)) (.fork (.leaf 0x9f34fc5)
      (.leaf 0x29133ef0fba2ef0921245011d))) (.fork (.fork (.leaf 0x25292a64a5d)
      (.leaf 0xaf3691ca46e91194ae51f9434fbc3a28d363470d122ef8a912a38a7a2458145))
      (.leaf 0xa49a7d299fa52a3a64a9a))) (.fork (.fork (.fork (.leaf 0xbef251c84d)
      (.leaf 0x9ef4fcf2f44bc5)) (.fork (.leaf 0x291999de65f) (.leaf 0x2500))) (.fork (.fork
      (.leaf 0x27bb34ccd1b) (.leaf 0xa9c6924a46a7bf999e5013f38fbc3ec8d082f00bbe2460916051411b))
      (.leaf 0xa9e69133a60e852a1c127))))))

/-- A part of `db6_6`. -/
def db6_6_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912)
      (.leaf 0x2bcfa4ae9219ee8db9)) (.fork (.leaf 0x9474e8d) (.leaf 0xaf3652b9478fb33424a9b)))
      (.fork (.fork (.leaf 0x3f3c92d) (.leaf 0x9ef4fc429cc92a2474127)) (.leaf 0x2a7b99f6667)))
      (.fork (.fork (.fork (.leaf 0x3f44fcf) (.leaf 0xaf3e4f73eb890a)) (.fork (.leaf 0x2657940e4f9)
      (.leaf 0x24a4843))) (.fork (.fork (.leaf 0x27bb2a2ca71) (.leaf 0xaf3652b94724f7245811d))
      (.leaf 0x9f427c69ef0fc12f1091c)))) (.fork (.fork (.fork (.fork (.leaf 0x2f24bc7)
      (.leaf 0x2bcf999a51293e4fc63a60e853470920)) (.fork (.leaf 0x9464fb3)
      (.leaf 0xa440fba3a10921051411b))) (.fork (.fork (.leaf 0x2bcf251c93d)
      (.leaf 0xfd03f38bc9051411b)) (.leaf 0x2a79a496911))) (.fork (.fork (.fork
      (.leaf 0x2675051411d) (.leaf 0x94ba52c94aa528)) (.fork (.leaf 0x2a7b94a6513)
      (.leaf 0x248091f))) (.fork (.fork (.leaf 0x27b32f3cbc5)
      (.leaf 0x3ee8fb23ec0d273420bb42a3890e051411b)) (.leaf 0x3a14a8f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2a24a85) (.leaf 0x942e4f7)) (.fork (.leaf 0x9f2ce8f)
      (.leaf 0xaf3cfba24a8920))) (.fork (.fork (.leaf 0x267b251c919)
      (.leaf 0x3ee8fb23ec0bc82ed090c)) (.leaf 0x29259f3e7b5))) (.fork (.fork (.fork
      (.leaf 0x9f267c7) (.leaf 0x26713ef0fba)) (.fork (.leaf 0x27c3944e503) (.leaf 0x2677))) (.fork
      (.fork (.leaf 0x3f3cbd3) (.leaf 0xaf367c999d266a9954fc53ef4bc02ef011d))
      (.leaf 0x3a30d382f90a9024f0143)))) (.fork (.fork (.fork (.fork (.leaf 0x34ccd2f)
      (.leaf 0x2bcf3a60e85)) (.fork (.leaf 0x9eecfc3) (.leaf 0xa47291a942cfba))) (.fork (.fork
      (.leaf 0x25132a1ca5d) (.leaf 0x291c99fa67494a250d3f3cfba3ec0d1d2450125))
      (.leaf 0xa4727c899d25203a34a90))) (.fork (.fork (.fork (.leaf 0xb09218484d)
      (.leaf 0xfc53ee8fb02fbcbc82ef8bb42a6c945)) (.fork (.leaf 0x291199a665f) (.leaf 0x267b)))
      (.fork (.fork (.leaf 0x267134f4d11) (.leaf 0x9f2652b3f10fb2))
      (.leaf 0x2bcfa4ae921a44a7ba36e4a85)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24ac927) (.leaf 0x267c99c8fc63ef0fba3ed8fb236ecd1c3420bc82ed0922243811b)) (.fork
      (.leaf 0x99dce91) (.leaf 0x252b))) (.fork (.fork (.leaf 0x26552474913) (.leaf 0x29c4a67))
      (.leaf 0x29139eee7b3))) (.fork (.fork (.fork (.leaf 0x99b6669)
      (.leaf 0x2bcfa48e7d39ed4fc43474a9b29c491c)) (.fork (.leaf 0x267194764f9) (.leaf 0x3ee8921)))
      (.fork (.fork (.leaf 0x29132a1ca7d) (.leaf 0xaf3667a99a252b9470fbb342411d))
      (.leaf 0xa49a91ca448fd12f40928)))) (.fork (.fork (.fork (.fork (.leaf 0x3450d123440d0e)
      (.leaf 0x2bcf944ce983a14d1c)) (.fork (.leaf 0x999cfbd) (.leaf 0x291b99f0fcf3ef4fba))) (.fork
      (.fork (.leaf 0x3a44a93) (.leaf 0x252093dcfb1347011d)) (.leaf 0xbd22f20bbe2ed0b07))) (.fork
      (.fork (.fork (.leaf 0xa9bc143) (.leaf 0x3eb8d062ec890a)) (.fork (.leaf 0x27bd999e657)
      (.leaf 0x27d3995c913))) (.fork (.fork (.leaf 0x29232fb4bd3)
      (.leaf 0x252b9404fc03460bb62ed091f243890c))
      (.leaf 0x291ca44a911999cfce3f28d272a14a7a299c84d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ed4bb1) (.leaf 0xaf3e66693e4fb23eb8e983a1490d)) (.fork (.leaf 0xa48ce95)
      (.leaf 0x267699d266c99a8fc53ef4fba3498bbc2ee811d))) (.fork (.fork (.leaf 0x291124c4927)
      (.leaf 0xfba3a6ce8f2f24a67245c145)) (.leaf 0x2a799f467bd))) (.fork (.fork (.fork
      (.leaf 0xa9eaa78) (.leaf 0xaf3cfba3ebce902fbc85f)) (.fork (.leaf 0x2921947650b)
      (.leaf 0x29229f4811d))) (.fork (.fork (.leaf 0x25292fb4bb1) (.leaf 0xaf3652b947011d))
      (.leaf 0x25289478fad2ec0908)))) (.fork (.fork (.fork (.fork (.leaf 0x3eccfb1)
      (.leaf 0x2bcf93dcbef2ecc90a)) (.fork (.leaf 0x9f54fc7) (.leaf 0x267c3ef0fb13474bef2480143)))
      (.fork (.fork (.leaf 0x26692a14a67) (.leaf 0x291399a4fcf3ed8d0e249811d))
      (.leaf 0x3a60e8e3a10dbb))) (.fork (.fork (.fork (.leaf 0x3474923)
      (.leaf 0x9ef26683f10fba3ec0bcf29f4926)) (.fork (.leaf 0x292b99ee65f) (.leaf 0x2528))) (.fork
      (.fork (.leaf 0x27cf351cd1d) (.leaf 0x9f3a7bd3f14a8e0514127)) (.leaf
      (words [0x66244890c049411d, 0xbca2f20bbc2ee8a, 0xee8e8536e4d1c342, 0x499a8fce3f18fc43,
      0x9f527b399da67])))))))

/-- A part of `db6_6`. -/
def db6_6_12 : Bank ℕ :=
  .fork db6_6_10 db6_6_11

/-- A part of `db6_6`. -/
def db6_6_13 : Bank ℕ :=
  .fork db6_6_9 db6_6_12

/-- A part of `db6_6`. -/
def db6_6_14 : Bank ℕ :=
  .fork db6_6_6 db6_6_13

/-- A part of `db6_6`. -/
def db6_6_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0xaf3e7d29eea6733a60e85))
      (.fork (.leaf 0x291934f4d27) (.leaf 0x94acfb2))) (.fork (.fork (.leaf 0x349c92d)
      (.leaf 0x3f3cbce29e8926)) (.leaf 0x2a7199c6667))) (.fork (.fork (.fork (.leaf 0x3ef4fb7)
      (.leaf 0xaf3e4f72ecc90a)) (.fork (.leaf 0xa454fd1) (.leaf 0x291a9474fba2fbc920))) (.fork
      (.fork (.leaf 0x26712a44a67) (.leaf 0x252893dcfcf3ee8fb03470bbe245811d))
      (.leaf 0x94a251e9450faf2ec0908)))) (.fork (.fork (.fork (.fork (.leaf 0x2edcbb3)
      (.leaf 0x99f267299a0fbc2efc912)) (.fork (.leaf 0xa4a4e99) (.leaf 0xa494fce3f14fba))) (.fork
      (.fork (.leaf 0x291b24ec927) (.leaf 0x27bc3ef0fba3a6ce8f299c145)) (.leaf 0x2a799f3e7c1)))
      (.fork (.fork (.fork (.leaf 0x9404125) (.leaf 0x2bcf3ee8e902f6485f)) (.fork
      (.leaf 0x291d948650d) (.leaf 0xaf3667f99d4915))) (.fork (.fork (.leaf 0x26572f1cbbd)
      (.leaf 0x252b947011d)) (.leaf 0x25289478fb32ec0908))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24b4929) (.leaf 0xa4729123f38fb13470bc82ef8922)) (.fork (.leaf 0x99ece97)
      (.leaf 0x291ca448fce3f14fba2f38bb429e8926))) (.fork (.fork (.leaf 0x266724cc913)
      (.leaf 0xaf3666b94acfae3a08d2e3418bbd2ed8bb42a18a67)) (.leaf 0x29199f167b3))) (.fork (.fork
      (.fork (.leaf 0x99d6671) (.leaf 0xaf3e7ce99e8fbc3a64917)) (.fork (.leaf 0x267194964f9)
      (.leaf 0x9f48fba))) (.fork (.fork (.leaf 0x29232a64a7d) (.leaf 0x2bcd94ae51e3eccd092a6c93d))
      (.leaf 0x3ec8d0a2ed890e)))) (.fork (.fork (.fork (.fork (.leaf 0x344cd11)
      (.leaf 0x3f18fb22f20bb4248090c)) (.fork (.leaf 0x99c4fb9) (.leaf 0x3f3cfba))) (.fork (.fork
      (.leaf 0x3a6ca9d) (.leaf 0x267e94ae51393dcfb1347411d)) (.leaf 0xd263470d123420c5d))) (.fork
      (.fork (.fork (.leaf 0x9a12134843) (.leaf 0xaf3cfba2ed0947)) (.fork (.leaf 0x27c3999e657)
      (.leaf 0x27d5995c913))) (.fork (.fork (.leaf 0x2a712f94bdb)
      (.leaf 0x252b3f38fc43ec8fb13448bbe)) (.leaf 0xaf3c93d)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2464913) (.leaf 0x2bcfa4ae9219f48125)) (.fork (.leaf 0x948ce91)
      (.leaf 0x2bcd9f167bd947c127))) (.fork (.fork (.leaf 0x24f9245490b) (.leaf 0x29233f40fce))
      (.leaf 0x2a7999ee66b))) (.fork (.fork (.fork (.leaf 0x943250a)
      (.leaf 0x24f73f10fbb3a64bb4245890e2430143)) (.fork (.leaf 0x2667945e4f7)
      (.leaf 0x27d299f8a9a))) (.fork (.fork (.leaf 0x27bb2a24a73) (.leaf 0x3f3cd27))
      (.leaf 0x9f427c69ef0fc32f1091c)))) (.fork (.fork (.fork (.fork (.leaf 0x2f50bd22f40bce)
      (.leaf 0x9eea67f99da66b94a6513940e4f93a14d142ed8bb42470918245890e243084d)) (.fork
      (.leaf 0x948cfb1) (.leaf 0x2913a4427bc99a0fba))) (.fork (.fork (.leaf 0xbbd29a49a1)
      (.leaf 0x24f72f00bbe2ec4a69)) (.leaf 0x2a79a48e915))) (.fork (.fork (.fork (.leaf 0x9ed4127)
      (.leaf 0x2424841)) (.fork (.leaf 0x2bcf94a651d) (.leaf 0x91d))) (.fork (.fork
      (.leaf 0x27bf2f6cbc7) (.leaf 0x94acfc53eb4e84349890d)) (.leaf 0xd2724a0926))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a50a922a40a8e) (.leaf 0xaf3ce983a14d1c2ed411d)) (.fork
      (.leaf 0x9f3ce95) (.leaf 0x93e4fba3ec0e993a50d403420bd32a60944))) (.fork (.fork
      (.leaf 0x27bd24c491d) (.leaf 0xfcf3f18fb22f20bb4)) (.leaf 0x2a719f1e7bb))) (.fork (.fork
      (.fork (.leaf 0x9f4e7d1) (.leaf 0x2bcf99c0e8f)) (.fork (.leaf 0x27c79476503) (.leaf 0x2683)))
      (.fork (.fork (.leaf 0x24f72eecbb1) (.leaf 0xaf367d19eee65594a0fc53ee8fb0342011d))
      (.leaf 0x3a40d3c2a50145)))) (.fork (.fork (.fork (.fork (.leaf 0x36e8db8)
      (.leaf 0xa4767b39484a91)) (.fork (.leaf 0x9eecfc7) (.leaf 0x27ca944cd1d2fbca9a251c11d)))
      (.fork (.fork (.leaf 0x25132a14a5f) (.leaf 0x2bcd99ea52893dcfb0347411d))
      (.leaf 0xa46a7c699ca51e3a44a8e))) (.fork (.fork (.fork (.leaf 0xbbd245484d)
      (.leaf 0xa4427bc99a0a9b)) (.fork (.leaf 0x2917999e65f) (.leaf 0x24f7))) (.fork (.fork
      (.leaf 0x267134e4d15) (.leaf 0x291aa444fcf29e8145)) (.leaf 0x2bcfa4ae921a44a7bb3420a85))))))

/-- A part of `db6_6`. -/
def db6_6_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2434909) (.leaf 0x29139efe6573a14127))
      (.fork (.leaf 0x944ce83) (.leaf 0x27c79ef652b2470145))) (.fork (.fork (.leaf 0x3ef4917)
      (.leaf 0x99fcbbd245484b)) (.leaf 0x2a7199c666f))) (.fork (.fork (.fork (.leaf 0x3f1cfc3)
      (.leaf 0x24f73474915)) (.fork (.leaf 0xa48cfcd) (.leaf 0x99f0fb13474bef2480143))) (.fork
      (.fork (.leaf 0x267f2a6ca69) (.leaf 0x27ce99e8fbc3a64d1c3420bc0251490e))
      (.leaf 0x99fa67499a8fb92ef0914)))) (.fork (.fork (.fork (.fork (.leaf 0x2f04bbf)
      (.leaf 0x9448e853470bd22ed0921)) (.fork (.leaf 0x944cfad) (.leaf 0xa444fcf3ee8145))) (.fork
      (.fork (.leaf 0x2a6f24ec931) (.leaf 0x3a14a91)) (.leaf 0x2bcd9f467c7))) (.fork (.fork (.fork
      (.leaf 0x99a411b) (.leaf 0x3ee8fb02ef8bb4245890c)) (.fork (.leaf 0x2a719476519)
      (.leaf 0x3470920))) (.fork (.fork (.leaf 0x267b2fbcbbb)
      (.leaf 0x94ae51f3f14fad3a10d26342090c)) (.leaf 0xbe32a3c93b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2978a5c) (.leaf 0xa4467bd)) (.fork (.leaf 0x9f04e85) (.leaf 0xa7c))) (.fork
      (.fork (.leaf 0x267b251c913) (.leaf 0x944cfb0)) (.leaf 0x29239f5e7b3))) (.fork (.fork (.fork
      (.leaf 0x9efe7bb) (.leaf 0x9f3cfbc2ef892b)) (.fork (.leaf 0x27bf944e501) (.leaf 0x919)))
      (.fork (.fork (.leaf 0x3eecbc1) (.leaf 0x94a251e3f14fae342011d))
      (.leaf 0xfc63478bca2488127)))) (.fork (.fork (.fork (.fork (.leaf 0x347cd1d)
      (.leaf 0x2bcf3ec8e983a14bc82ed090c)) (.fork (.leaf 0x9a0cfbb) (.leaf 0x291a99f4fba))) (.fork
      (.fork (.leaf 0x24f929a4a5f) (.leaf 0x252b3ec411d)) (.leaf 0xa4427bc99a25143a14a84))) (.fork
      (.fork (.fork (.leaf 0xa8724cc843) (.leaf 0x27cf94a4fc53ee8fb02fbcbc82ef8bb42a6c945)) (.fork
      (.leaf 0x27d799ee655) (.leaf 0x914))) (.fork (.fork (.leaf 0x251334ccd09)
      (.leaf 0x9f4a7c89ef8fbc3420bc02ef892c246090d)) (.leaf
      (words [0x1c244890e243084d, 0x8bb429e8a6929749, 0x42e4f934a0d082ed, 0xba4869129f4e5299,
      0x292]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x248491f)
      (.leaf 0xa4729123f3892b)) (.fork (.leaf 0x99bce85) (.leaf 0x3f14fba3eccd08))) (.fork (.fork
      (.leaf 0x251f24ec909) (.leaf 0x3f18fc4347492b)) (.leaf 0x2bcf9a0e671))) (.fork (.fork (.fork
      (.leaf 0x94be52b) (.leaf 0x2bcf93dcfbb)) (.fork (.leaf 0x266f944e4f9)
      (.leaf 0xaf36922a444fcf))) (.fork (.fork (.leaf 0x27d12a64a71)
      (.leaf 0xaf369229ef267e997cfc43ee8fb03424a7a)) (.leaf 0xa4a291ea450fcb2f4892a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2fb8bec) (.leaf 0x3470d082f20bb424ac11d)) (.fork
      (.leaf 0x265f3f2cfb7) (.leaf 0x99a4fcf3ee8bb4))) (.fork (.fork (.leaf 0x3a14a89)
      (.leaf 0x267e99d266a3ef0fba2ef0914)) (.leaf 0x92a2480916243085f))) (.fork (.fork (.fork
      (.leaf 0x9f4c127) (.leaf 0x944ca8b)) (.fork (.leaf 0x27bb99b6655) (.leaf 0x27cf))) (.fork
      (.fork (.leaf 0x29132f6cbd1) (.leaf 0x291294acfb1349c928)) (.leaf
      (words [0x5d247090e243084d, 0xbb62ed0a7a29a0a, 0x9ae529942cd3d342, 0xba4869129efe67f9,
      0x292])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b)
      (.leaf 0xaf3e6673ec8e983a14d1c)) (.fork (.leaf 0xa464e8b) (.leaf 0xa492922a440fc53ee8143)))
      (.fork (.fork (.leaf 0x27cf251491f) (.leaf 0xaf36925a4669113f3ca7a)) (.leaf 0x2a799f4e7bb)))
      (.fork (.fork (.fork (.leaf 0xa48691f) (.leaf 0x99e8fba3ec0e992ef8945245890b)) (.fork
      (.leaf 0x2913945e50d) (.leaf 0x2922a4629109f1251c3a10a8e051411d))) (.fork (.fork
      (.leaf 0x25132f64bb5) (.leaf 0x2bcda48a7d299565283ee8fb0342011d))
      (.leaf 0x27d299fa52a3a54a9a)))) (.fork (.fork (.fork (.fork (.leaf 0x3a64e95)
      (.leaf 0x948251e9470e8f)) (.fork (.leaf 0x9f3cfc1)
      (.leaf 0x9efa67c94725013f40fba3498bbf29c092c248011b))) (.fork (.fork (.leaf 0x265f29eca67)
      (.leaf 0xfbc3ee8fb02ef892a245890c)) (.leaf 0x2a78a942a289bd))) (.fork (.fork (.fork
      (.leaf 0x342c90d) (.leaf 0xaf36a792fb4bdb)) (.fork (.leaf 0x291f99c665f) (.leaf 0x2661)))
      (.fork (.fork (.leaf 0x27c534f4d1d) (.leaf 0x252b3f10fb2))
      (.leaf 0x2bcf9f4e7bf9eccfc43a14db92a18a7229a49322448125))))))

/-- A part of `db6_6`. -/
def db6_6_17 : Bank ℕ :=
  .fork db6_6_15 db6_6_16

/-- A part of `db6_6`. -/
def db6_6_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213084a)
      (.leaf 0x292ba4869103f40fca3448d08246090e)) (.fork (.leaf 0x2923351cd25)
      (.leaf 0xaf367c89ef667299c252b940cfc4347c91c))) (.fork (.fork (.leaf 0x3ec490f)
      (.leaf 0x252b2ecc90b)) (.leaf 0x2a6f99ce669))) (.fork (.fork (.fork (.leaf 0x3f18fc43f08fc0)
      (.leaf 0x93dcfcb3a64917)) (.fork (.leaf 0xa484fcf) (.leaf 0x291a9474fbc3ee8d1c))) (.fork
      (.fork (.leaf 0x267d2a64a67) (.leaf 0xaf3652b94724f73f38916243011d))
      (.leaf 0x99f267299a0fb72ee8912)))) (.fork (.fork (.fork (.fork (.leaf 0x2efcbbb)
      (.leaf 0x27bb3f18fc4)) (.fork (.leaf 0x25013f04fad) (.leaf 0x2bcd9ef4fc5051411b))) (.fork
      (.fork (.leaf 0x2923251492b) (.leaf 0x99d266a3ef4d0e2f0411d)) (.leaf 0x2bcd9f5e7c5))) (.fork
      (.fork (.fork (.leaf 0x2527) (.leaf 0xaf3cfba3a40bd9)) (.fork (.leaf 0x2a719476513)
      (.leaf 0x99fce98050c11b))) (.fork (.fork (.leaf 0x266b2f6cbbd)
      (.leaf 0x252b9448fbb3eb4bd224b090d)) (.leaf 0x291ca448fd12f40928))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2518944) (.leaf 0x2bcfa4ae921)) (.fork (.leaf 0x9a0ce99)
      (.leaf 0xa9ee928a48a911999a5123f38e8e29f493d249c145))) (.fork (.fork (.leaf 0x267124f4913)
      (.leaf 0x3ec4a9b)) (.leaf 0x29199f1e7b5))) (.fork (.fork (.fork (.leaf 0x99fe67d)
      (.leaf 0xfbc3498d082f0092c246090e)) (.fork (.leaf 0x267f94ae4f9) (.leaf 0xfb7))) (.fork
      (.fork (.leaf 0x3ec4bb5) (.leaf 0x9f3a67e997e520947250393e4fc53ee8fb03a3cd09))
      (.leaf 0xfbc3450bc0246011d)))) (.fork (.fork (.fork (.fork (.leaf 0x3474d19)
      (.leaf 0xa46a7c699ca51e3a38a8e)) (.fork (.leaf 0x99dcfbd) (.leaf 0xaf36a79a9c4945))) (.fork
      (.fork (.leaf 0xfc129c49bd) (.leaf 0xa4729123ec4d1c2f40bce248011d))
      (.leaf 0xfd03f18fbc3ec8dbb))) (.fork (.fork (.fork (.leaf 0xa712474841)
      (.leaf 0x29109ef26683a10a89)) (.fork (.leaf 0x27c999d6657) (.leaf 0x9f4a667995411b))) (.fork
      (.fork (.leaf 0x2bcf2fbcbe5) (.leaf 0x252b3ec8fb1))
      (.leaf 0xaf3e92ba4869129efe66794ace91)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2488920247891c) (.leaf 0xaf3e92ba4869122480125)) (.fork (.leaf 0x999ce81)
      (.leaf 0xaf367c69ef4fc5051411b))) (.fork (.fork (.leaf 0x250d24a490b)
      (.leaf 0xfce3f1092c2488917)) (.leaf 0x2bcd99fe671))) (.fork (.fork (.fork (.leaf 0x948651f)
      (.leaf 0x2bcf93dcfae)) (.fork (.leaf 0x2667946e4f9) (.leaf 0xfcf2f38926))) (.fork (.fork
      (.leaf 0x27c72a3ca71) (.leaf 0x2bcd94ae51c93dc11d)) (.leaf 0x9f427c69ef0fc72f1091c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f54bd1) (.leaf 0x2a7994ae5173eb8e853418a862978932)) (.fork
      (.leaf 0x94b4fb1) (.leaf 0x3f3cfba3ec0145))) (.fork (.fork (.leaf 0xbd92a1499f)
      (.leaf 0x24f73ef4fb1050c11d)) (.leaf 0x2bcfa48e91b))) (.fork (.fork (.fork
      (.leaf 0x27c7050c125) (.leaf 0x9404a71)) (.fork (.leaf 0x2bcf94ae521) (.leaf 0xfc5))) (.fork
      (.fork (.leaf 0x27d32fbcbc7) (.leaf 0x2bcda48a9113f3ca7a))
      (.leaf 0x267c99c8fba3ed8d142460914244811b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a54a91) (.leaf 0xaf3e7ba3a60e85349cbbe2ed0918245890e)) (.fork (.leaf 0x9f54e9b)
      (.leaf 0x267c99ca6683f14fba3424bba24b0916))) (.fork (.fork (.leaf 0x27c524ec91f)
      (.leaf 0x29109ef26683a3ce84)) (.leaf 0x2a719f267bf))) (.fork (.fork (.fork
      (.leaf 0x2920a47a91ca46a918) (.leaf 0xfba3ec0bd3245890c)) (.fork (.leaf 0x27cf94a6503)
      (.leaf 0xd13))) (.fork (.fork (.leaf 0x250b2f3cbb1) (.leaf 0x267e99d266a3ee8917))
      (.leaf 0x29109ef26683a0ca84)))) (.fork (.fork (.fork (.fork (.leaf 0x3a40e8e3a30e8a)
      (.leaf 0x93e4a5f)) (.fork (.leaf 0x9f2cfc5) (.leaf 0xa44e67c3ef0fba2f4892c24a8920))) (.fork
      (.fork (.leaf 0x251f2a3ca5d) (.leaf 0xaf36a71a44652b947cfbc3470d122ef8a7a24ec92a2498916))
      (.leaf 0x29229f3a67a9498e99))) (.fork (.fork (.fork (.leaf 0xbed251484b)
      (.leaf 0x9f3ca9a2a60a73)) (.fork (.leaf 0x291999d665f) (.leaf 0x2503))) (.fork (.fork
      (.leaf 0x27bb34ccd19) (.leaf 0x291ca448fce3ef0d082f4cbc0246090e))
      (.leaf 0x2bcfa4ae921a448db9))))))

/-- A part of `db6_6`. -/
def db6_6_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243c90d)
      (.leaf 0x9f227be3f18fc43ef0fb236e4d123420bbe2ed09182438127)) (.fork (.leaf 0x9474e8b)
      (.leaf 0x27be94acfbb))) (.fork (.fork (.leaf 0x3f3c92b)
      (.leaf 0xaf367be3f38fc73eecbd029cc93324b491e2434127)) (.leaf 0x2a799a0e667))) (.fork (.fork
      (.fork (.leaf 0x3f44fcb) (.leaf 0xaf3e4f73eb8d07)) (.fork (.leaf 0xa4a4fd1)
      (.leaf 0x252e94b2528))) (.fork (.fork (.leaf 0x27bb2a24a71)
      (.leaf 0x27ce99e8fbc3a64d1c3420bc0251c90e)) (.leaf 0x99fa67499a8fbd2ef0914)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f2cbc5) (.leaf 0x2bcf9eee52b940cfae3468d0629c8a5e2488920)) (.fork
      (.leaf 0x944cfb3) (.leaf 0x3f3cfba3424143))) (.fork (.fork (.leaf 0x2bcd251493b)
      (.leaf 0xa4727c899ea6703f38fb32f24127)) (.leaf 0x2a71a476913))) (.fork (.fork (.fork
      (.leaf 0x2671050c11d) (.leaf 0x946a518945a512)) (.fork (.leaf 0x2a7994be513)
      (.leaf 0x2480915))) (.fork (.fork (.leaf 0x267b2fbcbbf) (.leaf 0x252b3ec8fb03eb890c))
      (.leaf 0xa9c2a48a88))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a28a882a18a84)
      (.leaf 0xaf3e9113a60e853470bb5)) (.fork (.leaf 0x9f14e91)
      (.leaf 0xaf36928a48a9119eea67a3f28fc524ec92a2498143))) (.fork (.fork (.leaf 0x267b251c917)
      (.leaf 0xfc63ee8fb23ec0bc82ed090c)) (.leaf 0x29239f467b5))) (.fork (.fork (.fork
      (.leaf 0x9f1e7c5) (.leaf 0xaf3cfbc3ee8e99)) (.fork (.leaf 0x27c1944e503) (.leaf 0x266f)))
      (.fork (.fork (.leaf 0x3f1cbc9) (.leaf 0x99fa67499a8fbc3ee8fb03470d08248890d))
      (.leaf 0xe8634c8a8a)))) (.fork (.fork (.fork (.fork (.leaf 0x34a4d27)
      (.leaf 0xaf3ce983a1490c)) (.fork (.leaf 0x9eecfc1) (.leaf 0x291ca44a51c942cfba))) (.fork
      (.fork (.leaf 0x250d29f4a5f) (.leaf 0xa4727bc99fa67494a250d3f3cfc43ee8fb02ed4a7a2488920))
      (.leaf 0xa46a7c699ca51e3a34a8e))) (.fork (.fork (.fork (.leaf 0xa9b251c843)
      (.leaf 0x3f14fba3ec0bef2f20bbe2ed0a9b251490c)) (.fork (.leaf 0x27d799ee657) (.leaf 0x2656)))
      (.fork (.fork (.leaf 0x266734ccd13) (.leaf 0x94ae51e3eecfb2)) (.leaf
      (words [0x1c243890c2134143, 0xa7a29a0a5d24789, 0x42cdb93420bb62ed, 0x29efe67f99ae5299,
      0x292ba48691]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24a4927)
      (.leaf 0x999cfba)) (.fork (.leaf 0x99dce8f) (.leaf 0x94acfcf))) (.fork (.fork
      (.leaf 0x252b251c90b) (.leaf 0x29a411b)) (.leaf 0x29119ef67b3))) (.fork (.fork (.fork
      (.leaf 0x99ae669) (.leaf 0xaf3e4f7)) (.fork (.leaf 0x267594764f7) (.leaf 0x27d33ee8921)))
      (.fork (.fork (.leaf 0x29112a14a7b) (.leaf 0xaf3667499a651c93e4fbb342411d))
      (.leaf 0xa48a918a438fcf)))) (.fork (.fork (.fork (.fork (.leaf 0x342cd09)
      (.leaf 0x9f4cd1c3420bb424ac90e050c11d)) (.fork (.leaf 0x99bcfbb)
      (.leaf 0x2bcda46cbed2a6c92c24a8843))) (.fork (.fork (.leaf 0x3a3ca95)
      (.leaf 0x251d93dcfb1347011d)) (.leaf 0x92c24889182438861))) (.fork (.fork (.fork
      (.leaf 0x2927) (.leaf 0x94a4a99)) (.fork (.leaf 0x27bb99a6657) (.leaf 0xbc5))) (.fork (.fork
      (.leaf 0x29232fb4bd1) (.leaf 0x9f227be2484127)) (.leaf 0x9efca8529cc91f))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2eccbb1) (.leaf 0xfbc2f00917)) (.fork (.leaf 0xa484e8f)
      (.leaf 0x2925a440fc5051411b))) (.fork (.fork (.leaf 0x27cf251c923)
      (.leaf 0xfbc3ee8e9b3a3ca672458145)) (.leaf 0x2a7b9f467bb))) (.fork (.fork (.fork
      (.leaf 0xa9c2a6e) (.leaf 0xaf3e7cf3f18fbd3ec8bef2f20bc72ed0920)) (.fork (.leaf 0x291f947650b)
      (.leaf 0x3f3c920))) (.fork (.fork (.leaf 0x25212f94bb3)
      (.leaf 0x2bcda48a52893e4fbb24b092a243411d)) (.leaf 0x27d299fa52a3a6ca9a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3eccfaf) (.leaf 0xaf3e51c3a3c125)) (.fork (.leaf 0x9f3cfc7)
      (.leaf 0xfc23ec4d1a2fbc11d))) (.fork (.fork (.leaf 0x26672a2ca67)
      (.leaf 0x291ba444fcf3ee8a7a)) (.leaf 0x3a68e903a18db9))) (.fork (.fork (.fork
      (.leaf 0x3474921) (.leaf 0xa4427bc99a0a84)) (.fork (.leaf 0x292999ee65f) (.leaf 0x27d7)))
      (.fork (.fork (.leaf 0x27cf351cd1b) (.leaf 0xfb23ec0d09)) (.leaf
      (words [0x662480912243011d, 0xd082f20bbc2ee8a, 0xf0cfba3a14db9347, 0x499da67499aa6573,
      0x27d])))))))

/-- A part of `db6_6`. -/
def db6_6_20 : Bank ℕ :=
  .fork db6_6_18 db6_6_19

/-- A part of `db6_6`. -/
def db6_6_21 : Bank ℕ :=
  .fork db6_6_17 db6_6_20

/-- A part of `db6_6`. -/
def db6_6_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2108840) (.leaf 0xa4ae91aa44092b))
      (.fork (.leaf 0x292134f4d29) (.leaf 0x94ae5033f18fc43470922248091c))) (.fork (.fork
      (.leaf 0xe8b24ec85f) (.leaf 0x2bcd9f4a51d3a60917)) (.leaf 0x2a7199de667))) (.fork (.fork
      (.fork (.leaf 0x3ef4fb9) (.leaf 0x9f38e993490bbf248090c)) (.fork (.leaf 0xa464fcd)
      (.leaf 0x3ef4fb13470a68))) (.fork (.fork (.leaf 0x26712a4ca69) (.leaf 0x2bcd94ae5213eb8d06))
      (.leaf 0x949a51c9448fb1)))) (.fork (.fork (.fork (.fork (.leaf 0x2f00bbe2ef0bba)
      (.leaf 0xaf3e4f93f18fbc3ec8e983a14d1c2efc92a)) (.fork (.leaf 0xa4ace99)
      (.leaf 0x99a4fce3f14fba))) (.fork (.fork (.leaf 0x29252514927)
      (.leaf 0x3ef0fba3a6ce8f299c145)) (.leaf 0x2bcd9f3e7c5))) (.fork (.fork (.fork
      (.leaf 0x9474145) (.leaf 0xaf3cfc43ee8fb02fbca9b2184842)) (.fork (.leaf 0x292594a650b)
      (.leaf 0x9f48fce2ed092b))) (.fork (.fork (.leaf 0x26612f44bbd)
      (.leaf 0xa4725173f38fcc3eb492b)) (.leaf 0x291ca448fcd2f40928))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x24c8930) (.leaf 0xaf3e91ca44a7bf9eea7b33f38fca3a14d272f6cbb5)) (.fork
      (.leaf 0x9a04e99) (.leaf 0xaf36a71a4a2922a4466663f28fc53a38d2729e8926))) (.fork (.fork
      (.leaf 0x266724c4915) (.leaf 0x3a60a9b)) (.leaf 0x291b9f1e7b3))) (.fork (.fork (.fork
      (.leaf 0x99de673) (.leaf 0xaf3e7ce99e8fbc3a64d09)) (.fork (.leaf 0x267b94ae4f7)
      (.leaf 0x9474fba))) (.fork (.fork (.leaf 0x29232a7ca7d) (.leaf 0x2bcd99a252b9470fbb342411d))
      (.leaf 0xfbc3450bc0246011b)))) (.fork (.fork (.fork (.fork (.leaf 0x3454d13)
      (.leaf 0xaf3e5123f1ce983a14bb4)) (.fork (.leaf 0x99e4fbb) (.leaf 0xa46a67d3ee8143))) (.fork
      (.fork (.leaf 0xfb7299c9bd) (.leaf 0x9f2a5133474bc62478125)) (.leaf 0xfd03f18fbc3ec8db9)))
      (.fork (.fork (.fork (.leaf 0xa67244c841) (.leaf 0x2bcf3ee8bb4)) (.fork (.leaf 0x27c799ce655)
      (.leaf 0x27d299e811d))) (.fork (.fork (.leaf 0x2a7b2fbcbdb) (.leaf 0xfc53ec4920))
      (.leaf 0x27bf945ca87)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2464915)
      (.leaf 0x2bcfa4ae921a448d1c2480125)) (.fork (.leaf 0x94b4e99) (.leaf 0x9f1a7bd94acd09)))
      (.fork (.fork (.leaf 0x2503247c90b) (.leaf 0x3f18fbb347092b2488916)) (.leaf 0x2a7999ee66f)))
      (.fork (.fork (.fork (.leaf 0x2524948a520947a51c) (.leaf 0xaf3e4f73eb8a8b)) (.fork
      (.leaf 0x2667944e4f9) (.leaf 0xa472912a4466673f38fca349ca85299c84d))) (.fork (.fork
      (.leaf 0x27c52a4ca71) (.leaf 0xfba3ec0d27246090e)) (.leaf 0x9f527ca9f00fc32f20920)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f54bcf) (.leaf 0xaf3e66693e4fc63a60e853470920)) (.fork
      (.leaf 0x9474fb3) (.leaf 0x27c89ef4fcf3ee8fb02ed011b))) (.fork (.fork (.leaf 0xbc729cc9a1)
      (.leaf 0x252193dcfbd3ec411d)) (.leaf 0x2bcda48e919))) (.fork (.fork (.fork (.leaf 0x9eec127)
      (.leaf 0x3eb49bd)) (.fork (.leaf 0x2bcf94be51d) (.leaf 0xd1d))) (.fork (.fork
      (.leaf 0x27c92f94bc7) (.leaf 0x9f227bd3f3cfc43ec8d263420bb4243811b))
      (.leaf 0x99fe67699b2529942cd143420bb62ed0a7d29cca68297491c243890c2134843))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a54a8f) (.leaf 0x349cbd3)) (.fork (.leaf 0x9f3ce9b)
      (.leaf 0x2bcda9c67bb9998fc5))) (.fork (.fork (.leaf 0x27bf24cc91f) (.leaf 0xaf36a7ba9bc93b))
      (.leaf 0x2a719f167bd))) (.fork (.fork (.fork (.leaf 0x2916a452912a44290e)
      (.leaf 0xe8b2f8c93b)) (.fork (.leaf 0x27cf94ae501) (.leaf 0xd0f))) (.fork (.fork
      (.leaf 0x25012f14bb1) (.leaf 0x291099a665f3f3cbbb)) (.leaf 0xe9a3518a9e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a14e83) (.leaf 0xa9e652b945cbb3)) (.fork (.leaf 0x9f14fc1)
      (.leaf 0x3ee8d1d24b092a))) (.fork (.fork (.leaf 0x251d2a4ca5d)
      (.leaf 0x3ef0d1c3448bce2ef8a7a24a8926245890c2428908)) (.leaf 0xa49a7d299fa52a3a54a9a)))
      (.fork (.fork (.fork (.leaf 0xbe324ec84b) (.leaf 0xa4967c73f28fc53488a9b29e8a702474127))
      (.fork (.leaf 0x291399ae661) (.leaf 0x24f8))) (.fork (.fork (.leaf 0x267b351cd11)
      (.leaf 0x2a71a49291ca46a918a44a7bf999e5013ef0fb23448d082a14921))
      (.leaf 0xa4869119eee66e99b251a9460a8e2a1c143))))))

/-- A part of `db6_6`. -/
def db6_6_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243490b) (.leaf 0x27c89ef8fc42484127))
      (.fork (.leaf 0x9464e85) (.leaf 0x2a7994ae5173eb8e853418a86))) (.fork (.fork
      (.leaf 0x3f14923) (.leaf 0x2bcd9f4a67194a8e98)) (.leaf 0x2a7999fe667))) (.fork (.fork (.fork
      (.leaf 0x3f40fce3f30fca) (.leaf 0xaf3e7d39f4266993dcfbc3ec8d1d3468bbe2ed0a9b2460916)) (.fork
      (.leaf 0xa4acfcf) (.leaf 0x291a3ee8920))) (.fork (.fork (.leaf 0x27b529f4a73)
      (.leaf 0x9ece6669448fbc3a14d1c3420bc029f4a71247890e)) (.leaf 0x99ea6709998fbb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2f1cbc5) (.leaf 0xaf3e7bb94ae5033eb8d06297891f)) (.fork
      (.leaf 0x9464fb1) (.leaf 0xfcf3f18fba2f1891e245c145))) (.fork (.fork (.leaf 0x2a792514931)
      (.leaf 0x2925a4729189f22674948251c)) (.leaf 0x2a6fa46e911))) (.fork (.fork (.fork
      (.leaf 0x2671051411b) (.leaf 0xaf3e5293ee8e90)) (.fork (.leaf 0x2a7994ae513)
      (.leaf 0x9954d1d299c913))) (.fork (.fork (.leaf 0x267f2fbcbbd)
      (.leaf 0x94ae51f3ee8fb23ec0fad349890c)) (.leaf 0xa9e2a50a8a))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x29c8a70) (.leaf 0x27b39954125)) (.fork (.leaf 0x9f14e8b)
      (.leaf 0xaf369229eea67a3f1411d))) (.fork (.fork (.leaf 0x267f251c915)
      (.leaf 0xaf3e52b9470e98)) (.leaf 0x29299f3e7b3))) (.fork (.fork (.fork (.leaf 0x9f067bd)
      (.leaf 0x2bcf9ef65033eb8d062f28bc829cc9222480909)) (.fork (.leaf 0x27bd944e503)
      (.leaf 0xbc1))) (.fork (.fork (.leaf 0x3f14bc9)
      (.leaf 0x99d266a942cfc53ee8fb03eb8d08243011d)) (.leaf 0x3f40d282f5092c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x349cd23) (.leaf 0x3f18d1e2f28922)) (.fork (.leaf 0x9a04fbd)
      (.leaf 0xfb1349cbce24a8926))) (.fork (.fork (.leaf 0x250329cca5f) (.leaf 0xfc53474125))
      (.leaf 0xa46a7c699ca51e3a2ca8e))) (.fork (.fork (.fork (.leaf 0xa9124f4843)
      (.leaf 0xfc53ee8fb02fbcbc82ef8bb42a6ca89251490d)) (.fork (.leaf 0x27d199ee657)
      (.leaf 0x27d3))) (.fork (.fork (.leaf 0x251d34f4d07)
      (.leaf 0x2bcd99d66553f00d182f00bbe247c918245811b))
      (.leaf 0xaf3e92ba4869129efe7b594aa529942cdb93420bb62ed0a7a297490e243084d)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x248c921) (.leaf 0xa9e67d29eea6723a60e85245c11b)) (.fork
      (.leaf 0x99c4e8d) (.leaf 0x94acfbb))) (.fork (.fork (.leaf 0x252124f490b)
      (.leaf 0x267f94a64f93ec4915)) (.leaf 0x2bcf99ee673))) (.fork (.fork (.fork (.leaf 0x998265e)
      (.leaf 0x27ce947a50d3f30fbc3ee8fb23a64916)) (.fork (.leaf 0x2671948e4f7)
      (.leaf 0x9434fbc3470d123420bce2ef892a2498916))) (.fork (.fork (.leaf 0x27cf2a74a73)
      (.leaf 0xaf3667b99a4bbb)) (.leaf 0xa49a91ca448fcd2f40928)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3424d07) (.leaf 0x2bcf93e4e983a14d1c)) (.fork (.leaf 0x999cfb9)
      (.leaf 0xfcf3ee8d1d))) (.fork (.fork (.leaf 0x3a1ca89) (.leaf 0x9f4e7b39474fb1347011d))
      (.leaf 0x24a091e245090a2184842))) (.fork (.fork (.fork (.leaf 0xa464143) (.leaf 0x9474a95))
      (.fork (.leaf 0x27bf999e655) (.leaf 0x92b))) (.fork (.fork (.leaf 0x29232fbcbcf)
      (.leaf 0x27c89ef8fbc2f48bc82f18bc42ed092a2430127))
      (.leaf 0xa472912997cfce2f00bbe29f4a67249c918245884d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c20b06) (.leaf 0xaf3e4f93ebce983a14d1c)) (.fork (.leaf 0xa464e91)
      (.leaf 0xaf3e925a488fc53ee8143))) (.fork (.fork (.leaf 0x27cf2514921)
      (.leaf 0xa9c691ba444927)) (.leaf 0x2a799f5e7bb))) (.fork (.fork (.fork (.leaf 0xa4ae925)
      (.leaf 0xaf3cfba3ec0faf2fbc921)) (.fork (.leaf 0x2917944e50d) (.leaf 0x27d33470bb4248011d)))
      (.fork (.fork (.leaf 0x251f2f8cbb1) (.leaf 0xaf3652893e4fbb3498d0824ac11d))
      (.leaf 0xa48a7ce99e8e99)))) (.fork (.fork (.fork (.fork (.leaf 0x3ec8fb03eb8fac)
      (.leaf 0x2bcf3a60e8e)) (.fork (.leaf 0x9f54fc5) (.leaf 0xa44e67c9434fba))) (.fork (.fork
      (.leaf 0x26672a1ca67) (.leaf 0xfbc3ee8fb02ef890d)) (.leaf 0x2a78a942a289bf))) (.fork (.fork
      (.fork (.leaf 0x344c919) (.leaf 0x2f5092b)) (.fork (.leaf 0x292399ee65f) (.leaf 0xe98)))
      (.fork (.fork (.leaf 0x27c534dcd1f) (.leaf 0x252b3ec8d273420bb4))
      (.leaf 0x9a0267699b0d132ee8a66244811d))))))

/-- A part of `db6_6`. -/
def db6_6_24 : Bank ℕ :=
  .fork db6_6_22 db6_6_23

/-- A part of `db6_6`. -/
def db6_6_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x243890c2428908)
      (.leaf 0xaf3e7d29ee8e983a1490d)) (.fork (.leaf 0x292b351cd29) (.leaf 0x3f1cfc43ecc920)))
      (.fork (.fork (.leaf 0x3eec917) (.leaf 0x2bcd9efa6703f2cfc73ec4a7324cc91e245c127))
      (.leaf 0x2a6f99c666b))) (.fork (.fork (.fork (.leaf 0x3f1cfc1)
      (.leaf 0x27ce9f1a7bc9ece6573a64d082f24a7129a4917)) (.fork (.leaf 0xa47cfd1)
      (.leaf 0xa46a7d29474fba))) (.fork (.fork (.leaf 0x267b2a74a69) (.leaf 0xaf34bed251493d))
      (.leaf 0x9a0267699b0fb72ef8916)))) (.fork (.fork (.fork (.fork (.leaf 0x2efcbbd)
      (.leaf 0x2bcf93e4fd13f18fbc3ec8e983a14d1c)) (.fork (.leaf 0x250b3f2cfad) (.leaf 0x3f14fba)))
      (.fork (.fork (.leaf 0x2923251492d) (.leaf 0xa464fce)) (.leaf 0x2bcf9f567c5))) (.fork (.fork
      (.fork (.leaf 0x2657049c11d) (.leaf 0x2bcf9f3cfbd2ed4947)) (.fork (.leaf 0x2a71948e513)
      (.leaf 0xaf3667f99ccbe3))) (.fork (.fork (.leaf 0x26712f8cbbd) (.leaf 0xfc53498d0824a890c))
      (.leaf 0x3498d1c3448d08))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x268099e)
      (.leaf 0x944cbb5)) (.fork (.leaf 0x9eece83) (.leaf 0xa444fce3f14fba29e8145))) (.fork (.fork
      (.leaf 0x267124ec915) (.leaf 0x252b94764f9)) (.leaf 0x29239f3e7b3))) (.fork (.fork (.fork
      (.leaf 0x9ed27b2) (.leaf 0x2bcfa49667299a0fc63ef0d1c3420bc8248890d)) (.fork
      (.leaf 0x27b59436503) (.leaf 0xfbd))) (.fork (.fork (.leaf 0x3eccbb5) (.leaf 0x99ecfba))
      (.leaf 0xfc63478bca2488125)))) (.fork (.fork (.fork (.fork (.leaf 0x3474d1b)
      (.leaf 0x250b29cc125)) (.fork (.leaf 0x99ecfb9) (.leaf 0xa47251c942cfba248011d))) (.fork
      (.fork (.leaf 0xfcd29f49bf) (.leaf 0x2bcd94ae4f93ec411d)) (.leaf 0xa4427bc99a25143a0ca84)))
      (.fork (.fork (.fork (.leaf 0xa7d24a4843) (.leaf 0xa4427bc99a0e9a2a6ca84)) (.fork
      (.leaf 0x27d399ee655) (.leaf 0x9f4a655))) (.fork (.fork (.leaf 0x2503346cd07)
      (.leaf 0x27c894acfcf3f10fb23448920)) (.leaf 0x942e501)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x248491d) (.leaf 0x99fa67499a8fba2f14a7129a492a2430125)) (.fork
      (.leaf 0x999ce87) (.leaf 0x9ef652b))) (.fork (.fork (.leaf 0x251324c490b)
      (.leaf 0xfc63f10bc824ac920)) (.leaf 0x2bcf99f6671))) (.fork (.fork (.fork (.leaf 0x94ae529)
      (.leaf 0x24f73ef0fb23a64bbe2ed0920245890c)) (.fork (.leaf 0x266b945e4f9)
      (.leaf 0x3ef0d1c3448bce2ef892a24989162428908))) (.fork (.fork (.leaf 0x27c92a44a73)
      (.leaf 0x267e99d266a3ef0fba3ec0d0924b092a)) (.leaf 0xa49291aa440fcb2f38926)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2f68bd8) (.leaf 0xaf3e4f93f18e983a14d1c)) (.fork (.leaf 0x26553f04fb7)
      (.leaf 0x27d39a0266c9954fc43ef4d263420bd22ee8bb4050c11d))) (.fork (.fork (.leaf 0xbe52a449a1)
      (.leaf 0x99d266a93dcfb13470bbe2ec411d)) (.leaf 0x2bcda9e6a6f))) (.fork (.fork (.fork
      (.leaf 0x27c90514127) (.leaf 0x944ca87)) (.fork (.leaf 0x27bb999e655) (.leaf 0xbc9))) (.fork
      (.fork (.leaf 0x27cf2fbcbc9) (.leaf 0xa4729123f38fb1344c11b))
      (.leaf 0xa4a291ea450fcb34a0d27))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a78a9c2a68a98) (.leaf 0x3f40fc63ef0fb2)) (.fork (.leaf 0xa454e85)
      (.leaf 0xa444fce3f14fba))) (.fork (.fork (.leaf 0x27cf251c91d)
      (.leaf 0x9f167bd3a6ce8f2a38145)) (.leaf 0x2a719f167c3))) (.fork (.fork (.fork
      (.leaf 0xa48691b) (.leaf 0xfba3ec0bc9245890c)) (.fork (.leaf 0x2913944e50b)
      (.leaf 0xaf36922a4426743a6411d))) (.fork (.fork (.leaf 0x25132f64bb3)
      (.leaf 0x3f3cd082ed0921)) (.leaf 0x29109ef26683a14a84)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a44e8f) (.leaf 0xa5f)) (.fork (.leaf 0x9f14fc7) (.leaf 0x291399f25133ee892a)))
      (.fork (.fork (.leaf 0x265529c4a67) (.leaf 0xaf3652b94724f73eec11d))
      (.leaf 0xa49a7d299fa52a3a6ca9a))) (.fork (.fork (.fork (.leaf 0x342490d)
      (.leaf 0x29259f1e7b399a0fcf3a28e8734d8bc52a38a8429e8145)) (.fork (.leaf 0x291b99ce65f)
      (.leaf 0x250b))) (.fork (.fork (.leaf 0x27bb34ccd1d) (.leaf 0xa9c691ba444bcf))
      (.leaf 0xa9e69139ee8e983a14a87))))))

/-- A part of `db6_6`. -/
def db6_6_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2454913) (.leaf 0xaf3e92ba484db9))
      (.fork (.leaf 0x9474e91) (.leaf 0x27be94ac921))) (.fork (.fork (.leaf 0x3f4492b)
      (.leaf 0x27c69f10e8f2a38a73)) (.leaf 0x2a7999f6669))) (.fork (.fork (.fork (.leaf 0x93e24f6)
      (.leaf 0x3f38fc43ee8fb0)) (.fork (.leaf 0x265f942e4f7) (.leaf 0x2f449a1))) (.fork (.fork
      (.leaf 0x27bd2a14a71) (.leaf 0x2bcd9ece52b3ef0e853488d1c342092c2470918243011d))
      (.leaf 0x9f4a7c89ef8fc12f1891e)))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc7)
      (.leaf 0x27d33f10bc42470143)) (.fork (.leaf 0x9474fad) (.leaf 0xfcf3ee8d09))) (.fork (.fork
      (.leaf 0xbb1297499f) (.leaf 0xfbd3ec4d27)) (.leaf 0x2a7ba48e911))) (.fork (.fork (.fork
      (.leaf 0x99ec11b) (.leaf 0xa45a914a44a910)) (.fork (.leaf 0x2a7b94ae517) (.leaf 0x2f1c920)))
      (.fork (.fork (.leaf 0x27b52f44bc7) (.leaf 0xd132efc11b)) (.leaf 0x3a14a9b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a2ca85) (.leaf 0x2669945e4f93a14a5f)) (.fork (.leaf 0x9f2ce91)
      (.leaf 0x2a719eecfc52f94947))) (.fork (.fork (.leaf 0x27b3249c91d)
      (.leaf 0xfba3ec8fb02ed090c)) (.leaf 0x2a6f9f267bb))) (.fork (.fork (.fork (.leaf 0x9f2e7c9)
      (.leaf 0xaf3e6709470e8f)) (.fork (.leaf 0x27c7947e501) (.leaf 0x2679))) (.fork (.fork
      (.leaf 0x3f3cbd5) (.leaf 0xaf367c699565283f14fba3ec0d08243411d)) (.leaf 0x3a40d3c2a50143))))
      (.fork (.fork (.fork (.fork (.leaf 0x34f4d37) (.leaf 0xaf3e5213a3c125)) (.fork
      (.leaf 0x9f04fc5) (.leaf 0x3f18fbc3ec4d142f20918))) (.fork (.fork (.leaf 0x25132a24a5d)
      (.leaf 0xa47267e99d25289434fcf3ec0d1d2450125)) (.leaf 0x29189f126709470e8f))) (.fork (.fork
      (.fork (.leaf 0xbb3242c84d) (.leaf 0x9ece4f929eca73)) (.fork (.leaf 0x2913999e65f)
      (.leaf 0x11d))) (.fork (.fork (.leaf 0x267734f4d13) (.leaf 0x252b3f3cfc43ec8917))
      (.leaf 0x9eccd1c3420a7d29c4a692474912)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24b4927) (.leaf 0x291ca448fce3ec4d1c2f4c922)) (.fork (.leaf 0x99e4e8f)
      (.leaf 0x291ca448fce3f14d09))) (.fork (.fork (.leaf 0x2657247c915)
      (.leaf 0x252a3ee0fb13a60d102a68a68)) (.leaf 0x29119eee7b5))) (.fork (.fork (.fork
      (.leaf 0x267899da67499ca670) (.leaf 0x2bcfa48e7ce99f65293f10fc23a64d1d)) (.fork
      (.leaf 0x2671947e4f9) (.leaf 0x267f9470fba))) (.fork (.fork (.leaf 0x291d2a44a7d)
      (.leaf 0xfbb3ec8d09)) (.leaf 0x85e2128840)))) (.fork (.fork (.fork (.fork (.leaf 0x344cd0f)
      (.leaf 0x945e50d3a14a5f)) (.fork (.leaf 0x99b4fbd) (.leaf 0x3f3cfbc3ee8bbe))) (.fork (.fork
      (.leaf 0x3a64a9d) (.leaf 0x99fa66a94ae4f73ec4d1d245c11d)) (.leaf 0xbd22f20bbe2ed0b09)))
      (.fork (.fork (.fork (.leaf 0xaf3c145) (.leaf 0x94a251e3eb8bb5)) (.fork (.leaf 0x27bf99ae657)
      (.leaf 0x27d299ee657))) (.fork (.fork (.leaf 0x29232fbcbd3)
      (.leaf 0x2bcd9f227be94ae524948a5013f10fbc3420bc02ed8bb4243890c))
      (.leaf 0xa9c691ca44a675997cfce3f28d222f00bbe2a14a7a212c841))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2edcbb1) (.leaf 0x9eecd333478d1c)) (.fork (.leaf 0xa48ce97)
      (.leaf 0x2a6f99da67499b266a99a65213f40fc53ee8d262f64a85242811d))) (.fork (.fork
      (.leaf 0x291324cc929) (.leaf 0xfba3a6ce8f2f4ca73245c145)) (.leaf 0x2a7b9f3e7bd))) (.fork
      (.fork (.fork (.leaf 0xaf3abcc) (.leaf 0x29259f3e67294a64f93ef4d102fbcbc72a78a9c)) (.fork
      (.leaf 0x2919947e50d) (.leaf 0xd1c2ed4920))) (.fork (.fork (.leaf 0x252b2fbcbb3)
      (.leaf 0x3ef0d272f38bbe29e8926245890c)) (.leaf 0x25289478faf2ec0908)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3ef0fba3ee0fb6) (.leaf 0x24f73a64bed2ed094724809162430143)) (.fork
      (.leaf 0xa454fcf) (.leaf 0x267c3ec4d1c2f20bbe2480143))) (.fork (.fork (.leaf 0x26672a14a69)
      (.leaf 0xa4729189f127b33ee8fb03498d1c3420bbe243411d)) (.leaf 0x3a68e903a18dbb))) (.fork
      (.fork (.fork (.leaf 0x347c921) (.leaf 0xfbb2f3c91d)) (.fork (.leaf 0x292399f6661)
      (.leaf 0x27d0))) (.fork (.fork (.leaf 0x27d5351cd1d) (.leaf 0x27c79ef491d))
      (.leaf 0x99fa67499a8fba2ef0917))))))

/-- A part of `db6_6`. -/
def db6_6_27 : Bank ℕ :=
  .fork db6_6_25 db6_6_26

/-- A part of `db6_6`. -/
def db6_6_28 : Bank ℕ :=
  .fork db6_6_24 db6_6_27

/-- A part of `db6_6`. -/
def db6_6_29 : Bank ℕ :=
  .fork db6_6_21 db6_6_28

/-- A part of `db6_6`. -/
def db6_6_30 : Bank ℕ :=
  .fork db6_6_14 db6_6_29

/-- The clauses of the refutation of the board 6_6. -/
def db6_6 : Bank ℕ :=
  db6_6_30

end RACatalog.S4N0.RA2997
