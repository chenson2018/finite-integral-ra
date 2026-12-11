/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_13 of $2997_{3013}$

The board of the chart 13 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db6_13.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_13. -/
def board6_13 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x822184430886110c, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x2106306d6b5ad0f7, 0x318def7bdef21083, 0x609ad6b5ad0f78c6,
        0xdef790847bde420c, 0xad6b5ad0318c6f7b, 0x23def7bde420c131, 0xb5ad0318c6f7bc84,
        0xef18c641826322d6, 0xd031bde4211ef7bd, 0x8c6304c8422d6b5a, 0x7908f7bc6318c631,
        0x990841ad6b5ad0f, 0xe318c6318c637bde, 0xdef23def7bc2423d, 0xfffffffff98c1f18,
        0x23def7bc6fffffff, 0xffffff9826f18def, 0xef7bc4ffffffffff, 0xfff84c6f18def23d,
        0xbc2fffffffffffff, 0xffff31bde47bdef7, 0xffffffffffffcc60, 0xf31bde47bdef7bc6,
        0xfffffffffcc137ff, 0xbde47bdef7bc4fff, 0xffffffc2637fff31, 0xf7bdef7bc2ffffff,
        0x6307fffffff31bc8, 0xdef7bc6ffffffffe, 0xbfffffff31bc8f7b, 0x7bc4ffffffffe609,
        0xfffff31bc8f7bdef, 0x2ffffffffe131bff, 0xff3791ef1bdef7bc, 0xfff3183fffffffff,
        0x791ef1bdef7bc6ff, 0x304dfffffffffff3, 0xef1bdef7bc4fffff, 0xdfffffffffff3791,
        0xbdef7bc2fffff098, 0xffffffffff23c631, 0xf7bc4ffcc1ffffff, 0xfffffff23c631bde,
        0xc2ffc26fffffffff, 0xfff478c637bdef7b, 0x7ffffffffffffff, 0x478c637bdef7bc43,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x76000000000, 0x0, 0x38c000000000000, 0x0, 0xc000000000000000, 0x1c0, 0x0, 0xe00840, 0x0,
        0x30001c0000, 0x0, 0xc000380000000])⟩

/-- A part of `db6_13`. -/
def db6_13_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c084)
      (.leaf 0x2a7d52a86e4341e70ec074c)) (.leaf 0x5bde75f369)) (.fork (.fork (.leaf 0x226e879)
      (.leaf 0x2b76a9a4351e70e8c700)) (.leaf 0xb6e5b490e475a))) (.fork (.fork (.fork
      (.leaf 0x2dab6d3) (.leaf 0x129293c45fd5a295e)) (.leaf 0x16f2b74334d548874)) (.fork (.fork
      (.leaf 0x6025802bc5) (.leaf 0x44ce25896842f1d6ce000c2))
      (.leaf 0x572ab895ba93cad892d086a4342190ec274c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1912c83) (.leaf 0xec1ed4b6955db683b3f1804adb5672b2923a8ba44da190e046d9))
      (.leaf 0x26ed25e8a3339979c88d)) (.fork (.fork (.leaf 0x45855a2a77) (.leaf 0xc05))
      (.leaf 0x1593a39c94248d24292048d1a0cb6343ca184e94746))) (.fork (.fork (.fork
      (.leaf 0x1bbe757) (.leaf 0x5fe2d815b6ad1)) (.leaf 0x94945e98048bb)) (.fork (.fork
      (.leaf 0x57762ff12d) (.leaf 0x2bab5c7946ca0a48923e8b52b452dc0c1)) (.leaf 0xa54aa550f0760)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x12ba95b)
      (.leaf 0x29894b09d64e9a51900a7792ba552aa8a54329c94807a7)) (.leaf 0x7196bab5cb)) (.fork (.fork
      (.leaf 0x225a95f) (.leaf 0x275f39e9ca4e295147a7)) (.leaf 0x129293e4935956b95552aa00f4e732)))
      (.fork (.fork (.fork (.leaf 0x26ae0c1) (.leaf 0x1d0ce7272f)) (.leaf 0x30197bc0e0)) (.fork
      (.fork (.leaf 0x4e85c52dcf) (.leaf 0xda92d8d52a6e2)) (.leaf 0x1c65941ab6d2d07a7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x24a324f) (.leaf 0x6802b6d0dc79d)) (.leaf 0x3429a00b63)) (.fork
      (.fork (.leaf 0x2fd2acb) (.leaf 0x928aaa52d0761))
      (.leaf 0x71a6b2ad0867f3305934c905b1aa7cea4750))) (.fork (.fork (.fork (.leaf 0x4d74eae741)
      (.leaf 0x545a57cf4e79d)) (.leaf 0x571a95cd06)) (.fork (.fork (.leaf 0x5b564eb24d)
      (.leaf 0x16d9)) (.leaf
      (words [0x8793d39d74eae701, 0x550aa254aa5a12b8, 0x472014ef26032b6d, 0x3ec5ae2711248914,
      0xb7bdb729894b0a]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa)
      (.leaf 0x15c0ade56e28e717e68333f980caa554fa5a50f28683d39d74eae74d)) (.leaf 0x6d269734a5))
      (.fork (.fork (.leaf 0x5b7514a873) (.leaf 0x1c6fdaad77eb774a99d7cd726acad154caa44f4e797))
      (.leaf 0x117889c34296c6a9f54aa1e50c072e))) (.fork (.fork (.fork (.leaf 0x38dfc6d)
      (.leaf 0x36a306679f38d193ac846022fe9594a5c4191e8ce06087)) (.leaf 0x2478ff86e4)) (.fork (.fork
      (.leaf 0x251ecad) (.leaf 0x57569894bba5845aa250cca5d92d815a2aa954daa552d08753b09d4ce9a6da))
      (.leaf 0x572e507272928b3e96c4865)))) (.fork (.fork (.fork (.fork (.leaf 0x10488234112085040)
      (.leaf 0x36a5b44685b4199fabfd56b2b3137c9b43ce1e58e046d9)) (.leaf 0x249524091b32a9724969))
      (.fork (.fork (.leaf 0x4e855c2a87) (.leaf 0x572a96536294b2b412e672e))
      (.leaf 0x180cb955b1a5a10f2860))) (.fork (.fork (.fork (.leaf 0x20b679d) (.leaf 0x2010ff4702))
      (.leaf 0x1c5e6022fe57b8bd25e4271915c796)) (.fork (.fork (.leaf 0x4e9e52722d)
      (.leaf 0x15c656d2a54eac750)) (.leaf 0x5725a02b625472190eac74d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x54f2a71534a98) (.leaf 0x2ded6ec67f3355550878))
      (.leaf 0x20acf3e7132fd95bc79d)) (.fork (.fork (.leaf 0x6cfd37e9b5)
      (.leaf 0xe36d77eb9f3a69b4ab2d51c9734321e9cea4742)) (.leaf 0x9b1c92d776b95))) (.fork (.fork
      (.fork (.leaf 0x22ecf466db) (.leaf 0x4e6da14adb568a9dd0dc72f))
      (.leaf 0x2b895ba6022fe97b8bd25e42ec50d0750)) (.fork (.fork (.leaf 0x49d62bb10d)
      (.leaf 0x14a1)) (.leaf 0x9d245ed800a7252025c92d09633d19cf8e046d9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x274b39f) (.leaf 0x38c539f941c94180cbf85fb2b6d50095a4ac21e0f4e74d))
      (.leaf 0x38d5b52600a7491747a2)) (.fork (.fork (.leaf 0x44a5762b89)
      (.leaf 0xae4d6fa6bd24691e3bf1bc8a9f4b42178ec20c3)) (.leaf 0x93c34016c486a4342190ec274c)))
      (.fork (.fork (.fork (.leaf 0x6d4cf46785) (.leaf 0x16c2a8b4b61e9cf38728))
      (.leaf 0x564d752b63)) (.fork (.leaf 0x51c66b334f)
      (.leaf 0x16e392845ae22aadb43c1d00e7c72e))))))

/-- A part of `db6_13`. -/
def db6_13_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe96749)
      (.leaf 0x14c65fe2a895308743ce9d80eae74d)) (.leaf 0x71b675f399)) (.fork (.fork
      (.leaf 0x26ba86f) (.leaf 0x15955b02a9553c86e)) (.leaf 0x9d22a292e47a7))) (.fork (.fork (.fork
      (.leaf 0x1912c88643b21990a) (.leaf 0xff139f1cf0e54728)) (.leaf 0x38d5c60683ab5937c8a6))
      (.fork (.fork (.leaf 0x410d9f6c97) (.leaf 0x760e9874b08b62a552e674d))
      (.leaf 0x93e49c92c4732)))) (.fork (.fork (.fork (.fork (.leaf 0x1a16d05)
      (.leaf 0x36af17f5b02b6d2bc7a7)) (.leaf 0x43921a10bc7fb)) (.fork (.fork (.leaf 0x49f55aaa7b)
      (.leaf 0x21910bc74d)) (.leaf 0x2b8b12e89544992be728))) (.fork (.fork (.fork (.leaf 0x1e0e761)
      (.leaf 0x248924291eb2b1728963)) (.leaf 0x3444bdd)) (.fork (.fork (.leaf 0x6d262e315d)
      (.leaf 0xaded1cd52a756))
      (.leaf 0x15dead7569298d48c8073bd9dd8c06554a6612e09664ae24f8eb875a))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x135e9ad) (.leaf 0x459a2b8c045fd2e252b472a)) (.leaf 0x71b6def6db))
      (.fork (.fork (.leaf 0x4a4d3a6965) (.leaf 0x25049723d39d58e9872e)) (.leaf
      (words [0x8643d39d5ce020c1, 0x714aa554faa010f2, 0x94226acd5655ae55, 0xee57227493699414,
      0x16d3a])))) (.fork (.fork (.fork (.leaf 0x16e5)
      (.leaf 0x5b8a736d0a56dab450d88653ae1ce4e5e702)) (.leaf 0x26cd24e89b225111488043aa0e9060826))
      (.fork (.fork (.leaf 0x45c60b2feb) (.leaf 0x701)) (.leaf 0x648b230d0867f339d340888)))) (.fork
      (.fork (.fork (.fork (.leaf 0x26ab34f) (.leaf 0x116489c44da244a9553b25792b874d))
      (.leaf 0x15c4add2ec50d0750)) (.fork (.fork (.leaf 0x328d716b63)
      (.leaf 0x19a4bba4b4a5790bc761)) (.leaf 0x9b4aaa52e4761))) (.fork (.fork (.fork
      (.leaf 0x564ceb6751) (.leaf 0x94145a951696c4b41e9ce50700))
      (.leaf 0xaea5705996b614371e9ceae0c3)) (.fork (.leaf 0x6d2e517277)
      (.leaf 0x16dc939c9416c6879)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x110287f)
      (.leaf
      (words [0x95e4371e9ce50700, 0x59ca9f520a5c92c8, 0x19804bf85fb2d85, 0xf63b51a14d0667d3,
      0x6da5ece6e2fd1367, 0x1c]))) (.leaf 0x5ba6ba3595)) (.fork (.fork (.leaf 0x2bad3a691f)
      (.leaf 0x71b6bbf4c1a59ce9a7373569a9332574ea91543a5ccea6747))
      (.leaf 0x71938c5c5e683a6f115e797))) (.fork (.fork (.fork (.leaf 0x104f)
      (.leaf 0xd1f649b01c7a6)) (.leaf 0xcde5e326590fc766)) (.fork (.fork (.leaf 0x5b75a0acd3)
      (.leaf 0x3b034c0a5e3429766ba85b1aa54f42752)) (.leaf 0x4de9fecdc66db)))) (.fork (.fork (.fork
      (.fork (.leaf 0x116a8b4459a2c9162) (.leaf 0x2db35c067dab6d53686f))
      (.leaf 0x16ecaea52f17f89c9)) (.fork (.fork (.leaf 0x2b5ea9f) (.leaf 0x577953c86e))
      (.leaf 0x15955b1a1d0eac754))) (.fork (.fork (.fork (.leaf 0x48dce8e733)
      (.leaf 0x116556d2a194e2a40)) (.leaf 0x1d83e306d2d7eeae1)) (.fork (.fork (.leaf 0x531e52b23b)
      (.leaf 0x14c6)) (.leaf 0x67dab6d51496943a1d6ceae74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1750ba6) (.leaf 0xe366d4edd8d0a6022ff15b6aca54fa2e91608724039e9cf44702))
      (.leaf 0x26a1238890330175085f)) (.fork (.fork (.leaf 0x38a55c2a55)
      (.leaf 0x1552a9b54325c8f4e761)) (.leaf 0x24a12475caad8d2d2879))) (.fork (.fork (.fork
      (.leaf 0x3284e52701) (.leaf 0x941ab6d5a2a77)) (.leaf 0x2de16e668433f99aac9a6483219544872))
      (.fork (.fork (.leaf 0x530e2f7121) (.leaf 0x1b4d9d22b6d2d095e)) (.leaf 0x9ca49f22c8d04))))
      (.fork (.fork (.fork (.fork (.leaf 0x2b29592) (.leaf
      (words [0xacb4e4a564e820a5, 0xd9cd0a6022fe96c6, 0xfd9fe0f3c76f3b61, 0xcaca365071718b53,
      0x38c339f9]))) (.leaf 0x20c105664ea99929c836)) (.fork (.fork (.leaf 0x4d8d776b9d)
      (.leaf 0x297b4a99af4a3248ccc85d82d8553ea4142f1d5ce060c3)) (.leaf
      (words [0xa954afa1e10d479d, 0x24d11c682ad8959c, 0xe2e4f12348b5c4b2, 0xa25bb2bb15cba54c,
      0x1b4ad])))) (.fork (.fork (.fork (.leaf 0x17ba897)
      (.leaf 0x8be45d22e71687f63b517f8bfa5fc2b4547c9734b32570f4e79d)) (.leaf 0x9b44d9a6c5360))
      (.fork (.leaf 0x572673335f) (.leaf 0x16e356d2aa10f0757))))))

/-- A part of `db6_13`. -/
def db6_13_2 : Bank ℕ :=
  .fork db6_13_0 db6_13_1

/-- A part of `db6_13`. -/
def db6_13_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e72d)
      (.leaf 0x26c6d00669aa7d52a9ac4d125c12a494849f1e9cf3a703)) (.leaf 0x6d3674b391)) (.fork (.fork
      (.leaf 0x2492873) (.leaf 0x94bc8bd4f47a7)) (.leaf 0x19aacc13b01d78e8e703))) (.fork (.fork
      (.fork (.leaf 0x2ddb6e9) (.leaf 0x297123a8914481980c035482a390c0735))
      (.leaf 0x1a38d1733cd350890)) (.fork (.fork (.leaf 0x38c6bfd) (.leaf 0x865))
      (.leaf 0x38c7b498b5a568f3a72f)))) (.fork (.fork (.fork (.fork (.leaf 0x1996cc9)
      (.leaf 0x71b6de16eeb71ab6d0f07a7)) (.leaf 0x13a494645d17f88af)) (.fork (.fork
      (.leaf 0x492d546a7b) (.leaf 0xa60d2ca9613a0568aa0547c95e43c21910c274d))
      (.leaf 0x2def17f89b3289714a9f5381e9ceba757))) (.fork (.fork (.fork (.leaf 0x1dc673d)
      (.leaf 0x4d99fecdc66db)) (.leaf 0xaed53098049d3)) (.fork (.fork (.leaf 0x5ba62e3135)
      (.leaf 0x24951386692ee9546a804b425610ea761)) (.leaf 0xd0b5b1aa7d52a756))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x132e995) (.leaf
      (words [0x86b4301d74eae74d, 0x5449ac4d126610e4, 0x41d9f8cfa5d92aa1, 0xcad2928f73666853,
      0xcaae456d2b555a0a, 0x5772ba55]))) (.leaf 0x6d26dd36d5)) (.fork (.fork (.leaf 0x247e963)
      (.leaf 0xae5aa6d51686e42f1e9cec2742))
      (.leaf 0x2dcf4c6a54ca5e51327e939494246d23468033f9956b955b1a5a50f2864))) (.fork (.fork (.fork
      (.leaf 0x14b7) (.leaf 0xc934a317f0adb568a5a12be79d)) (.leaf 0xb7a5b82d996c29b34079e0c0a4))
      (.fork (.fork (.leaf 0x4a35e8aee1) (.leaf 0x57616c6ad0)) (.leaf 0x4a5a518d0867f32ad500968))))
      (.fork (.fork (.fork (.fork (.leaf 0x2513285) (.leaf 0xaea21e4ec2757))
      (.leaf 0x128293c2e4d2d0738)) (.fork (.fork (.leaf 0x3446ad5)
      (.leaf 0x29833635dead89546a914b4a5790bc761)) (.leaf 0x1d08e7072e))) (.fork (.fork (.fork
      (.leaf 0x4e9cf4e741) (.leaf 0x6d5695317b8b0afd95a295f4321e9cf3872a)) (.leaf 0x1159)) (.fork
      (.fork (.leaf 0x5bbe523251) (.leaf 0x1b57)) (.leaf 0x5bdedc739a5b1ab6d0f2757)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10d6869)
      (.leaf 0x2b27297943c9f580cbf65b1ab2d53ea3f4b4a1b90d08643d39e70ec0701)) (.leaf 0x718e9774b3))
      (.fork (.fork (.leaf 0x294d27691d) (.leaf 0x29834bda54c9e64752348ba2b4553e7a7))
      (.leaf 0x564e95cc045fd2f717a4bc8552aa7d52887443921b90d4864))) (.fork (.fork (.fork
      (.leaf 0x3b7414a087) (.leaf
      (words [0x95c3d19e74e5e6d9, 0x804b9f56bab4550a, 0x119e5cd0067db2dd, 0xb4457e2a914a8934,
      0xcc9c8c9da2f91718, 0x36a95]))) (.leaf 0x29d92bc72e)) (.fork (.fork (.leaf 0x52959facc1)
      (.leaf 0x367ab634e9a6cd00875c)) (.leaf 0x6d56de15df6832d8d172879)))) (.fork (.fork (.fork
      (.fork (.leaf 0x225f129) (.leaf 0x14a867dab6d0ca79d)) (.leaf 0x16d4ade52919f89b3)) (.fork
      (.fork (.leaf 0x529559aa91) (.leaf 0x5b56b955bba57cd595a0aa854825cd2cc95e43c2194e8e703))
      (.leaf 0x8b52b452bc72e))) (.fork (.fork (.fork (.leaf 0x44cceb6729)
      (.leaf 0xae5ca0e48924091f2d815b6a7d53b21e10d47a7)) (.leaf 0x68e345da28d0f33c57b69af)) (.fork
      (.fork (.leaf 0x52b64fb237) (.leaf 0x152a878))
      (.leaf 0xb7bce526c72828bf45a96c49684af21e4f3875b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15aead5) (.leaf 0x4371d58ea4750)) (.leaf 0xa8453d29c147c805)) (.fork (.fork
      (.leaf 0x2e7550aa3f) (.leaf 0x38c76ec5fe25cd0be7a7)) (.leaf 0x494248f23c5caad8d2d2879)))
      (.fork (.fork (.fork (.leaf 0x14ea72f)
      (.leaf 0x38d11668b0342d806bfd56da71d2d091f4029e80f38702))
      (.leaf 0x38d5b52603afe97b8bd25e427491747a2)) (.fork (.fork (.leaf 0x52a62bf123)
      (.leaf 0x5bc55326db)) (.leaf 0x127288ab2d1738a8b540a5c92d895a4ac1cc8e54700)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14b2a5852ba9594aa) (.leaf 0x9434a0e4a0adb5401e70eac74d))
      (.leaf 0x6012fe16c6a40)) (.fork (.fork (.leaf 0x492d776b93) (.leaf 0x93caee90bc761))
      (.leaf 0xc9b))) (.fork (.fork (.fork (.leaf 0x2a450c2807) (.leaf 0x568a1bcec074c))
      (.leaf 0x71638a9c50e24)) (.fork (.leaf 0x530675334f)
      (.leaf 0xdaa52b67353529a845f980cc046001d84eae739))))))

/-- A part of `db6_13`. -/
def db6_13_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xee076e) (.leaf 0x2978d0154fa1b90d0760))
      (.leaf 0x575e987471)) (.fork (.fork (.leaf 0x52bd14e861) (.leaf 0x10f27a7))
      (.leaf 0x38d9c62ae345fd802ae9548a578f4872e))) (.fork (.fork (.fork (.leaf 0x369bb49) (.leaf
      (words [0x8a544e9e3ce5e0a5, 0x4829b34aca475162, 0xb855b4aca53ea9c1, 0xe033ed95abf75c42,
      0xe87713b61c54e246, 0xf4ff07a13cf1e50e, 0xea22b05e82d4001f, 0x7ce5672328d93f49,
      0xfe32ed47697b3d9d, 0x1c6]))) (.leaf 0x7a63b01d58e84738)) (.fork (.fork (.leaf 0x48b596acab)
      (.leaf 0x1c68e2f6cf5a0ead44daa26cff6702)) (.leaf 0xbbb5b12a7953885e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1dc2edd) (.leaf 0xc075b1a2e515e87843a21b90c085e)) (.leaf 0x89b44b2244959))
      (.fork (.fork (.leaf 0x26e2a8b)
      (.leaf 0xb71d2f695f3688bac48a238d06682b3056c4ad043a9e3cec26e3)) (.leaf 0xb955b1a1e50c075d)))
      (.fork (.fork (.fork (.leaf 0x1ff673f) (.leaf
      (words [0x8684321e9ce906db, 0x5a2a8b458a26d0f0, 0xd5a6aabfd5b02b55, 0x34ed3675f39f9ae4,
      0xe]))) (.leaf 0xa60330551c85e)) (.fork (.fork (.leaf 0x718e2e716b)
      (.leaf 0x5bb6b834c4a5dd2c24f317489b3349774ad154aa578eb6756))
      (.leaf 0xaee574ab915bea3ec051df8de45b0aa7d52086e43621a50c0748))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x14eaa73) (.leaf 0x49f24e4c045fd2e4d2c4732)) (.leaf 0x719f6abb3f))
      (.fork (.fork (.leaf 0x292a9a3) (.leaf 0x27353689af49e24e8a9e4b99e9cec20a2))
      (.leaf 0x10f2865))) (.fork (.fork (.fork (.leaf 0x1c6b)
      (.leaf 0xb71ce6e6ccadb4b61d48ea07483a31cd0e6472f))
      (.leaf 0x2dd95d4a5e2ff13929ac4d126612e09664ae254929093e)) (.fork (.fork (.leaf 0x4e7e0aeffd)
      (.leaf 0x15c6ade52e68e2aa4)) (.leaf 0x4a354f89684b21e8cf3a732)))) (.fork (.fork (.fork (.fork
      (.leaf 0x137c9bd4de26ed374) (.leaf 0x2dc739b9282b6d0f072f)) (.leaf 0x321d9045e8a681110770))
      (.fork (.fork (.leaf 0x36c5702b6d)
      (.leaf 0x15d9ae4d6fa7191748b54591990bb05b12a7d514a8151f2178eae0c3))
      (.leaf 0x2d890e886a4342190ec274c))) (.fork (.fork (.fork (.leaf 0x5bb4f3a761)
      (.leaf 0x1b4da5645ca2bcb61568aa79520a8053ba5c12b291d4371e9cf3872f))
      (.leaf 0x2de16e98b8c4e14e2879)) (.fork (.leaf 0x718e50b27f)
      (.leaf 0x2970bfd5b0aa7947c86e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x114c8a4) (.leaf 0x36adb54ae7aff16c6ad656a2b290be807)) (.leaf 0x6d36bab5c1)) (.fork
      (.fork (.leaf 0x3b9d2de947)
      (.leaf 0x577e9834b39d74e9a6ad35294149e9992ba7548a5ccf4e79c3c69d4ce8e734))
      (.leaf 0x2b80d0754fa1d0ec0756))) (.fork (.fork (.fork (.leaf 0x245e0a5)
      (.leaf 0x36a9921c06523274d3a29c74dc252925e8be339979c9a34469e9ce860df)) (.leaf 0x180c7a6))
      (.fork (.fork (.leaf 0x36aad01) (.leaf 0x6d496c6804)) (.leaf 0x45ea2e0b6254225a12b479d))))
      (.fork (.fork (.fork (.fork (.leaf 0x123c91d48e246d234)
      (.leaf 0x6d2eddb6d5ae0c4d97f8ad143721acf3a75b3ab9d0ce72700)) (.leaf 0x1a34c8e60115c279c))
      (.fork (.fork (.leaf 0x2d7aaa9) (.leaf 0xa57d2a56c29684af2178e5c703))
      (.leaf 0x13a89cf34219fccb564d324150896c))) (.fork (.fork (.fork (.leaf 0x49ecf1e739)
      (.leaf 0x2dd917b5fe2aa551695f43c2190f4e743)) (.leaf 0xa6352f1528864)) (.fork (.fork
      (.leaf 0x5746513243) (.leaf 0x15bc)) (.leaf 0xb6e4da26cccd35c9ad8d55075d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x5ef2f717b4bd8) (.leaf 0x1804b6354c22bd0d085e))
      (.leaf 0x9af491a25c86b)) (.fork (.fork (.leaf 0x44a5532a71) (.leaf 0x2ec4f4e761))
      (.leaf 0x147da39c94248d24292048d19f4a8043ca184e94746))) (.fork (.fork (.fork
      (.leaf 0x3414f1a701) (.leaf 0x71938c4d0756a26f115e797)) (.leaf 0x3701b6c827)) (.fork (.fork
      (.leaf 0x57162cb129) (.leaf 0xe32d766bab3a59ae4d595a2a9b))
      (.leaf 0x530e52728691e33f92c4865)))) (.fork (.fork (.fork (.fork (.leaf 0x15d4ae95742b9d5cc)
      (.leaf 0x13a553d29c12de79d)) (.leaf 0x13a89cf32dd50896c)) (.fork (.fork (.leaf 0x565577abb3)
      (.leaf 0x5ddaa7d47c85e)) (.leaf 0x9d04a222e0bf8))) (.fork (.fork (.fork (.leaf 0x1fee83d)
      (.leaf 0x4a1a2fccad60330097eca7a4e8a5891768af43ca1b10d47a7)) (.leaf 0xc02600b0017fc)) (.fork
      (.leaf 0x5b7672b363) (.leaf 0x6d2adcd5c6a56341954486e3ce1d68ea074d))))))

/-- A part of `db6_13`. -/
def db6_13_5 : Bank ℕ :=
  .fork db6_13_3 db6_13_4

/-- A part of `db6_13`. -/
def db6_13_6 : Bank ℕ :=
  .fork db6_13_2 db6_13_5

/-- A part of `db6_13`. -/
def db6_13_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0x2978a9f43721a0ec074c))
      (.leaf 0x648675f375)) (.fork (.fork (.leaf 0x246a85f) (.leaf 0xb6255421e0f4e757))
      (.leaf 0x159368233e96c6747))) (.fork (.fork (.fork (.leaf 0x2dc36dd)
      (.leaf 0x297b17b8bac4714e6865)) (.leaf 0x1808bff337d32887c)) (.fork (.fork
      (.leaf 0x68d57fabdf) (.leaf 0x153e85e)) (.leaf 0x28e327991d48d1956b955b12190ea274c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x193ac99)
      (.leaf 0xda56d12dcecfc5b1ab855b6ace56521c90c88073d39e74e986d9)) (.leaf 0x139493e4591a088a5))
      (.fork (.fork (.leaf 0x48dd51ea7b) (.leaf 0x79b)) (.leaf 0xb9d56dab452e4742))) (.fork (.fork
      (.fork (.leaf 0x1d9e729) (.leaf 0x3247910c8330117f4bd4)) (.leaf 0x5b1ab5c9ad)) (.fork (.fork
      (.leaf 0x5b662c3139) (.leaf 0x71976975d5aded2ca74929289a44a15a2a9854525c90f0751))
      (.leaf 0x9b4ae4d6c6a9f54aa57cf3a0a5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12d2967)
      (.leaf 0x2b9739a8b5c4b2244adb568a570e9a702)) (.leaf 0x71b6baf5cb)) (.fork (.fork
      (.leaf 0x45e53a2959) (.leaf 0x9cfc91d994bb254daa290d27a7)) (.leaf 0x13a89cf32dd6c096c)))
      (.fork (.fork (.fork (.leaf 0x139d) (.leaf 0xce75e8ab6d5a29a5))
      (.leaf 0x9d64e6270937a9b34001dd00c2)) (.fork (.fork (.leaf 0x457de5eed7)
      (.leaf 0xec0dbdedcf5d582f407a030ef76852fd95bc0c1)) (.leaf 0x4eba748d0867f32d5514972))))
      (.fork (.fork (.fork (.fork (.leaf 0x24f3275) (.leaf
      (words [0x7613ab9d24e6a72c, 0xd28653d09e74f1e, 0xd815b6aa954da1e1, 0x80b32997ebfc5d92,
      0xcbaded30e97b4ad6, 0xc7b4db755b86da75, 0x38]))) (.leaf 0x11648ad2e252b0728)) (.fork (.fork
      (.leaf 0x3202acd) (.leaf 0x2bb0b6354821a10c0748)) (.leaf 0x2e556c6879))) (.fork (.fork (.fork
      (.leaf 0x4e04ef273d) (.leaf 0x6d56bbea8b53e257d0de7a7)) (.leaf 0xae256e99a4bba5d9aa650e4805))
      (.fork (.fork (.leaf 0x5b9e50f24b) (.leaf 0x14b8))
      (.leaf 0x5bdedc74a48b5b3f195abfa5b1ab6d52095c43ca1a10c0757)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1072837) (.leaf 0x2b2abf654fa1d10c8756)) (.leaf 0x6d5698b4a7)) (.fork
      (.fork (.leaf 0x6d4517289b) (.leaf 0x71a76abb4db7bdb9e51d2799242d815aa9b34b81d74e546e5))
      (.leaf 0x5bdeb274c6a5ec5fe244bf654fa1910be7a7))) (.fork (.fork (.fork (.leaf 0xde9)
      (.leaf 0x6d5271d2768be45a22bf1548a54119e5cd0067db0095a295c4321e74e5e6d9))
      (.leaf 0x3221280828)) (.fork (.fork (.leaf 0x274ecb5) (.leaf
      (words [0x8783b01d70e9a748, 0x6c6ad154aa6fd2bc, 0x29648923e8b53419, 0xa5d756b8b4c4a5dd,
      0xd]))) (.leaf 0x1c69daaad8d238804)))) (.fork (.fork (.fork (.fork (.leaf 0x221910a)
      (.leaf 0x56dab452e4742)) (.leaf 0x9b44d7a6a896f)) (.fork (.fork (.leaf 0x2906a95)
      (.leaf 0x1c69a61d2f694ad075682a412e495c48fa19500a7a1))
      (.leaf 0x38db5deac9b01972ab6354fa1e4eae748))) (.fork (.fork (.fork (.leaf 0x445ce7e72b)
      (.leaf 0x15d8921c4ba21aa7d538a57d0d4868)) (.leaf 0x68334119f8cfa)) (.fork (.fork
      (.leaf 0x52964eb239) (.leaf 0xd9edb76b74756)) (.leaf 0x5b8e73735456da5c92be757))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1552aa3) (.leaf 0x71b78c329793d26f52c679d))
      (.leaf 0x73e39a1ca8e046db)) (.fork (.fork (.leaf 0x760d3a69c9)
      (.leaf 0x275d16b6032a795287a7)) (.leaf 0x943b2ad4f8964))) (.fork (.fork (.fork
      (.leaf 0x26d4f0a6e5) (.leaf 0x117a603ab6d5a2a77))
      (.leaf 0x32199026022fe97b8bd15e4267910c76e)) (.fork (.fork (.leaf 0x4e562cb115)
      (.leaf 0x153686e)) (.leaf 0x2271134891b28971495b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x28e5470) (.leaf 0x4e7e5072506852b6d50095a3ce1d58e9a743)) (.leaf 0x1e98f38701))
      (.fork (.fork (.leaf 0x48b573ab93) (.leaf 0x2bb94a95b1aaa152296842f1d84e92701)) (.leaf
      (words [0xc9053925892b479d, 0xa14d0867f33e9934, 0xd726ad29391a45a9, 0x31d72eb774c3a5ec,
      0xe])))) (.fork (.fork (.fork (.leaf 0x26fd14e7fd)
      (.leaf 0x4039decdde5b120e90608263d39e74ec2747))
      (.leaf 0x5b8e4a116a89c3429958b94552a1e4eba732)) (.fork (.leaf 0x52b672b34f)
      (.leaf 0x2dc739a5b12b6d5a0757))))))

/-- A part of `db6_13`. -/
def db6_13_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeae753) (.leaf
      (words [0x86e4359e68eac73c, 0x53ea9553ba5a50f2, 0xa11a14cfa5fe2a8d, 0x37dba6bab3a49454,
      0xe]))) (.leaf 0x56e6953473)) (.fork (.fork (.leaf 0x27268a5) (.leaf 0x8794341e9cf3a757))
      (.leaf 0x4e924f116a8b03400f4e72e))) (.fork (.fork (.fork (.leaf 0x3463a2f)
      (.leaf 0x946bd09e7cf3c76e3b69db0ec76422b854cea54520a4f106082c))
      (.leaf 0x128a93b498a4b124491d3b79b8c0a3)) (.fork (.fork (.leaf 0x4485982ca3)
      (.leaf 0x1b3d5b1ab4514e749)) (.leaf 0x1393)))) (.fork (.fork (.fork (.fork (.leaf 0x1b92dc7)
      (.leaf 0x6d51a14b6345ca2bd0e8865)) (.leaf 0x5542a7952891d)) (.fork (.fork
      (.leaf 0x4d45522a87) (.leaf 0x5b1a1e50d474c)) (.leaf 0xb762ff0eae74d))) (.fork (.fork (.fork
      (.leaf 0x1e9a7a7) (.leaf 0x248d16b56829012be7a7)) (.leaf 0x1b52603a7491747a2)) (.fork (.fork
      (.leaf 0x6d562ff15f) (.leaf 0x2b5d37e6e5)) (.leaf 0x1b5667e301d5988bb44e1e98f08700)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a3e) (.leaf 0x49f24e4c045fd2e552c4732))
      (.leaf 0x7606ddf6ed)) (.fork (.fork (.leaf 0x4dd534a96f)
      (.leaf 0x16eaae55722b8539a9b44d51552a9954725c8f4e761)) (.leaf 0x2b2b2505caad8d0f27a7)))
      (.fork (.fork (.fork (.leaf 0x321e0e1) (.leaf 0x71b38cd39b93ec9e62c8c0656dab454e00a3))
      (.leaf 0x249d24491d26b13449984b1a54929093e)) (.fork (.fork (.leaf 0x4a360baff9)
      (.leaf 0x5689d68ea06e3)) (.leaf 0x45ea2e0d0867f328d4e495a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26bf35b) (.leaf
      (words [0x95c4ad1e9ce9a702, 0x54aa9554029c12d2, 0x3f980cbfa5c9ab6d, 0x28493a4911368913,
      0xa49cd4a1a4f92729, 0xb7a5bba75d3]))) (.leaf 0x16e2b6c2eed0f0760)) (.fork (.fork
      (.leaf 0x332d766b63) (.leaf 0x24fecd25dd2a110bc761))
      (.leaf 0x15db946c91a48923e655aa654f8969))) (.fork (.fork (.fork (.leaf 0x5764f42751)
      (.leaf 0x52b22e515e8a5450224ab615512a410e48603af1d20e5e6d9)) (.leaf 0x3ad1d40e8c700)) (.fork
      (.leaf 0x6d5652b277) (.leaf 0xb6e52a650727592849322d4b6256825a50f28683ab9d30e8672b))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1126891) (.leaf 0x10e685f))
      (.leaf 0x6cfeb8f5bd)) (.fork (.fork (.leaf 0x1926949) (.leaf
      (words [0x7613a99d30e6a6e5, 0x596a914da9e9cf38, 0x8fa475234664ae9d, 0x32dbd6dcf4c1a59c,
      0xe]))) (.leaf 0x5bdeb2b4bd8bfc4897b8bd25e42d8153e7a7))) (.fork (.fork (.fork (.leaf 0x113d)
      (.leaf 0x6d2b68929293ac9762fd16a67f25a4f4e743)) (.leaf 0x1a00ad0)) (.fork (.fork
      (.leaf 0x6435a0ace7) (.leaf 0x1c6f8b5ad8d5b67a1)) (.leaf 0x10ea86d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x22eb171) (.leaf 0x67dab6d0de79d)) (.leaf 0xbda5e82f196c4a41)) (.fork (.fork
      (.leaf 0x572d5b6a9f) (.leaf 0x5b76b755b8a57b349774ba954fa5cd2bc86b42f1e8cec2703))
      (.leaf 0x68433f9934c904e9272123c7fc))) (.fork (.fork (.fork (.leaf 0x4934eba735)
      (.leaf 0x12968b0b40150895f43c9e9cf3a72b)) (.leaf 0x5bc2dd16e668433f99aac9a64832190e8760))
      (.fork (.fork (.leaf 0x56fe4ef247) (.leaf 0xc3)) (.leaf 0xb71ce697faadb4b49d5ce9a0a3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1796bc9)
      (.leaf 0x36a74a068533f95949be45ca2bd14c89d4039e58f1e702)) (.leaf 0x26a12388903301750865))
      (.fork (.fork (.leaf 0x3ff550aa67) (.leaf 0x1762a8753b9e9cec272f))
      (.leaf 0x15c0a3ed1cda0ccd55b1aa55520874))) (.fork (.fork (.fork (.leaf 0x3324ea2701)
      (.leaf 0x4e6a50527e685ab6d5a2973)) (.leaf 0x38d5c60683b3f9934c906432b5937c8a6)) (.fork (.fork
      (.leaf 0x56e62c312d) (.leaf 0x3b03b566801ff4f466e5))
      (.leaf 0x5b4a6a934e93933e9968b9c4d626893309664ae254929093e3ad9d5ce8073e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15caae4571ab895c2) (.leaf 0x4e297faa814b42588e6a703))
      (.leaf 0x129294432ad4f8964)) (.fork (.fork (.leaf 0x51ed776ba7) (.leaf 0x2a790bc761))
      (.leaf 0x15cb9ad45a9a14a99540a9c147c86f))) (.fork (.fork (.fork (.leaf 0x387514a823)
      (.leaf 0x16c2ad154faa3d0f07a7)) (.leaf 0xa5952c295d4ac)) (.fork (.leaf 0x577674f35f)
      (.leaf 0x571d0d0750))))))

/-- A part of `db6_13`. -/
def db6_13_9 : Bank ℕ :=
  .fork db6_13_7 db6_13_8

/-- A part of `db6_13`. -/
def db6_13_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe7e73d)
      (.leaf 0xa6352f2238eec685b4197faa9f4b824f90e886e3ce9d80eac746)) (.leaf 0x718e74b393)) (.fork
      (.fork (.leaf 0x24f68a7) (.leaf 0x5bdeda722f8bf30190f27a7))
      (.leaf 0xb7bd64e98d17f8b5c48997ebf654fa1810bc7a7))) (.fork (.fork (.fork
      (.leaf 0x17f0bf75fb2fd57e8) (.leaf
      (words [0x75e3a19cbcdb60a2, 0xf08644039e9cf2e, 0x5c12de95948fa2c5, 0xc52b555a2a8b5402,
      0x678b0b2897f0bf65, 0xcb6d6a54cda25031, 0x38]))) (.leaf 0xdab6d319faad0)) (.fork (.fork
      (.leaf 0x1c56c89) (.leaf 0x369ab6356daa6100e6d9)) (.leaf 0x9ca25cce7c73c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19fecfb) (.leaf 0xb715729a14acd54721910c0748))
      (.leaf 0x13aa94945e98048bb)) (.fork (.fork (.leaf 0x24c6a81)
      (.leaf 0xaedd756b8f28d92248f96c4ada568aa652d20c1)) (.leaf 0xaefd73e75f35665baa295087a7)))
      (.fork (.fork (.fork (.leaf 0x1de674d) (.leaf 0x116b680ab6d4e6a404afa194f4e79d))
      (.leaf 0x8b22e2d2b0728)) (.fork (.fork (.leaf 0x600e2db143) (.leaf 0x15bdadd33e9536a98))
      (.leaf 0x2ba94c1a5e2d89550878))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13469a1)
      (.leaf 0x298d4bc67f32fd528864)) (.leaf 0x6d5edef6d9)) (.fork (.fork (.leaf 0x496d336969)
      (.leaf 0x38da86f42f1e9cec2742)) (.leaf
      (words [0x9664b221ad0c875d, 0x6c6a9f545a6b12e0, 0x4ca238cca5d92e55, 0x4149fa49b24489b4,
      0x95a63530a6d32899, 0x2d795])))) (.fork (.fork (.fork (.leaf 0x2b8e0c3)
      (.leaf 0x6466518bd156dab452d079d)) (.leaf 0xd0867f3269920c8645d22c100c7fc)) (.fork (.fork
      (.leaf 0x6cf5e6af2b) (.leaf 0x16c68bb))
      (.leaf 0x38dbc61daa6d4298f4b2a5752a5a10cfe44d217d00c797)))) (.fork (.fork (.fork (.fork
      (.leaf 0x129694a4a4a52128e) (.leaf 0x33e90e886a4321d68e8c700)) (.leaf 0x13969c62e7d2dc73e))
      (.fork (.fork (.leaf 0x6d4d5d6acd) (.leaf 0xe32c5d55a295e))
      (.leaf 0x5baadbb6d6b615ae26d0d066823349774ad14b4a1ccec272e))) (.fork (.fork (.fork
      (.leaf 0x5294f0a749) (.leaf 0x545a9f12be7a7)) (.leaf 0xb785b99544872)) (.fork (.fork
      (.leaf 0x649e52725d) (.leaf 0x9b3))
      (.leaf 0x71938c54b9a5952c294939a9cacd519f4bf656da180e840a3)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x10ee873) (.leaf 0x16e7aef4a5e506d0a67f301953ea7a4b121e50c87a7))
      (.leaf 0x5b4eb77593)) (.fork (.fork (.leaf 0x2a1d2de91f)
      (.leaf 0x2982c025d3aaa52e48653d39e74ec2756))
      (.leaf 0x2dc75bf8bc45aa244d0a6692d8d54aa3f43c9d74e5c701))) (.fork (.fork (.fork (.leaf 0xfe7)
      (.leaf 0xec0f1797eead6566290500c7a3)) (.leaf 0x2a510c874c)) (.fork (.fork
      (.leaf 0x5715a0acc9) (.leaf 0x12865b1a588f42733)) (.leaf 0x48e22c4ff4797)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2273135) (.leaf 0x564e8e2bb1)) (.leaf 0x16dcae252b1a089bf)) (.fork
      (.fork (.leaf 0x565554aa9b) (.leaf 0x2aa153ca94)) (.leaf 0x172ab634b4a1e4f4e74d))) (.fork
      (.fork (.fork (.leaf 0x45b4f3a729) (.leaf 0x38df3ae9d34e7e73538b949ca264fed0b56a9e80f2c701))
      (.leaf 0x1a30d1468797bcbdb)) (.fork (.fork (.leaf 0x52e650b23b) (.leaf 0x1c6554aaa292d095f))
      (.leaf 0x16e39cd45815169693ad9cf0e000a5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16d8b6a) (.leaf 0xe36ed4edcf5dcaeb571ab88aca54f22e50f08724039e58e046d9))
      (.leaf 0x1b98dc26dc32096d4829)) (.fork (.fork (.leaf 0x19fead1)
      (.leaf 0x5766b9724191d48e2254b955c4aa2cf4e761)) (.leaf 0x125091eb42972ab6354faa552d2879)))
      (.fork (.fork (.fork (.leaf 0x153a757) (.leaf 0x16c4adb568a9dd2e4757))
      (.leaf 0x252d28c68433f9956c9a6483219500968)) (.fork (.fork (.leaf 0x52ce2d7125) (.leaf
      (words [0x95c48e9e8ce9a6e3, 0x514a864dea6d52e0, 0x4159f8adb566aa61, 0xd24da250927a8ae3,
      0xda6ed2a9634a69]))) (.leaf 0x14bb945c8e246d234)))) (.fork (.fork (.fork (.fork
      (.leaf 0x297b4b9) (.leaf 0x122d5b1aa1150096c4ad1e9cf3a72f)) (.leaf 0xf4c7a1323d290830))
      (.fork (.fork (.leaf 0x4a3d806b93) (.leaf 0x530a952b6355425a10bc761)) (.leaf
      (words [0x95a43921a8f3a75a, 0x9fccfa603ad892c4, 0x8fa46917f8ba45a9, 0xecd2ca6b93569224,
      0x2dd96d2a])))) (.fork (.fork (.fork (.leaf 0x2b5d14e807) (.leaf 0xb615682a2d2d27a7))
      (.leaf 0x892448a24111c)) (.fork (.leaf 0x56f671b35b)
      (.leaf 0x2dc74ada54ad8d5a0aa843c21d4eae0c3))))))

/-- A part of `db6_13`. -/
def db6_13_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a797) (.leaf 0x575697a760))
      (.leaf 0x5bc698347b)) (.fork (.fork (.leaf 0x571514a869)
      (.leaf 0xae3d70652527f92248f95a2738))
      (.leaf 0x2de15d6ac9d2f62ff1388912fd96c2a9f43ca1910be7a7))) (.fork (.fork (.fork
      (.leaf 0x38c7c5f) (.leaf 0x251b2817a13cf9e78f3276c3b1db4ec99570ab5d4faa67520a54514a830))
      (.leaf 0x15dcae456d2b5535c9224051df80c3)) (.fork (.fork (.leaf 0x49cd9f6cab)
      (.leaf 0x6d4767b5d9ae32d8d36a804))
      (.leaf 0x6d2b6896e2ae5cda24f9272928c91a47b16a892b4159f8cfa5b12b6d500865)))) (.fork (.fork
      (.fork (.fork (.leaf 0xf4e7a63d29e90f46) (.leaf 0x683341180cae156bab4515e875432a01ce046d9))
      (.leaf 0x89c44ba24895f)) (.fork (.fork (.leaf 0x270aa8b) (.leaf 0xe34ab34f1a700))
      (.leaf 0x139e5caad8d0f2860))) (.fork (.fork (.fork (.leaf 0x201e757)
      (.leaf 0x760675f35494ac585946bfd5b02bad5a29d14afa29d0dc8643d39e5ce726db))
      (.leaf 0x1b5067eab2936489a)) (.fork (.fork (.leaf 0x4d5e48f22d)
      (.leaf 0x6d2eddb5c5a6252ee96135a89bb4019a4bba568aa54eb6756)) (.leaf 0x14ac67d2d890c885e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x150ea85) (.leaf 0x9b8496228087d))
      (.leaf 0x7fd3b89b94741)) (.fork (.fork (.leaf 0x2b9a9c9) (.leaf 0x38db4c69cd4da0f4e761))
      (.leaf 0x2b2723c664ad8d53c96943ca1b8e9a746))) (.fork (.fork (.fork (.leaf 0x21d4eba6db)
      (.leaf 0x4e6da14adb568a9dce9272f)) (.leaf 0x24f92726022fe97b8bd25e42e552c4732)) (.fork (.fork
      (.leaf 0x76060c3057) (.leaf 0x1b57568aaa15326e3)) (.leaf 0x4e41968b9c56daa2d2e496c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x272338d) (.leaf 0x4a1a506b955b1aa29500a704ac1e74e64728))
      (.leaf 0xe316d297ee79a)) (.fork (.fork (.leaf 0x3fcd726b7f)
      (.leaf 0x49e5774ad7551a5a10bc761)) (.leaf 0x15c7ae0c9e16c486a4342190ec274c))) (.fork (.fork
      (.fork (.leaf 0x5f84ef2765)
      (.leaf 0x2dc739a9c5ca0e49cc015b12b6d53ea8454025b12b27a73ce1d0ce780a2))
      (.leaf 0x5512a6151ca3e)) (.fork (.leaf 0x71a651f27f)
      (.leaf 0x139a8b334156c2adb56829052d0703)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1296945) (.leaf 0x15cbaddce6a4e924492148f9a14a724b7a5792b891d))
      (.leaf 0x6d5ebbf5c1)) (.fork (.fork (.leaf 0x445d2de95b)
      (.leaf 0x1c6db7adb9edad4c1941c8f9992c065fc2e9d5969c94daa194f4e761))
      (.leaf 0x16d4683ad8d546a9f548a1d0ec0756))) (.fork (.fork (.fork (.leaf 0x24e60a3)
      (.leaf 0x128867d2a19508a7c5392590e7c73c)) (.leaf 0x7a63b01d08e700c2)) (.fork (.fork
      (.leaf 0x45c5c52dbb) (.leaf 0x1b3f5b1ab4100a78f)) (.leaf 0x15b4ad848fa29500a7fb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x248f241) (.leaf 0x340180eadb4b4a1b8f3a743))
      (.leaf 0xad656628fd23c806)) (.fork (.fork (.leaf 0x5b655a2aa9)
      (.leaf 0x334d77ab61547a1a0e8e0c3)) (.leaf 0x180ec0234219fccdd64d3241334882))) (.fork (.fork
      (.fork (.leaf 0x4a5cf4e739) (.leaf 0xbfc554aa2d2be7a7)) (.leaf 0x15c4add2d8d532805)) (.fork
      (.fork (.leaf 0x577652b245) (.leaf 0x75a)) (.leaf 0x5b8e734d0a56d9d70eae74d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x17fabf9) (.leaf 0x36a9b5367f26f936691d45d22c0e046d9))
      (.leaf 0x9b3493a26c875)) (.fork (.fork (.leaf 0x2276a77) (.leaf 0xe36d75952a7a7))
      (.leaf 0x16d5a54ce29a14cc95caad8d5a0a9b4b221e50d6734))) (.fork (.fork (.fork
      (.leaf 0x1b8e739) (.leaf 0x9412b6d5a2973)) (.leaf 0x4dfa4cc895)) (.fork (.fork
      (.leaf 0x57562e712d)
      (.leaf 0x718367b6dd9d249c15aea984e8a6f536a97248ea1e0f4678f3a89d34e860c1))
      (.leaf 0x15935b1aa410c075d)))) (.fork (.fork (.fork (.fork (.leaf 0x2bbf5d7)
      (.leaf 0x14bc92330096c69693ae1d20e6a0a3)) (.leaf 0x14c6a5e3305528864)) (.fork (.fork
      (.leaf 0x576d806bb3) (.leaf 0x14a99454a2250d28493cc93a494cd565faea55aea904b225890bc734))
      (.leaf 0x71b6b9735a94149e22d4d0a5b12a652d086f3ce1d58ea274c))) (.fork (.fork (.fork
      (.leaf 0x223a85f) (.leaf 0x2deebfd5b0a1e50d67a7)) (.leaf 0x26d327d8b5459953ea95)) (.fork
      (.leaf 0x5bb674b369) (.leaf 0x14bc54fa1e50e88683ce1d80eb474d))))))

/-- A part of `db6_13`. -/
def db6_13_12 : Bank ℕ :=
  .fork db6_13_10 db6_13_11

/-- A part of `db6_13`. -/
def db6_13_13 : Bank ℕ :=
  .fork db6_13_9 db6_13_12

/-- A part of `db6_13`. -/
def db6_13_14 : Bank ℕ :=
  .fork db6_13_6 db6_13_13

/-- A part of `db6_13`. -/
def db6_13_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1860c1)
      (.leaf 0x5b9eb274bc565aa7d52aa4043ca1a0f3a757)) (.leaf 0x643672b377)) (.fork (.fork
      (.leaf 0x22b289b) (.leaf 0xb71564d9f4b615512a610f087243521a0f38751))
      (.leaf 0x2b955c6addb0117f4bdc5e92f210dc86a))) (.fork (.fork (.fork (.leaf 0x2db36d5)
      (.leaf 0x252527f93c2b695a2969)) (.leaf 0x16f6b763355550878)) (.fork (.fork
      (.leaf 0x64757fabd5) (.leaf 0x112c54fa5a10bc75b))
      (.leaf 0xe2fd746b8f4c3a5ec9d248d24491f45d2238cb75b12a552d27a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1926c8d) (.leaf 0x6d519fcc024df26d123a8ba4582190e046d9))
      (.leaf 0x139093c4581a0089b)) (.fork (.fork (.leaf 0x45c55c2a73) (.leaf 0x1c6d))
      (.leaf 0x6d56def6f0ac9d31a95f296685b2dd80cbbd5b1ab695aca9f548a1e50c075d))) (.fork (.fork
      (.fork (.leaf 0x1c4a799) (.leaf 0x5e5ad855b6ad1)) (.leaf 0x1132894328171095f)) (.fork (.fork
      (.leaf 0x5b562bb135) (.leaf 0xaecaa60eb40c1)) (.leaf 0x297b3a5554aa7d2e479d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x12ca963) (.leaf 0x30195b6ad154529c12be7a7))
      (.leaf 0x719ebb35c7)) (.fork (.fork (.leaf 0x457536a95b) (.leaf
      (words [0xaa854521bd0c27a7, 0x24500a779376980c, 0x2729254889414492, 0xe456ee98d4c4a56d,
      0x15cfa]))) (.leaf 0x9d74a5a2fcc06))) (.fork (.fork (.fork (.leaf 0x26ea0df)
      (.leaf 0x24baa7e)) (.leaf 0x8be45a22a914a89b3fb1da80c2)) (.fork (.fork (.leaf 0x3fcddb6ec7)
      (.leaf 0x531296116a8053bc96c6ad154aa6fd2bc0a5)) (.leaf 0x26ac971)))) (.fork (.fork (.fork
      (.fork (.leaf 0x24eb273) (.leaf 0xc025b1a8fd0bc0c3)) (.leaf 0x104e8222dfd2a0838)) (.fork
      (.fork (.leaf 0x2ff2adb) (.leaf 0x14a89c6cd5252e968435a178e50700))
      (.leaf 0x2dceb955b1aa550f274d))) (.fork (.fork (.fork (.leaf 0x4da4ec2743)
      (.leaf 0x1b4db6cab450f07a7)) (.leaf 0xb6c5702950d00)) (.fork (.fork (.leaf 0x5b8650324f)
      (.leaf 0xad6)) (.leaf 0xb71cda26cd16b89b32b5726adb552a1c8eba701)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4142099048822)
      (.leaf 0x14bda57d1c62fcd0056d2a7d2d287943a21a0ec0756)) (.leaf 0x6d2e9774a9)) (.fork (.fork
      (.leaf 0x6cf514a89b) (.leaf 0x15ce6032b44f4e756)) (.leaf 0x4dfa294ffa6e5))) (.fork (.fork
      (.fork (.leaf 0x1b820a5) (.leaf 0x946bd09e7cf3c76e3b69db0ec76422b854cea54520a54506082c))
      (.leaf 0x16c4a40)) (.fork (.fork (.leaf 0x4d6d996cb7) (.leaf 0x22c91285b02a8d2be7a1))
      (.leaf 0x4109e54aca)))) (.fork (.fork (.fork (.fork (.leaf 0x20a704d)
      (.leaf 0x6d555c2adb56b26f93688b9457a190f3a702)) (.leaf 0x9b34d726a496d)) (.fork (.fork
      (.leaf 0x51ed546a8f) (.leaf 0xe34d2f694ad0767d2a412e495f48fa19500a7a1))
      (.leaf 0xaea2a790dc7a7))) (.fork (.fork (.fork (.leaf 0x20ca7a7)
      (.leaf 0xb715b4a2d4b635682b31538a764039e9cea472e)) (.leaf 0x1a3068433f99e6c9a6483219354892))
      (.fork (.fork (.leaf 0x51ce487239) (.leaf 0x5bc6272cd25dd2578eb6756))
      (.leaf 0x2b92cfa5b12a7d0e88643ce9d5ce9a0c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x153aa9b) (.leaf 0xdaacebe720d0b5fd2d8d2e496f4021ff0e8073c))
      (.leaf 0x73c3991ca0e006d9)) (.fork (.fork (.leaf 0x717d38e9bd)
      (.leaf 0x2dc53a89cc4e2e6b33525d3ab2d532a914b725b10d07a7)) (.leaf 0x93fae552c4732))) (.fork
      (.fork (.fork (.leaf 0x2594e6a6e5) (.leaf 0x8bf3018e86739))
      (.leaf 0x2db96d26022fe97b8bd25e42eed0e475a)) (.fork (.fork (.leaf 0x4a262e310d)
      (.leaf 0x1592)) (.leaf 0x760f8cdc638b53429958bf95ca29d92d0964458201cf4279d39a1cc8dca0a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x27533a7)
      (.leaf 0x9aa49415b6aa9545a5bd2bc75a3ab1d18e7c734)) (.leaf 0x719b69cc05)) (.fork (.fork
      (.leaf 0x45b57eeb8b) (.leaf 0xbba56a2a8d0bc761)) (.leaf 0x15d9a5952ba948d0a5b121e10c0761)))
      (.fork (.fork (.fork (.leaf 0x247500a7fb)
      (.leaf 0x24f324491f2d855a2a7b4aca1bd0748303d39e74e6a72f))
      (.leaf 0x5b8eda739b9b34d826babbb56da6b13449984a9252127c74d)) (.fork (.leaf 0x529e723353)
      (.leaf 0xe34ce699fcbf75b12b6d2d2742))))))

/-- A part of `db6_13`. -/
def db6_13_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea6751) (.leaf 0x576d530868))
      (.leaf 0x71be75f39b)) (.fork (.fork (.leaf 0x26ce879) (.leaf 0x17faadb54f21e4f4e757))
      (.leaf 0x8b345712b472a))) (.fork (.fork (.fork (.leaf 0x3247921)
      (.leaf 0x1b56da5c5ee2e916c8b033f15aeacc4e39e98f06700)) (.leaf 0xe377191a16ada)) (.fork (.fork
      (.leaf 0x442d956ca1) (.leaf 0x3b075d5a61d2ee527284554aa552d0966))
      (.leaf 0x6d36dd924691ec5a96c2a8a51f25c92bc86b3ab9d30e700c0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b60dae) (.leaf 0xb7134299f8aca55221e10d486442f9d30e046d9)) (.leaf 0x43a21a90c07fd))
      (.fork (.fork (.leaf 0x4a1d5bea7b) (.leaf 0x10bc74d)) (.leaf 0x172ab6354a21e50c074d))) (.fork
      (.fork (.fork (.leaf 0x1e7a79d) (.leaf 0x572a7352448b5ab412c686e4321d48ea0743))
      (.leaf 0x1c5e5fea71915c796)) (.fork (.fork (.leaf 0x6d2e2e7161)
      (.leaf 0x1b53da5d75695f4a793844e5a00ad754a9d6ceac753)) (.leaf 0x71a55aa9bd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x137e9bd) (.leaf 0x252128667f32ad4f4962)) (.leaf 0x71b6ddf6e3))
      (.fork (.fork (.leaf 0x26ae973) (.leaf 0x2dcf3685fea5ccf4e743)) (.leaf
      (words [0x95c4a921910c07a7, 0x53ea814d625c12cc, 0xc01decdde5d4ad8d, 0xef571ab75369941b,
      0x38d16bca])))) (.fork (.fork (.fork (.leaf 0x17f3) (.leaf 0xb6256dab455140a3))
      (.leaf 0x2aa153ca9454029d92e091f)) (.fork (.fork (.leaf 0x4a060a2ff7) (.leaf 0x2274ffa6db))
      (.leaf 0x8003fd9fd8839)))) (.fork (.fork (.fork (.fork (.leaf 0x135e9ae4d6a6b1356)
      (.leaf 0x8b5ab6d0f2756)) (.leaf 0x15c6ade2ecd0d4752)) (.fork (.fork (.leaf 0x32dd73eb63)
      (.leaf 0x116b5b0ab45550a844b925a12b40c2)) (.leaf 0x9b4c93a4751388993349774aa9439a1910bc761)))
      (.fork (.fork (.fork (.leaf 0x573cf2e751) (.leaf 0x2d85516a814b4a568f4e79c))
      (.leaf 0x5ba6ba95c15b0a1b8f380c3)) (.fork (.leaf 0x6d2e517279)
      (.leaf 0x16dca524e6a72138c9284919a0ecad5b1ab6d52096843ca1aceae72b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x111a887) (.leaf 0x4529fecdca6d9)) (.leaf 0x5bdebaf593)) (.fork
      (.fork (.leaf 0x17ba9af) (.leaf 0x577eba324266530197f0bb25452a012e486e434a180f4e72f))
      (.leaf 0x2def595a5ec5fe244d075feaf717a4bc85b02a7d0d07a7))) (.fork (.fork (.fork
      (.leaf 0x111f) (.leaf 0x4a4a2fcadb568a5a4f4c700)) (.leaf 0x5ea26911180e1)) (.fork (.fork
      (.leaf 0x5f659d2cdf) (.leaf 0x5bb2bb2d0a54aa1e0ea4750)) (.leaf 0x4539ff4dc66db)))) (.fork
      (.fork (.fork (.fork (.leaf 0x22d3167) (.leaf 0xae033ed5b686f)) (.leaf 0x16f0aec53018009d3))
      (.fork (.fork (.leaf 0x56fd5a2a9d) (.leaf 0x57716c4a9f435a178eae0c1))
      (.leaf 0x4a5980ca8a53825c92d07a7))) (.fork (.fork (.fork (.leaf 0x490cea6735)
      (.leaf 0x11795feaa2d2be7a7)) (.leaf 0x34199f8b63)) (.fork (.fork (.leaf 0x56ee4e7241)
      (.leaf 0x7a1)) (.leaf 0x24fd10d685b3e995aca25c529c92c8728))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1778bba) (.leaf 0x6d536a6cfe4dea6cd23a8ba458226ce046d9))
      (.leaf 0x9a948ea244861)) (.fork (.fork (.leaf 0x3cad596a5d) (.leaf 0x273d17e8b52a1cf4e761))
      (.leaf 0xb7b56ea94d296946c942488d0a6032e556c6a9f54aaa010f2748))) (.fork (.fork (.fork
      (.leaf 0x32d4e7a701) (.leaf 0x139a94149fa4f122d685b2d580cadb568aa152e6757))
      (.leaf 0x324591868433f99d2c9a6483219340888)) (.fork (.fork (.leaf 0x531e2ff125)
      (.leaf 0x34055308783d19d48e9a0c1)) (.leaf 0x22d4b624b42578f3a0a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2b835bb) (.leaf 0x117a5fb2d895b673e)) (.leaf 0x11788b7328d4e0958)) (.fork
      (.fork (.leaf 0x4e9d806b9d) (.leaf 0x51cd776b61)) (.leaf 0x14735b0aa890e475a))) (.fork (.fork
      (.fork (.leaf 0x193683d) (.leaf 0x9c8ad855a27a7)) (.leaf 0x9d24e8a74139e)) (.fork
      (.leaf 0x574e74b35d) (.leaf 0x1b4ba61d2f695f4a99c848ea4691758914471a00c025b0a9052b4703))))))

/-- A part of `db6_13`. -/
def db6_13_17 : Bank ℕ :=
  .fork db6_13_15 db6_13_16

/-- A part of `db6_13`. -/
def db6_13_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe72733) (.leaf
      (words [0xaa34b91e9cf3a75d, 0xa0ccb75fb2d895ae, 0xe4249d24889b4471, 0xa56d12dd36d9a5dc,
      0x1b55d]))) (.leaf 0x6d5e75b38f)) (.fork (.fork (.leaf 0x24ba88d)
      (.leaf 0x2b934bda59c8e62d51246512e295b6a9143c9e9ce540c0))
      (.leaf 0xb7bcd4a4752348bfc48a238cc154fa1810bc7a7))) (.fork (.fork (.fork (.leaf 0x2def6f1)
      (.leaf 0x529e71f23a8b0b4017ecad1545a5bd12888a44021e10c483a4182098f4e743))
      (.leaf 0xdaa6d299f6ace)) (.fork (.fork (.leaf 0x38dac07) (.leaf 0x869))
      (.leaf 0x9494a224eab6256825912bc79d)))) (.fork (.fork (.fork (.fork (.leaf 0x19d0ce6) (.leaf
      (words [0x8643cc9d34e046d9, 0x36891d45ca2bd0e8, 0x3f99f8c065fc271d, 0x9fdbbadb55cf6853,
      0x38dbb52d]))) (.leaf 0x13a894845e18008b9)) (.fork (.fork (.leaf 0x24b2a81) (.leaf
      (words [0xd005b12aa4ec20c1, 0x2eb12c8934029de4, 0x2c293949292248fa, 0xedd756b8f5c1a625,
      0xa]))) (.leaf 0x5bc2da73a89b1ca0a22ed0a65bae7559ca844391d08e5c728))) (.fork (.fork (.fork
      (.leaf 0x1dd2743) (.leaf 0x574a74d39291f)) (.leaf 0xc9160295d67a2)) (.fork (.fork
      (.leaf 0x5bb62eb139) (.leaf 0x16d9aeace426d135489c34015aea844e8a5c92e095e48ea1d4f4672f))
      (.leaf 0x5bb2b955c05fe2d8953e756))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1336997)
      (.leaf 0x3429a0cd04)) (.leaf 0x6d46de36d3)) (.fork (.fork (.leaf 0x248a969)
      (.leaf 0x54d2178f4e761)) (.leaf 0x9462a012d07a7))) (.fork (.fork (.fork (.leaf 0x56941c20c1)
      (.leaf 0xc8ce01297948ca4452093460df)) (.leaf 0x2a194f8a7252021d90d886241d20c104c807)) (.fork
      (.fork (.leaf 0x4e55e6aee5) (.leaf 0x5b1ab791727fb)) (.leaf 0x4a4250cd0867f32ad4f4962))))
      (.fork (.fork (.fork (.fork (.leaf 0x251b287) (.leaf 0x38c7b498b5b3f9804b6056da9e8f4279d))
      (.leaf 0x13949c52e752d873c)) (.fork (.fork (.leaf 0x346eae9)
      (.leaf 0x2dc34bd9c84d8a51acd25dd2a8d522a844dea5a50bc7a3)) (.leaf 0x56568e6b61))) (.fork
      (.fork (.fork (.leaf 0x51ccea6749) (.leaf 0x5b657ecb61568a1b8f4e79c))
      (.leaf 0x94b4a31500968)) (.fork (.fork (.leaf 0x644e507265) (.leaf 0x78e))
      (.leaf 0x5bc6dc76d2aef575a9732978be45ae26ccfa5fead8d5b687443921b90d0757)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10de86b)
      (.leaf 0x1c61e2f52e22ff1718b5341da02bf654fa5650d67a73ce1e5ce7072e)) (.leaf 0x71b698f4b1))
      (.fork (.fork (.leaf 0x29cd2b691f) (.leaf 0xcca568a5cd0be7a7)) (.leaf 0xaecd6557ecb61)))
      (.fork (.fork (.fork (.leaf 0x1e52087) (.leaf 0x245ab6353925bd2b472a))
      (.leaf 0x54025a0e700a5)) (.fork (.fork (.leaf 0x56559aaccb)
      (.leaf 0x56e96c6ad154aa6cceba756)) (.leaf 0xdaaed36720973)))) (.fork (.fork (.fork (.fork
      (.leaf 0x113889b44d2265130) (.leaf 0x67dab6d0ca79d)) (.leaf 0x16d8ae052a1a009b5)) (.fork
      (.fork (.leaf 0x52cd5b6a95) (.leaf 0xa562b415448724372178eb875a))
      (.leaf 0x577980cb955b1a5a50f2757))) (.fork (.fork (.fork (.leaf 0x4524ee272b)
      (.leaf 0xbf656da57cf4e738)) (.leaf 0x3471a2ed0f2f796c2adb)) (.fork (.fork
      (.leaf 0x52b64f723d) (.leaf 0xe2fd71552a95e)) (.leaf 0x9431e70f3073d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x15c0ade) (.leaf 0x1c6dda9d73ab94cfe4dea6cd23a8b9458226ce046d9))
      (.leaf 0xa8653e29c9480807)) (.fork (.fork (.leaf 0x2ec5532a3f)
      (.leaf 0xaed4a0e482aa954329e94eea724b91e9cf38761)) (.leaf 0x9284471804b955b1a5a50f275d)))
      (.fork (.fork (.fork (.leaf 0x1512743) (.leaf 0x9434a0d5b6ad1540256d0de739))
      (.leaf 0x252128668433f9956c9a64832194f4962)) (.fork (.fork (.leaf 0x52c62d3123)
      (.leaf 0x747)) (.leaf 0x3fb4e54728)))) (.fork (.fork (.fork (.fork (.leaf 0x29634af)
      (.leaf 0x5739a14bfc5b1aa5547e87843aa190e9a702)) (.leaf 0x38b9c48c87)) (.fork (.fork
      (.leaf 0x24f6b93) (.leaf 0x5dd2d890bc761)) (.leaf 0x15d9ae5cd699f4c075b1256d0de79d))) (.fork
      (.fork (.fork (.leaf 0x2a950ea807) (.leaf 0xb61545a1b8f4e728)) (.leaf 0x824411a089042))
      (.fork (.leaf 0x531e75f355) (.leaf 0x6d2adc739a93aab6d5a2757))))))

/-- A part of `db6_13`. -/
def db6_13_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf0a783) (.leaf
      (words [0x79d3b01d58ea274d, 0x2b89524a424f90f2, 0x9053589a24b42599, 0x9334019a6bfc54fa,
      0xb09ad4d5a46912a8, 0xbb5d9aead30e9774, 0xb785ba6d]))) (.leaf 0x5b5694b47d)) (.fork (.fork
      (.leaf 0x564d0e6869) (.leaf 0x3b03c699d44e7a2d4c005b1ab45508969))
      (.leaf 0x15dcaeb564e8fac0154c2a410d08603d39d5ce900c3))) (.fork (.fork (.fork
      (.leaf 0x36afb51) (.leaf 0x6d2f67b3959c8ca3650305a8003fe9fe0fec5fbab854faa69520a2c513a836))
      (.leaf 0x8be45a22a914a89b44b1fd8ed4)) (.fork (.fork (.leaf 0x4905992cab)
      (.leaf 0x760e9874bb94244a16c0ad5554a74d2e496843a9e8cec26e3)) (.leaf
      (words [0x8653ae1d68e700c3, 0x5b6aa451f25c92bc, 0x4159f4c025dd2d85, 0xc5cda248d23d8b53,
      0x4ada25b8ab973949, 0x1b]))))) (.fork (.fork (.fork (.fork (.leaf 0x1e5af2b) (.leaf
      (words [0x86e4351e74f1e702, 0x54891d45d22c10f0, 0x41180ec045fcab5d, 0x9fd73ab895b86833,
      0x62e30717b6a5b4bd, 0x1c]))) (.leaf 0x89c44ba24895b)) (.fork (.fork (.leaf 0x26f6a8b)
      (.leaf 0x52f68e73a59a933056c2a8a)) (.leaf 0x4e7972ab634b425650f2860))) (.fork (.fork (.fork
      (.leaf 0x2006741) (.leaf 0x5bda52b244921490180cb63568a7452c686e4321e5ce726db))
      (.leaf 0xc04337d32887c)) (.fork (.fork (.leaf 0x71b62fb16b)
      (.leaf 0x29894b089cb349774ad154aa578eb6756))
      (.leaf 0x6d2e9874a99c84a1a2fcbfc4b925792b0865))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14faa7b) (.leaf 0x324591867f33a5340888)) (.leaf 0xc9864732116c4703)) (.fork (.fork
      (.leaf 0x296a9c9) (.leaf 0xe36d31a735368939a5c8f4e761)) (.leaf 0x2a790dc756))) (.fork (.fork
      (.fork (.leaf 0x2184e926db) (.leaf
      (words [0x7523a81d20e64728, 0x2bc86e4301d70eb4, 0x4b9a14cfa53825b9, 0xcdcd5a6a527e9234,
      0x16e29]))) (.leaf 0x1e6cf2c6022fe97b8bd25e42dd528c82e)) (.fork (.fork (.leaf 0x6cf609b043)
      (.leaf 0xd9fd2b2940ad7568aaa4f466d8)) (.leaf 0x48ea2ed00e7fd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x271b38b) (.leaf 0x250d2839282e4d5b6a804ada1e0f3874d)) (.leaf 0x1a28d0f2f6d358894))
      (.fork (.fork (.leaf 0x3b45712b75) (.leaf 0x49e1774ad7551aa290bc761))
      (.leaf 0xaecad88f38761))) (.fork (.fork (.fork (.leaf 0x5bd4f4e75f)
      (.leaf 0x2524b614b21e70e6a728)) (.leaf 0x5bc2dda760)) (.fork (.leaf 0x719651b283)
      (.leaf 0x2dc739a56da5a50f2757)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x123c91c) (.leaf 0x15cbaddcd726b535692248f9a14acd54d9e9cf3a702))
      (.leaf 0x6d56bbb5bf)) (.fork (.fork (.leaf 0x3fdd2d2953) (.leaf
      (words [0x78d3b09d1ce686db, 0xdc8694301e9cf38, 0x329764ba74b9a599, 0xab4d4a50527a669b,
      0x5b9e9833a69]))) (.leaf 0x15953ae9d58ea8701))) (.fork (.fork (.fork (.leaf 0x490c1860a5)
      (.leaf 0x64759fcce74d02679110886)) (.leaf 0x79c3a61ce0e5c0c0)) (.fork (.fork
      (.leaf 0x38ced0b) (.leaf 0x367f4a85b1aa5500a74d)) (.leaf 0x32dd73ea7c4b21cf4e660a3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x247b23b) (.leaf 0x1b4ba5252824f0d005fe25bd2b879d3b09d5ce8672f))
      (.leaf 0x1a3ec9360395d67a6)) (.fork (.fork (.leaf 0x2d8eaa9)
      (.leaf 0xaecaee953e9734af21ad0bc761)) (.leaf 0x14c2a5c34219fccbf64d3241520860))) (.fork
      (.fork (.fork (.leaf 0x4a34f3a739) (.leaf 0x17f8a8b4afa1e4f4e739)) (.leaf 0xa6152e1520860))
      (.fork (.fork (.leaf 0x574e517247) (.leaf 0x15c1)) (.leaf 0xb71ce69804bfc5b12b6ceae74d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5fe2fe97f0bf6)
      (.leaf 0x1d83da9ed2eb995b868230095d6ad1457a2950ca8073d19e74e046d9))
      (.leaf 0x26c524a8993349774873)) (.fork (.fork (.leaf 0x44cd546a71)
      (.leaf 0x4e8273539093e49ca2591225fc2a00f4e72f))
      (.leaf 0x15dea5e4a5a4a0d0a6032e556c6a9f54821e50c079c))) (.fork (.fork (.fork
      (.leaf 0x1b7a72f) (.leaf 0x4a09806bfd56dab452e6959)) (.leaf 0x48d2238863)) (.fork (.fork
      (.leaf 0x570e2cb12f)
      (.leaf 0x7196db35bda59529e749270680332d52aa844dea5c92bc8783b09d44e9a743))
      (.leaf 0x36a8d014b925b92d0738)))) (.fork (.fork (.fork (.fork (.leaf 0x2ba75d1)
      (.leaf 0x45d625912668030097f8b6356da5c8f3a72b)) (.leaf 0x14c2a5c32fd520860)) (.fork (.fork
      (.leaf 0x2b86bb3) (.leaf 0x295335e93c493a25cee86e82d85510a8653da5c92c885e39f1cf0e680a3))
      (.leaf 0xae256e90d0750))) (.fork (.fork (.fork (.leaf 0x40350ca83d)
      (.leaf 0x16c28794359e9cf3a760)) (.leaf 0xe32718b8c1c5e)) (.fork (.leaf 0x5b8e733367)
      (.leaf 0x14aea56341d53ea9543ca180eb474d))))))

/-- A part of `db6_13`. -/
def db6_13_20 : Bank ℕ :=
  .fork db6_13_18 db6_13_19

/-- A part of `db6_13`. -/
def db6_13_21 : Bank ℕ :=
  .fork db6_13_17 db6_13_20

/-- A part of `db6_13`. -/
def db6_13_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3971cb0e54728)
      (.leaf 0xbfd54fa1d10dc8644301e74eae74d)) (.leaf 0x6cf672b38b)) (.fork (.fork
      (.leaf 0x247e869) (.leaf 0x5bdedcf4b9a53c48980cbf856daa55500a7043ca184f4e74d))
      (.leaf 0x34119f4b62))) (.fork (.fork (.fork (.leaf 0x2dd36e7) (.leaf
      (words [0x8784039d0cdb60a2, 0x500a3f4b4a47d13a, 0xfd9714ad5568aa2d, 0xb3c5859faca2601a,
      0xac9cc4e3e2f71758, 0x1c65a5ed2828e73]))) (.leaf 0x1920c8b33a533c886)) (.fork (.fork
      (.leaf 0x368abfd) (.leaf 0x1c60da8ed2367abf75b126cd14a804))
      (.leaf 0x15c4add49e56c486a4342190ec274c)))) (.fork (.fork (.fork (.fork (.leaf 0x196ccb4)
      (.leaf 0x71b6dced0a67f33f1808bfd570ab293909bd4d9a2c10c88073d39e74e046d9))
      (.leaf 0x139693f4599a0c8a7)) (.fork (.fork (.leaf 0x4905532a7b) (.leaf 0x2d8d0bc74d))
      (.leaf 0x16ec5b19e98eae74d))) (.fork (.fork (.fork (.leaf 0x1db2733)
      (.leaf 0x3451a1ec0233f97fabd05e72f116c079c)) (.leaf 0xae352b9a0c9bf)) (.fork (.fork
      (.leaf 0x5b8e2d3137) (.leaf 0x16d9aead6f62cd160680335577aaa3545a9f12be91d44ea1e0f1e751))
      (.leaf 0x4da56c6a9f54aa57cf3a0a5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12e696d)
      (.leaf 0x71b6dcf47d42f9e58e9a702)) (.leaf 0x760ebaf5cf)) (.fork (.fork (.leaf 0x246a963)
      (.leaf 0x38db6f1b70cd7a504cca5d92a6d5148693d39d84eae72e)) (.leaf 0x94b2a012d079d))) (.fork
      (.fork (.fork (.leaf 0x291e0df) (.leaf 0x5e8ab6d5a29a5))
      (.leaf 0x15d2adf56aab4112c77e37901860a2)) (.fork (.fork (.leaf 0x4a05e72edf)
      (.leaf 0x2d8cf466da)) (.leaf 0x531a978d0867f32fd528864)))) (.fork (.fork (.fork (.fork
      (.leaf 0x250727d) (.leaf
      (words [0x79d3ab9d24e6c734, 0x536a9443c21a4f42, 0xec96c6adb5682aa5, 0x4649f9a02cca603a,
      0xd3aded2b66ad3529, 0x1c69da6db9edc36]))) (.leaf 0x11668ae2e2d2b472a)) (.fork (.fork
      (.leaf 0x3216ad7) (.leaf 0x2ecd0d685e)) (.leaf 0x2735296685300972aa704ac1e74e64728))) (.fork
      (.fork (.fork (.leaf 0x4e7cf2e73d) (.leaf 0x1b4da6352a55a2864)) (.leaf 0x51cd9a6b61)) (.fork
      (.fork (.leaf 0x5bb651b251) (.leaf 0x1b49))
      (.leaf 0x2db94a49c6494249d24867e32b17f4b945b1aa410e88724342180eba757)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10ca85f) (.leaf
      (words [0x86e4342190f4e703, 0x53ea8b53829052e4, 0x3e980cc015b0ab6d, 0x27493249117e8973,
      0x564e98d3909]))) (.leaf 0x6d5e98f4a9)) (.fork (.fork (.leaf 0x71a51728a5)
      (.leaf 0x30195a27a7)) (.leaf 0x573d53486a))) (.fork (.fork (.fork (.leaf 0xe2f) (.leaf
      (words [0x83a4182098e8e703, 0x52089444522010ca, 0xcb5da8dd86802b45, 0xa5411a010fec7973,
      0x368be45a22bf1548, 0x413919a749da49d2, 0x1b54a54529a9]))) (.leaf 0x6492529064087)) (.fork
      (.fork (.leaf 0x51ed9a6cbf) (.leaf 0x2b41598aca)) (.leaf 0x3b07b55601ab7d23a807)))) (.fork
      (.fork (.fork (.fork (.leaf 0x224b121) (.leaf 0x2dd8cfb5fe2b6d0dc756))
      (.leaf 0xb59566a904999)) (.fork (.fork (.leaf 0x291aa95) (.leaf 0x2b94ad055421e10e485e))
      (.leaf 0x13905ceab6d2e4742))) (.fork (.fork (.fork (.leaf 0x44a4ea2729)
      (.leaf 0x16f6b714a0e48123e8bfc5c621ad0a60329f52be8784352190f4e74c)) (.leaf 0x71b38c4d07))
      (.fork (.fork (.leaf 0x52a64ef23b) (.leaf 0x14b1)) (.leaf 0xb71d2f62fd16b8972b6d2bc95c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x15a2acb)
      (.leaf 0x1c6dae552ca6d2cfa4d9a58cf3a742)) (.leaf 0x4b925a12bc7fb)) (.fork (.fork
      (.leaf 0x2e254e2a3f) (.leaf 0xe36d318f4e761)) (.leaf 0x2b954b292848f172ab6354a2a012d2879)))
      (.fork (.fork (.fork (.leaf 0x2724f326e5) (.leaf 0x603ab6d5a2a77))
      (.leaf 0x38c1b486022fe57b8bd25e42721160798)) (.fork (.fork (.leaf 0x51f626b121)
      (.leaf 0x2a551726db)) (.leaf 0x221ab955b1aa1d2b473f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14a8a5352929454a0) (.leaf 0x9c54a1a5072506852b6d50097343c1e70e9a742))
      (.leaf 0x6002fd96c2a3e)) (.fork (.fork (.leaf 0x48e5752b95) (.leaf 0x24f0cd34b4a178eb4746))
      (.leaf
      (words [0x95a44da1bcf3a6e3, 0x59ca7253825792b8, 0x269920c005b12b41, 0xae33f99f8cfa664b,
      0xcbaddd2f646916a8, 0xe31ed26bb35])))) (.fork (.fork (.fork (.leaf 0x274d1767fd)
      (.leaf 0x1bbcb6243720e90608263d39e74ec2747)) (.leaf 0x93e49419a4b94552a1e4eba701)) (.fork
      (.leaf 0x52e6743351) (.leaf 0x36954ae6802d8d550878))))))

/-- A part of `db6_13`. -/
def db6_13_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xec275b) (.leaf
      (words [0x95a4ac1e74ea272a, 0x996bfc5d9a5c92d0, 0x49a014ef26833415, 0x5852729253528964,
      0x57569894bba]))) (.leaf 0x570e967473)) (.fork (.fork (.leaf 0x51cd0d6861)
      (.leaf 0x43ca1a0f4e757)) (.leaf
      (words [0x85e3d39e74e98703, 0x7a4bc85b0aa7d47c, 0xa4e2ff1226002f71, 0x36719adef593a5c4,
      0xe])))) (.fork (.fork (.fork (.leaf 0x347fa39) (.leaf 0x251b05a7fb3fd1fe0bf75c9ab854d2a41))
      (.leaf 0x15d2adf56aab412448963bf1bc80c1)) (.fork (.fork (.leaf 0x45759faca3)
      (.leaf 0x2bb6b605682b31520807)) (.leaf 0x2b9739a9ca4e426b53589ab2b6d2e4757)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1c6ee31)
      (.leaf 0x1c66a56d1cda14d016012fd9548aa245ca2bd0ea8653d19e74f0a750)) (.leaf 0x6f43779ba893f))
      (.fork (.fork (.leaf 0x4d6d536a87) (.leaf 0xe34a6f4f4678d))
      (.leaf 0x2de96eeb73ceb26d13669b0494626ccb76513019714b6054faa54eba757))) (.fork (.fork (.fork
      (.leaf 0x1fe2735) (.leaf 0x8b5ad852be7a7)) (.leaf 0x8bc328d4e0958)) (.fork (.fork
      (.leaf 0x71862e3167) (.leaf 0x2b832799282b452d0756)) (.leaf 0x15ae8bb3d31e90e006d8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x14d0a66) (.leaf 0x571ab78c045fd2ec50d4752))
      (.leaf 0x6d3700b7f1)) (.fork (.fork (.leaf 0x4e7d38e96d) (.leaf 0x139a93a29dd2e67a7))
      (.leaf 0x15959282e556c6879))) (.fork (.fork (.fork (.leaf 0x1a3b)
      (.leaf 0x4e6d5b6ad153ba5690f20a3)) (.leaf 0x26d135e9aa26b13449984b7a54929093e)) (.fork (.fork
      (.leaf 0x4e5609affd) (.leaf 0x36a74c0a5652815a2aa854a9e84f1a6e3)) (.leaf 0x3271930c96))))
      (.fork (.fork (.fork (.fork (.leaf 0x26d3363) (.leaf 0x274127c5fc2d8d500a7151fa578f4e701))
      (.leaf 0x17f8bf72f15330880)) (.fork (.fork (.leaf 0x33a57a2b63) (.leaf 0xcd25dd2a110bc761))
      (.leaf 0x16e9b6b570696717489c34019fcb6254caa552d28734322178ec2728))) (.fork (.fork (.fork
      (.leaf 0x5b4cf0675b) (.leaf 0x25271788b3c4716c2a8b4dea5a52c49593d39e70e7a0a4))
      (.leaf 0x5bde75f35454fa5c92de7a7)) (.fork (.leaf 0x718e51b27b)
      (.leaf 0x2db94b2941c9fa4e925067d2fe96c496943c9d5ce9873c)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x112e893) (.leaf 0x15caa3eaff553ea9143a21b90c88603d39e58ea0702))
      (.leaf 0x6d2eba75bf)) (.fork (.fork (.leaf 0x1bb6941) (.leaf 0x367eacb4d99e34e046e4))
      (.leaf 0x15955fb2d85530864))) (.fork (.fork (.fork (.leaf 0x115b) (.leaf 0x17fd))
      (.leaf 0xbf656f271915c796)) (.fork (.fork (.leaf 0x368ad01)
      (.leaf 0x2b9eb635682a5537a9b54039fecf4278d)) (.leaf 0x13a494930097f8a7c4b21e8ce58728))))
      (.fork (.fork (.fork (.fork (.leaf 0x22ff179) (.leaf 0x67dab6d2e479c))
      (.leaf 0x27013769b632d151673c)) (.fork (.fork (.leaf 0x576d5d6a9b)
      (.leaf 0x2dd56ddb6b52ea95f4a96693305774b62554aa7d2be87342f1e8cec2700))
      (.leaf 0x9484a19a10cfe64d32414f4962))) (.fork (.fork (.fork (.leaf 0x49ccf06733)
      (.leaf 0x1b4b94645c5a00bfc554aa2d2be7a7)) (.leaf 0x5ba1548874)) (.fork (.fork
      (.leaf 0x5726507245) (.leaf 0x86b)) (.leaf 0xb71d64e734adb552a5a4eae74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17aabcf) (.leaf 0x1d83da5ecfe940d066012b5d5a2aa45202190f4e79d))
      (.leaf 0x9af491a25c869)) (.fork (.fork (.leaf 0x445550aa71) (.leaf 0xbb1543a9dcf4e761))
      (.leaf 0x24a12476032e556c6879))) (.fork (.fork (.fork (.leaf 0x337cece703)
      (.leaf 0x38d9c669cdc9f64f1272916b3f595ab63539a5b8e7272f)) (.leaf 0x8213ca9594785)) (.fork
      (.fork (.leaf 0x56fe2bf12f) (.leaf 0x2db35d5adece69a00cd55deaa8d51695f44ea1e0f1e751))
      (.leaf 0x44752d895e)))) (.fork (.fork (.fork (.fork (.leaf 0x2b975c5) (.leaf 0x4e8150a742))
      (.leaf 0x129694632b5500968)) (.fork (.fork (.leaf 0x52e57f2ba9)
      (.leaf 0x297acc85d82ea56c2a9f520a5a10bc0c3)) (.leaf 0x16f667d2fd96c4ad05672a8d0f086a)))
      (.fork (.fork (.fork (.leaf 0x1dc682f) (.leaf 0x16c2ad154f2a650d47a7))
      (.leaf 0xb715b82db96da)) (.fork (.leaf 0x5b5e71f367)
      (.leaf 0xa9854821a10c07603af1d30e8e0c3))))))

/-- A part of `db6_13`. -/
def db6_13_24 : Bank ℕ :=
  .fork db6_13_22 db6_13_23

/-- A part of `db6_13`. -/
def db6_13_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe86741)
      (.leaf 0x36a96e9aeaca315b6aa354faa55516a774b4a1b8f34756)) (.leaf 0x718e74739b)) (.fork (.fork
      (.leaf 0x26a6865) (.leaf 0x5bde98d2965feab6d54aa9f43ca1a0f4e74c))
      (.leaf 0x226acd55dea9c92b472a))) (.fork (.fork (.fork (.leaf 0x301f809)
      (.leaf 0x195ab935c529c92b472a)) (.leaf 0xdab6d31a02ad0)) (.fork (.fork (.leaf 0x3ccda0ec93)
      (.leaf 0x76038d3c60da434116c0ad448f9fecf426d9)) (.leaf 0x9b44942270878)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a02cff) (.leaf 0x2dc7366669ae4d6c6adb5541d74eae74d))
      (.leaf 0x3b01d58e986e3)) (.fork (.fork (.leaf 0x24daa81)
      (.leaf 0xb7a5baadad2839283349774aa94afa1e10e6761))
      (.leaf 0x1c6db78db8e75d3a694145f9a14cfe64d324180cad054a21e4e500c0))) (.fork (.fork (.fork
      (.leaf 0x1dfa757) (.leaf 0x139a8b32b41482968)) (.leaf 0xa562ea50bc746)) (.fork (.fork
      (.leaf 0x64662eb145) (.leaf 0xa98)) (.leaf 0x2b9d4c155421e0f380c1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x135a9a9) (.leaf 0x2de16e667f3355544872)) (.leaf 0x718eddb6e1)) (.fork
      (.fork (.leaf 0x49fd37e965) (.leaf 0xae7ce8a73537a9b84d525072724b1217cf4e743))
      (.leaf 0x2b2b297944c9f64a0b955b1aa2d2d2879))) (.fork (.fork (.fork (.leaf 0x16b3)
      (.leaf 0xbfd5e8ad895b6ad1)) (.leaf 0x26a523a891225111488042fa0e9060826)) (.fork (.fork
      (.leaf 0x71bde9af39) (.leaf 0x702)) (.leaf 0x71a38bcd0b67f2b513788a4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x252f293) (.leaf 0xc0756da1e4f3a756)) (.leaf 0x14b2a542e9d0c874c)) (.fork
      (.fork (.leaf 0x76055d2adf) (.leaf 0x8b533497749bf4b4a5790bc761)) (.leaf 0x4e312dc73e)))
      (.fork (.fork (.fork (.leaf 0x52f4f3a74d) (.leaf 0x5b0a58d2bc728)) (.leaf 0xae352b597eb61))
      (.fork (.fork (.leaf 0x6d2e51b271) (.leaf 0x0))
      (.leaf 0x5bdadc74a99d745ada02bfd5b1ab6d52a8794342180f4e757)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x10f2877) (.leaf 0x5fb2a7d2d286e4342190ec072e)) (.leaf 0x5b76b8b593))
      (.fork (.fork (.leaf 0x2b5d37e91f) (.leaf 0xe306d5b67ec005662014ff67a7))
      (.leaf 0x2ba35beacac5ea2f113889b2d8d544a9f51fa57d0e486b4341d68ea4701))) (.fork (.fork (.fork
      (.leaf 0x1005) (.leaf 0x2f5134888c)) (.leaf 0x1990bb054c21a0ea00c3)) (.fork (.fork
      (.leaf 0x2baecc9) (.leaf 0xe2fd7069614a7685ad8d552a954d9a5a52bc89d3a99d34dca6db))
      (.leaf 0x6d53694d0b)))) (.fork (.fork (.fork (.fork (.leaf 0x11608af45722b5158)
      (.leaf 0x15c067db0195b686f)) (.leaf 0x16e8ae852e17f09c7)) (.fork (.fork (.leaf 0x2b4aa99)
      (.leaf 0x15a085e)) (.leaf 0x1804b6343a21c90d486442f1e98eae74d))) (.fork (.fork (.fork
      (.leaf 0x45ecf4672b) (.leaf 0x129494049b24c4ff676f342d6c68794361e9cf3a0a3))
      (.leaf 0x576a984c02)) (.fork (.fork (.leaf 0x52ee51723d)
      (.leaf 0x117888aab5d508a7653a29c12c8962)) (.leaf 0x4a4a49ac025fe2a292d28743d01d5ce9a72f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1714b88) (.leaf 0x2b695acad4))
      (.leaf 0x10007fb3fb1934837)) (.fork (.fork (.leaf 0x369d4bea55)
      (.leaf 0x38db5d9ae24e6a52d28e94049fa4f5246916c5f995ab604b921bd0d072f))
      (.leaf 0x928491da14b955b1aa552d2879))) (.fork (.fork (.fork (.leaf 0x17f679d)
      (.leaf 0x48f15b6ad14372190e8672f)) (.leaf 0x275d3a468433f996ac9a6483219514972)) (.fork (.fork
      (.leaf 0x52f62e7123) (.leaf 0x369b3a49cd2b6d2d095e))
      (.leaf 0x3d31e00ef671a3779930b624182098f3a74d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x298b4c1) (.leaf 0x122d8ba2d8d5089734ad1e9ce6872f)) (.leaf 0x106482d325d2a483a))
      (.fork (.fork (.leaf 0x4d3d74eb9d) (.leaf 0x14bda52c5d52bc85e))
      (.leaf 0x271717a8b845756c4ad056725a12b479d))) (.fork (.fork (.fork (.leaf 0x2bad176807)
      (.leaf 0x36975c0944c9e647523691a45d625cad1554a5792b879d)) (.leaf 0x8b545a22cd164)) (.fork
      (.leaf 0x571672b359) (.leaf 0xb71ce695b6757))))))

/-- A part of `db6_13`. -/
def db6_13_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf467a1)
      (.leaf 0xb6edb66b935bb9af4d6a6ad27967d2b6d5a2a804b49d74e54702)) (.leaf 0x600e97748b)) (.fork
      (.fork (.leaf 0x5765172869) (.leaf 0x15cf5b1a1a90c0748))
      (.leaf 0x71b38cd6f7ac9b411a00a9f43c21910c0760))) (.fork (.fork (.fork (.leaf 0x38cbc63)
      (.leaf
      (words [0x83a418209900a733, 0x2d291d44a2229100, 0xd855c2a80533a5bd, 0x123741b78da764ca,
      0x3e79e3ba1da8e2a7, 0x4328d8b8bfe1e84f, 0x27]))) (.leaf 0x1c08dc86da)) (.fork (.fork
      (.leaf 0x49fda0ecad) (.leaf 0x1b52d9ead8d36a804)) (.leaf 0x271927c93945912c4958)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ff2ff7) (.leaf 0xae3b3f56c6a9448ea1d10e4864))
      (.leaf 0x249524091b32a9724965)) (.fork (.fork (.leaf 0x4e555aaa85)
      (.leaf 0x16ecb71db4ebb55c65682b3552086a4329d5ce8e703))
      (.leaf 0x2da54b29afca0a2d4d0a5cead8d4ee879))) (.fork (.fork (.fork (.leaf 0x2032761)
      (.leaf 0x4a596c0ad14af9e9cf38729)) (.leaf 0x1c60683ab5937c8a6)) (.fork (.fork
      (.leaf 0x4e2e4e722d) (.leaf 0x38c94c4a5dd2c27491748b8b42d5a2a954dea5c92d0756))
      (.leaf 0x1d83b74d30e9774b09aac471804a9f54a9e9cf3a74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1522a8f) (.leaf 0x2f2978cbc4)) (.leaf 0x10427953849594785)) (.fork (.fork
      (.leaf 0x2db69bf) (.leaf 0x1c6da634da0f4e761)) (.leaf 0x92848f172ab6354f25a50f286e))) (.fork
      (.fork (.fork (.leaf 0x229cf1e6db) (.leaf 0x572a736d0a5fb2d895b6ad14b79d84eae743))
      (.leaf 0x25052786022fe97b8bd25e42e552d0738)) (.fork (.fork (.leaf 0x48f623b10d)
      (.leaf 0x2b814a4554aa550f0760)) (.leaf 0xb624b21cf4e660a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2737395) (.leaf 0x180ebfd)) (.leaf 0x7173688bfb)) (.fork (.fork (.leaf 0x445573ab89)
      (.leaf 0x26bd279669aef55a8aa354325a50bc0c1)) (.leaf 0x8bf29d92bc79d))) (.fork (.fork (.fork
      (.leaf 0x6cf4f1a783) (.leaf 0x14c6a594a5e507275928b4296c29694379e70e8c733))
      (.leaf 0x1593a39b301544a904392180eb4748)) (.fork (.leaf 0x71b652b283)
      (.leaf 0xbf65b12aa10f0757)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4af25712b4958) (.leaf 0x2b77273923491247c0c3)) (.leaf 0x718eba75c9)) (.fork (.fork
      (.leaf 0x224695f) (.leaf 0x15cfa6321b90bc7a7)) (.leaf 0x2da738c94145a9a14b9f54faa550f273c)))
      (.fork (.fork (.fork (.leaf 0x250e0a3) (.leaf 0x228aa74)) (.leaf 0xada5542a281840a4)) (.fork
      (.fork (.leaf 0x4a05c46dc7) (.leaf 0x1b3f5b1ab2952a805)) (.leaf 0x1b4d946ab6d2d079d))))
      (.fork (.fork (.fork (.fork (.leaf 0x12509274932495248) (.leaf 0xaa94372190f4e79d))
      (.leaf 0x68233e96c2700)) (.fork (.fork (.leaf 0x5b6d5aaaa9) (.leaf 0x54fa57d0d685e))
      (.leaf 0x1c68e2f341d9fcc9a6482b513788a4))) (.fork (.fork (.fork (.leaf 0x4d54e9a743)
      (.leaf 0x530e2f917889cc4be242c06)) (.leaf 0x575ab853a291f)) (.fork (.fork
      (.leaf 0x575e52b247) (.leaf 0xad0)) (.leaf 0x1c6ee335b72b9cd005b1aa950e88724321d74eae748)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x180ec01)
      (.leaf 0x1d83da5ecfe9874bca545281a0cb635482a390d0748)) (.leaf 0x137092c450179087d)) (.fork
      (.fork (.leaf 0x228aa77) (.leaf 0xc06)) (.leaf 0x4941a14b955b1aa41500879))) (.fork (.fork
      (.fork (.leaf 0x1baa74d) (.leaf 0x12835fe2d855b6ad1)) (.leaf 0x93f4599a0c8a7)) (.fork (.fork
      (.leaf 0x57562eb12f) (.leaf 0x2dc34bb9d2ab452e486f)) (.leaf 0x2dab5d45b1aa7952a879)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2bbb5db) (.leaf 0x4e522d6d0b)) (.leaf 0x15d8ae7332d530868))
      (.fork (.fork (.leaf 0x5ba57f2bbd) (.leaf 0x29731728b644e6242757))
      (.leaf 0x2ded5ca6852fd96c4aa643c21a90c874c))) (.fork (.fork (.fork (.leaf 0x224e869)
      (.leaf 0x5b0a1acf4e757)) (.leaf 0x2b2747b5b1aa890e475a)) (.fork (.leaf 0x5bde75b367)
      (.leaf 0x16f4b774eb274d3636032a8951497243c9e70e980c0))))))

/-- A part of `db6_13`. -/
def db6_13_27 : Bank ℕ :=
  .fork db6_13_25 db6_13_26

/-- A part of `db6_13`. -/
def db6_13_28 : Bank ℕ :=
  .fork db6_13_24 db6_13_27

/-- A part of `db6_13`. -/
def db6_13_29 : Bank ℕ :=
  .fork db6_13_21 db6_13_28

/-- A part of `db6_13`. -/
def db6_13_30 : Bank ℕ :=
  .fork db6_13_14 db6_13_29

/-- A part of `db6_13`. -/
def db6_13_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x14a0a3) (.leaf 0xb74d73a978757))
      (.leaf 0x63e670b375)) (.fork (.fork (.leaf 0x229688d) (.leaf 0x943ad855007a7))
      (.leaf 0x2de14c6a5e45ea2f113854fa17cec072e))) (.fork (.fork (.fork (.leaf 0x2db36d3)
      (.leaf 0x1a16d01)) (.leaf 0x16f0b733355544872)) (.fork (.fork (.leaf 0x645d7eebcf)
      (.leaf 0x335553e85e)) (.leaf 0x2b895ba93cad892d086a4342190ec274c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1912c87) (.leaf 0xe36719add95d9ae2b42952a878)) (.leaf 0x138a93945699f489b))
      (.fork (.fork (.leaf 0x459d5aea73) (.leaf 0x1b55)) (.leaf 0x5bc6b8d4c6685b0196c686e))) (.fork
      (.fork (.fork (.leaf 0x1bde761) (.leaf 0x2ff15b6ad1)) (.leaf 0x406201c953)) (.fork (.fork
      (.leaf 0x577e2ff12f) (.leaf 0x760f8c35d5ae3d30e97716c89644a224c0a5))
      (.leaf 0x14b854aa1e0ec074c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12be95d) (.leaf
      (words [0x7853a69c08dca0c0, 0x2b886c431201cf4e, 0xb3552aa8a5382579, 0x7e2fe15d2ae156da,
      0x8c94449d22591226, 0x894b09d64e9a5252, 0x572e9]))) (.leaf 0x71b6bbf5c3)) (.fork (.fork
      (.leaf 0x451534a959) (.leaf 0x577e2ff12c89244892b87a7)) (.leaf 0x258d2bc95a))) (.fork (.fork
      (.fork (.leaf 0x1365) (.leaf 0x64672053748a3339d7a2adb4cf222ce86739)) (.leaf 0x3429938086))
      (.fork (.fork (.leaf 0x7195c5ae23)
      (.leaf 0x15d5a5e52c294f2868bf45aa014ef25b1ab4552a9bf4ac9e84eb8748))
      (.leaf 0x5bdedcf4b99b34a5a51b12288e30197f0bf654aa9c115e74d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x126493149824bd25c) (.leaf 0x718e95b3528914471a14bfc56dab450f08693ce9d5ce68702))
      (.leaf 0xf347952ddd28882c)) (.fork (.fork (.leaf 0x2fd2ad1) (.leaf 0x2748973435a178ec272e))
      (.leaf 0x2dced0b5caad8d0f274d))) (.fork (.fork (.fork (.leaf 0x4d8ceb673d)
      (.leaf 0x22f6a8b54029f12be7a7)) (.leaf 0x56b9ff0dc66db)) (.fork (.fork (.leaf 0x5b664f3251)
      (.leaf 0xd0a)) (.leaf 0x564d6c6aa54392180eb4748)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x100c804) (.leaf 0x6802a7d2d286e4341d80eae72f)) (.leaf 0x6d2e97b4a7)) (.fork
      (.fork (.leaf 0x5ba5162875) (.leaf 0xc065689e9ceac74d))
      (.leaf 0xb785ba6dbb1718b545a2271136683ad8d47e872))) (.fork (.fork (.fork (.leaf 0x1b4a085)
      (.leaf 0x9c8c9fa2f717176c2e2d5b4ad153ea9c138e9694452200f0a703)) (.leaf 0x290123c806)) (.fork
      (.fork (.leaf 0x4d45982cb7)
      (.leaf 0x57069894b0a53c5a9a00cca5d92d8d552a954d9a5a513a86f3b09d4ce9a6e5))
      (.leaf 0xe315b76bbd5ceae5d2bd53c86e)))) (.fork (.fork (.fork (.fork (.leaf 0x208f043)
      (.leaf 0x1c61da96d2b6894bca5434199faad65662a4137c9b4457a1a0e90702)) (.leaf 0x928491a478969))
      (.fork (.fork (.leaf 0x51c5532a8f) (.leaf 0x91c45da018f40701)) (.leaf 0x5caad8d0f2860)))
      (.fork (.fork (.fork (.leaf 0x20be7a3) (.leaf 0xb60568a57cf4e729))
      (.leaf 0x1b52603afe97b8bd25e427491747a2)) (.fork (.fork (.leaf 0x4ea652322d)
      (.leaf 0x38df1748b534152e4968)) (.leaf 0xbc9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x153aa99) (.leaf 0x414a0a104c)) (.leaf 0x10647a638d18087a3)) (.fork (.fork
      (.leaf 0x6d453a29b3) (.leaf 0x1c6dae7d318f4e761)) (.leaf 0x9284912478b955b1aa552d2879)))
      (.fork (.fork (.fork (.leaf 0x256ce566e5) (.leaf 0x139b56dab454ee72f))
      (.leaf 0x2b8d5bc6022fe97b8bd25e42ecd0d4752)) (.fork (.fork (.leaf 0x4a262db10b)
      (.leaf 0x14bc5512a690d4761)) (.leaf 0x38d9c669d24a462d4d0a4b92588e640a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x274b3a1) (.leaf 0x12508962fe17ecadb55425650f086a4321e9ce9a743))
      (.leaf 0x38d5b52601a7491747a2)) (.fork (.fork (.leaf 0x44cd776b89)
      (.leaf 0x15c99c84d7a4f0cc85d82d8553e96842f1d84eae0c3)) (.leaf 0x682a560e56703))) (.fork
      (.fork (.fork (.leaf 0x7184f3278f) (.leaf 0x2b9739a941c9fa4e52435b0ab6d4f696c4b4a5890d4868))
      (.leaf 0x9cd4a0a2d4d0a)) (.fork (.leaf 0x529671b351)
      (.leaf 0x5772b915b4ad54e6a4feb6256dab455469ac4d126612d09664ae1d84eae0c1))))))

/-- A part of `db6_13`. -/
def db6_13_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe9a74b)
      (.leaf 0x52f153e96943721a0f4e760)) (.leaf 0x71b674f39b)) (.fork (.fork (.leaf 0x26c2875)
      (.leaf 0xe36dbde52eadb54aa1e4f4e757)) (.leaf 0x25b12c4958))) (.fork (.fork (.fork
      (.leaf 0x323b917) (.leaf 0x6d25392799)) (.leaf 0x719b8b8d09)) (.fork (.fork (.leaf 0x20b6c9d)
      (.leaf 0x1d83a61d2ee5272844e9a5a0f466e3)) (.leaf 0x14b3941c9d50ca733)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a16d09) (.leaf
      (words [0x8643cc9d34e046d9, 0x36891d45ca2bd0e8, 0x3f99f8c03566a71d, 0x775b6abad17e6853,
      0x71b76a5b3fb]))) (.leaf 0x43c21b90c87fb)) (.fork (.fork (.leaf 0x4a055b6a7f)
      (.leaf 0x568aaa50bc74d)) (.leaf 0xaef575153c86e))) (.fork (.fork (.fork (.leaf 0x1e6678f)
      (.leaf 0x2dc55daae851cda14a8e437a190ea4750)) (.leaf 0x1c5e5fca71915c796)) (.fork (.fork
      (.leaf 0x6d2e2eb15f) (.leaf 0x1b53da5d756b832708af340152aa8b4b925a12b4756))
      (.leaf 0x718367ed0b56b1e0ce046d9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x136a9b3)
      (.leaf 0xb785ba2dcccfe5b0a9050e8760)) (.leaf 0x71b6deb6e1)) (.fork (.fork (.leaf 0x26ae96d)
      (.leaf 0xe36d77eb9f3689412b2d2d28643d39d48e98743)) (.leaf 0x5b4e5072505caa5a50f2732))) (.fork
      (.fork (.fork (.leaf 0x2fae0df) (.leaf 0xe34719a74939b603ab6d5a2739))
      (.leaf 0x2a91534a9052025c12cc95c4a9252127c91d)) (.fork (.fork (.leaf 0x48b5ff6ff9)
      (.leaf 0x1b45)) (.leaf 0x136e92b44f99bcbc644a222910686c43120e9060826)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26ab351) (.leaf 0x5b8e73516b56daa550f2756)) (.leaf 0x15caae02ec50dc756))
      (.fork (.fork (.leaf 0x32b572ab63) (.leaf 0x22d4cd25dd25790bc761)) (.leaf
      (words [0x968439a1a8ec272e, 0xa00bfc5b12aa5534, 0xd5a48923e8964499, 0xe95732b8f5c19ae4,
      0xb755b76dad5dba])))) (.fork (.fork (.fork (.leaf 0x56f4f0a753)
      (.leaf 0x16c2a8b4b625a0f4e728)) (.leaf 0x5b510e875c)) (.fork (.leaf 0x6d36517277)
      (.leaf 0x2db94a493ac9419f8b635482a012d095843ca1aceae0a5)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1106881) (.leaf 0x1a0ca9f4b4a1b90d0760)) (.leaf 0x5bbebbf593)) (.fork
      (.fork (.leaf 0x17a69a5) (.leaf
      (words [0x7a73cb9d4ce8e6e5, 0x74eacb548a5cd23e, 0xe9a6ad352664b019, 0x36f196bbf4c1a59c,
      0xe]))) (.leaf 0x520272515e805))) (.fork (.fork (.fork (.leaf 0x1063)
      (.leaf 0x1927c88641980ec045fd2f516c288a)) (.leaf 0x5ea26911180df)) (.fork (.fork
      (.leaf 0x2ddecd5) (.leaf 0x52ba958b635662a5500e7a1)) (.leaf 0x570a47d00a7fd3d31e90dc66db))))
      (.fork (.fork (.fork (.fork (.leaf 0x22d3165) (.leaf 0x2b80cfb56da5a50de743))
      (.leaf 0x16f2aed53098049d1)) (.fork (.fork (.leaf 0x56ed596a99)
      (.leaf 0x52f6952b61554aa7d48295f435a178eae703)) (.leaf 0xb955b1aa7d0f274d))) (.fork (.fork
      (.fork (.leaf 0x48f4e9a739) (.leaf 0x29cd2be7a7)) (.leaf 0x602132887c)) (.fork (.fork
      (.leaf 0x564e4a323f) (.leaf 0x14bd)) (.leaf 0x5b8e734adb4b49d6ceae74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1764bb0)
      (.leaf 0x71b36a9b53ae756e1808adb5652a7d1748b04039e9cf44702)) (.leaf 0x9aa48f224885f)) (.fork
      (.fork (.leaf 0x3b754faa5f) (.leaf 0x54da5c8f4e761)) (.leaf 0x4321d30e90746))) (.fork (.fork
      (.fork (.leaf 0x32ace66701) (.leaf 0x275f3526032b6d5a2a854329d5ce7e702))
      (.leaf 0x301d80468433f99bac9a6483219334882)) (.fork (.fork (.leaf 0x531e2fb123)
      (.leaf 0xe349e8cf1e6e5)) (.leaf 0x1b4ba5ed2ca95128d93ac8da46879d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2b7b5bb) (.leaf 0x252f28667f2a014f47a7)) (.leaf 0x117a8b832854e495a)) (.fork
      (.fork (.leaf 0x4e7d7eeb9d) (.leaf 0x25a10bc761))
      (.leaf 0x3695b44aec52a64f12348b5c4719fccfa5b12b3952a87543521a0f3a761))) (.fork (.fork (.fork
      (.leaf 0x1922833) (.leaf 0x5b0ab44f4e79d)) (.leaf 0x9c84e3a71938a)) (.fork
      (.leaf 0x573e73f359) (.leaf 0x48f22e4ff87a3))))))

/-- A part of `db6_13`. -/
def db6_13_33 : Bank ℕ :=
  .fork db6_13_31 db6_13_32

/-- A part of `db6_13`. -/
def db6_13_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe6a733)
      (.leaf 0x16e9b6cce4249d24889b34019fccb75b12b5d5469724b61e9cf3a75d)) (.leaf 0x6d5675b38f))
      (.fork (.fork (.leaf 0x2492879) (.leaf 0x38db6f7ac9ca5e244adb43c9e9ceae74d))
      (.leaf 0x2dab4a99a949e248116a8af44e224511c886b4019a6cc15b0a26d0d272e))) (.fork (.fork (.fork
      (.leaf 0x2def6ef) (.leaf 0x14a89aa34015a2aa9545a5bd0dc743)) (.leaf 0x36a1b4667dab2936489a))
      (.fork (.fork (.leaf 0x38cec03) (.leaf 0x1235)) (.leaf 0x24ff167)))) (.fork (.fork (.fork
      (.fork (.leaf 0x19aacd3) (.leaf
      (words [0x8613cc9d34e046e5, 0x59a9c74d9a5c123a, 0x4299fccfc6032fe1, 0xddce6a48923e8963,
      0x5bd6b9f5cba]))) (.leaf 0x13a094445c17f08b1)) (.fork (.fork (.leaf 0x4945552a81)
      (.leaf 0x14c4a58527292535e8b54592014ef2568aaa52d2761))
      (.leaf 0x16ddae54e627253639a84d39a14742))) (.fork (.fork (.fork (.leaf 0x1dc6743)
      (.leaf 0x226ce046da)) (.leaf 0xd1764595c2796)) (.fork (.fork (.leaf 0x5bb62e7137)
      (.leaf 0x2db35d5adec92a270d0b6692ee95a2aa354f29c13a29bd4b9257d0f0751))
      (.leaf 0xa9f54aa1e4eb875a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1336995)
      (.leaf 0xe36ed4f69b5ceae533f95949b345ca1c90be8073cb1e14e046d9)) (.leaf 0x6d2edd76d9)) (.fork
      (.fork (.leaf 0x248e967) (.leaf 0x54d21bd0bc7a7)) (.leaf 0x941c935956c035caab6d54a732)))
      (.fork (.fork (.fork (.leaf 0x2b2a0c3) (.leaf
      (words [0x76f3a41cf4e6872a, 0x6c2adb4d1a234f30, 0x552286fec76a2f45, 0x474a1e5052738ba4,
      0x4a464e6e6f12969, 0xe36e4671f38]))) (.leaf 0x2014ef26ed2a48f4879a3a39d00e6c72c)) (.fork
      (.fork (.leaf 0x4d55deaeeb) (.leaf 0x16c6ad0)) (.leaf 0x7743b79da882f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2513287) (.leaf
      (words [0x95243c9d4ce9a701, 0x776adb4d62689330, 0x64e6d13566852fe5, 0x31db9edc76d3aead,
      0xe]))) (.leaf 0x127e93a2e552c8734)) (.fork (.fork (.leaf 0x3446adb) (.leaf 0x717d5aa9bd))
      (.leaf 0x877))) (.fork (.fork (.fork (.leaf 0x4ebcf4e743) (.leaf 0x2da8bf65b12aa0f4e0c1))
      (.leaf 0x5b4ab74cfa)) (.fork (.fork (.leaf 0x5bde52f251) (.leaf 0x89c))
      (.leaf 0x45919fcc0253d29d92bc79d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10de869) (.leaf 0x2fd953ea8a4b4a1b90d08643d39e70ec072e)) (.leaf 0x71a69834ad))
      (.fork (.fork (.leaf 0x299d29e91d) (.leaf 0x52b55a27a7))
      (.leaf 0x2def593a6345fe244bdc5e92f2153e7a7))) (.fork (.fork (.fork (.leaf 0x3bdc182087)
      (.leaf
      (words [0x7333979c0cdb2084, 0xf487a33ce9e14e80, 0x9dd2b891d45da1b0, 0xfbab855b4ad153ea,
      0xf07743b89db0cb75, 0xbf12688e4001ff4f, 0xda49d17b8b8c59e2, 0x7ce5672328d940c9,
      0xe37f17b6a95cc9d]))) (.leaf 0x54025a0e700a3)) (.fork (.fork (.leaf 0x52bda0ecc1)
      (.leaf 0x1b3d5b1a6cd00875c)) (.leaf 0x9412b452d0738)))) (.fork (.fork (.fork (.fork
      (.leaf 0x225f12b) (.leaf 0x19f6c0756da5790ca79d)) (.leaf 0x16d2add52899f49b5)) (.fork (.fork
      (.leaf 0x52b55aaa8f) (.leaf 0xae52b4155085e)) (.leaf 0x34196c6ad143721910bc756))) (.fork
      (.fork (.fork (.leaf 0x44dcec272d) (.leaf 0x4e2d6c0adb4af9e9ce720a3))
      (.leaf 0x68e345da1e678af796c2adb)) (.fork (.fork (.leaf 0x52c650323b)
      (.leaf 0x9ad48ed52a95e)) (.leaf 0x12e2969))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15b6ad7) (.leaf
      (words [0x7963c29d40e8c701, 0x37a9b348ea2c10bc, 0xe9a4f4cfe6022d8d, 0x36ed4edcf5caadd4,
      0x1d83e]))) (.leaf 0x5452a014ec805)) (.fork (.fork (.leaf 0x2e9d51ea3f)
      (.leaf 0x9232aa5536a864b91e9cf3a761)) (.leaf 0x52ce8fb47366aad8d52a874))) (.fork (.fork
      (.fork (.leaf 0x14fe739) (.leaf 0x12388063d01e58e026e2))
      (.leaf 0x22f517068433f9942c9a64832194e495a)) (.fork (.fork (.leaf 0x52a62c3125)
      (.leaf 0x6db)) (.leaf 0x250516a5b125a12bc0a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29634ad) (.leaf 0x30017ecb61)) (.leaf 0xe34715320d27c826)) (.fork (.fork
      (.leaf 0x24e2b93) (.leaf 0x14c3a57d2a56c2aa954fa9052d096342f1d84eae703))
      (.leaf 0xda56d12dd96d3aed52a59f8bfc5682b3954686a))) (.fork (.fork (.fork (.leaf 0x2a6d0d6807)
      (.leaf 0xb615459e9ce8e728)) (.leaf 0x8014001ff8ffa)) (.fork (.leaf 0x531675f353)
      (.leaf 0xa56ce6a6a535068534056c6adb4b725b12d09583b09d5ce72728))))))

/-- A part of `db6_13`. -/
def db6_13_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef4778)
      (.leaf 0x5bc2dd36ddb6cd3129774b09d2c5d2014ef26833411a00c0254aa57d0f279d))
      (.leaf 0x575e98f473)) (.fork (.fork (.leaf 0x530517285f) (.leaf 0xae52b450dc756))
      (.leaf 0xae557010dc756))) (.fork (.fork (.fork (.leaf 0x1b56daa6d4b6a1b4e) (.leaf
      (words [0x89d41d20c0f1e72f, 0x4829b348ea2c514a, 0xb69594a7d538299d, 0x7db2857eeb88570a,
      0xd87153891b84dc06, 0xffa7a13cf1dd0e, 0x4651b28182f416a0, 0x8ed2f67b3af9cace, 0x38dfc65da])))
      (.leaf 0x30197bcbd4)) (.fork (.fork (.leaf 0x48dd97ecab)
      (.leaf 0x1c68e31ecf6de15d9add2d8d36a804)) (.leaf
      (words [0x75c3ab9d30e700c3, 0x47c9724af21cd0c0, 0x8f62d4b6156daa91, 0xa2572e72938b9234,
      0x1b4ad]))))) (.fork (.fork (.fork (.fork (.leaf 0xeea7743b99dc8ee2)
      (.leaf 0x2ba95c46833411804aeb56baa9153c87843721a8f46702)) (.leaf 0x226912a890328971495b))
      (.fork (.fork (.leaf 0x26eaa87) (.leaf 0x15d1ae4c4ba2511265b12b6d37a95e3d19e3ce5c6e3)) (.leaf
      (words [0x7573a49cc8e500a5, 0x4e096e4b425892b4, 0xe7572aa9554229d1, 0x4148fa45b1176852,
      0xcbaddce6a6a534e9, 0x15])))) (.fork (.fork (.fork (.leaf 0x2002741)
      (.leaf 0x135c92244b10dc86c)) (.leaf 0xb743355548874)) (.fork (.fork (.leaf 0x71a62f3165)
      (.leaf 0x2ddb5c1a6252ee9612798ba3349774ad154aa578eb6756)) (.leaf 0x26a2cb75cfaa410c0748)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x14eea75) (.leaf 0x36a4c075fd27491747a2))
      (.leaf 0x760f6a7b49)) (.fork (.fork (.leaf 0x29429b5)
      (.leaf 0x38db5df9d7ce6a6d09723d39d84e540a2)) (.leaf 0xae9d2f64a12395caad8d2d2879))) (.fork
      (.fork (.fork (.leaf 0x1ff4dca6db) (.leaf 0x15c6ae24d7a6b93564b721a90d075c3a91d20e64728))
      (.leaf 0x34199f8bdc5e92f216c2702)) (.fork (.fork (.leaf 0x5b9e0af01b)
      (.leaf 0x1b3fae352815a2aa954d2a54f46760)) (.leaf 0x15acacc520a4751767fd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x270f385) (.leaf
      (words [0xbf8458a1e0e9a73f, 0x294fec76a342980c, 0xd5a4a117c8b44552, 0x6351ce75f3959ae4,
      0x6de30db8ab955c2a, 0x1c]))) (.leaf 0x642b200bd3)) (.fork (.fork (.leaf 0x3b1d6feb75)
      (.leaf 0x15d9ae4d6fa97b38c93c459d990bb05b12a7d514a3e42f1d5ce000c3))
      (.leaf 0x2bb35c7ae0cd726ad27892248fa2591266802d892e68754352190ec274c))) (.fork (.fork (.fork
      (.leaf 0x5bc4f4275b) (.leaf 0x5b0aa2d2d89694b11e9cf380a4)) (.leaf 0xb765752978bfc)) (.fork
      (.leaf 0x718e50b283) (.leaf 0x9cd49fda14cfe67d2d895b6969)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x11748b8) (.leaf 0x572eb7724491f342959aa9b52025a4f4e79d))
      (.leaf 0x6d46bb35bb)) (.fork (.fork (.leaf 0x3cad366945) (.leaf 0x2506bf84e4a6d52e67a7))
      (.leaf 0xb785b76b274af669ad8d5b4ad843a21c90c075d))) (.fork (.fork (.fork (.leaf 0x246a0a5)
      (.leaf 0x19d2c065e8af195b6ad153d25a511a7a7)) (.leaf 0x79c3a61cb81800a2)) (.fork (.fork
      (.leaf 0x38ced05) (.leaf 0xd9fd2be94f27f5b1ab452d074d)) (.leaf 0x2db16d644ea1d4eb66db))))
      (.fork (.fork (.fork (.fork (.leaf 0x2477239) (.leaf 0x34019f4700))
      (.leaf 0x1a3ec9360395d27a6)) (.fork (.fork (.leaf 0x2d8eaa3)
      (.leaf 0x2dbb5d96692ee953e9734af21ad0bc761)) (.leaf 0x9d034219fccb564d324150c96e))) (.fork
      (.fork (.fork (.leaf 0x4a1cf2e733) (.leaf 0x45d57f8aa9545a57cf4e743))
      (.leaf 0x16d8ae052a1a009ac4d126612e09664ae254929093e)) (.fork (.fork (.leaf 0x574e517245)
      (.leaf 0x805)) (.leaf 0x1804b6355421c8eae74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x17bebdb) (.leaf 0x1d83da9ed2eb9d5ccadc30095d6ad15522a7d48086e4351e8cf3a750))
      (.leaf 0x26b1240894332176086f)) (.fork (.fork (.leaf 0x44b553ea75) (.leaf 0x298e7a7))
      (.leaf 0x577a98d4bc9b4ca5980cbf65ee2f49790a9f))) (.fork (.fork (.fork (.leaf 0x1b6e72b)
      (.leaf 0x26a935288ab2d5752b63)) (.leaf 0x3fe9fe083b)) (.fork (.fork (.leaf 0x57262d312d)
      (.leaf 0x13a49c84e39a00ad754226cd2e49644b1257923a7a33a11d00e706e3))
      (.leaf 0x928491a47895f)))) (.fork (.fork (.fork (.fork (.leaf 0x2ba75cf)
      (.leaf 0x4a1d6c6a8453b29c92de79d)) (.leaf 0x13ae9d232dd514972)) (.fork (.fork
      (.leaf 0x2b72bb3) (.leaf 0x5ddae9d53e85e))
      (.leaf 0xae256ea51127e93e491a48923e8b82fe17ecb624b225890d00c3))) (.fork (.fork (.fork
      (.leaf 0x1ff6839) (.leaf 0x4e7d6c27a7)) (.leaf 0xda66d2b691b44)) (.fork (.leaf 0x5b86733367)
      (.leaf 0x17eca9f43a2194ec0746))))))

/-- A part of `db6_13`. -/
def db6_13_36 : Bank ℕ :=
  .fork db6_13_34 db6_13_35

/-- A part of `db6_13`. -/
def db6_13_37 : Bank ℕ :=
  .fork db6_13_33 db6_13_36

/-- A part of `db6_13`. -/
def db6_13_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe04700)
      (.leaf 0x6d536953666832a7d52a9703d39e74eae74d)) (.leaf 0x68be73f381)) (.fork (.fork
      (.leaf 0x246a865) (.leaf 0x16c27a7)) (.leaf 0xd0754fa1e10bc760))) (.fork (.fork (.fork
      (.leaf 0x2dc76e1) (.leaf 0x14a6a502b555a2a9254822750c2746)) (.leaf 0x1920c8b339d33c886))
      (.fork (.fork (.leaf 0x368abf7) (.leaf 0x36a4cfb568a2951386d9))
      (.leaf 0x49e64752345fb2e556c496443c21c90d48644301d84ea274c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1944ca0) (.leaf 0x38db6e356daa950f28723ce9d5ce9a702)) (.leaf 0x139a94145a9a148a5))
      (.fork (.fork (.leaf 0x48ed52aa7f) (.leaf 0x52b90bc0c3)) (.leaf 0x51f68e6d0b5caad8d0f2860)))
      (.fork (.fork (.fork (.leaf 0x1d9e72f) (.leaf 0x60295b6ad1)) (.leaf 0xb6956e99f49b5)) (.fork
      (.fork (.leaf 0x5b862d3137)
      (.leaf 0x7196dbb5c9aded2ca9613a489434015d6a9848ea2750f07a33c79d44e9a6e3))
      (.leaf 0xd0b5b1aa7d52a75c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12de96d) (.leaf
      (words [0x7963c29d18e046e5, 0x17289b4342178f34, 0x117f4bf84d9a475, 0x36ed4eb9ed0a67e3,
      0x1d83e]))) (.leaf 0x71bebbf5cb)) (.fork (.fork (.leaf 0x48b52da963)
      (.leaf 0x531e95b29794148ea468a8f43721a50c07a7))
      (.leaf 0x5bdeb754bd9b4c9462fd1395b1aa7d480864))) (.fork (.fork (.fork (.leaf 0x28e20c1)
      (.leaf 0x13a494645f9508a3e4b42578f3a72f)) (.leaf 0xa6252c29394929a94029de40a4)) (.fork (.fork
      (.leaf 0x45a5e72ed7) (.leaf 0x6d496c6a95)) (.leaf 0x153ca8a54029d90c4807)))) (.fork (.fork
      (.fork (.fork (.leaf 0x24ff27d) (.leaf 0x116b67f30095b6ad054f2a512bc79d))
      (.leaf 0x116a8b02e252bc72e)) (.fork (.fork (.leaf 0x320ead1)
      (.leaf 0x57617eea9e54e2a61482868)) (.leaf 0xaec9e98ea2749))) (.fork (.fork (.fork
      (.leaf 0x4e34f0a73f) (.leaf 0x577abb95d6ae7b00548286a)) (.leaf 0x66aaeed74eb61)) (.fork
      (.fork (.leaf 0x5ba651324d) (.leaf 0xcfa)) (.leaf 0xb7bdb8e734cad5b1ab6d0f2757)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x43221890c085e) (.leaf 0x1a00a9f4b4a1b90d0760))
      (.leaf 0x6d5e98b4a7)) (.fork (.fork (.leaf 0x717d15e8a5) (.leaf 0x6032b44f4e747))
      (.leaf 0x52b97eca9f43c21d10bc760))) (.fork (.fork (.fork (.leaf 0xe1b)
      (.leaf 0x36a9b4bae64e3a4ed17c8b8c5a22bf1548a5449a08cfec7973b515a20c2))
      (.leaf 0x6492529064085)) (.fork (.fork (.leaf 0x51c5992cbf)
      (.leaf 0x6cf6bab12c8944499a16b634b41d80ea60a4)) (.leaf 0x20c105664e299929c836)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1124891448223d11c) (.leaf 0x19f6ad648e9ff0f466e5))
      (.leaf 0x26c935a9a832d973c973)) (.fork (.fork (.leaf 0x291aa8f)
      (.leaf 0x71a6dcf5caa5ed2c96c6ad054829012e691f432a014f420a5))
      (.leaf 0x1c6daef301972ab6354fa5a50f2748))) (.fork (.fork (.fork (.leaf 0x448ce9a72d) (.leaf
      (words [0x7a73c69cb8e566db, 0x51696f4afa29500e, 0x43580cb6056dab31, 0xd14e2e6cd17f8b8c,
      0xe36dbbadb53a99]))) (.leaf 0x6d53694cfd)) (.fork (.fork (.leaf 0x529e4f323b) (.leaf 0x15c7))
      (.leaf 0x2b92d015b12190f3a74d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5682b39598aca)
      (.leaf 0x71b78c33ae94333f96c0a7a4dea5b12c479d)) (.leaf 0x4b625892b07fb)) (.fork (.fork
      (.leaf 0x2ddd4bea41) (.leaf 0x9d74d526a4cc06032ea1522a7252025a10be72f))
      (.leaf 0x2b954b29b4ca4250d27d91e2e556c6ad6568a5a50f274d))) (.fork (.fork (.fork
      (.leaf 0x26fcf1e6e5) (.leaf 0xc0756dab454ee0a5)) (.leaf 0x38bdb466022fe57b8bd25e4271915c796))
      (.fork (.fork (.leaf 0x4ea62f3115) (.leaf 0x54c2a550dc6d8)) (.leaf 0x129253da5a12c87a7))))
      (.fork (.fork (.fork (.fork (.leaf 0x148aa44521a909482)
      (.leaf 0x71b78c95ca9d44e2a50d27e92834295b6a804b9a5692b28783ce1d34e8473e))
      (.leaf 0x1e98f38703)) (.fork (.fork (.leaf 0x48dd74eb93)
      (.leaf 0xa56d2a64f2ba75b1aa4550c9644b125790bc701))
      (.leaf 0x1b49ae5d6ee7172928b54571a14cfc5b12b4159ca704af226d0de728))) (.fork (.fork (.fork
      (.leaf 0x27251627fd) (.leaf 0x1bbcb6241d20c104c7a73ce9d84eae747))
      (.leaf 0x26d32828b5342953ea95)) (.fork (.leaf 0x52ce733353) (.leaf 0x16e39cd2d895b6757))))))

/-- A part of `db6_13`. -/
def db6_13_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeba75b)
      (.leaf 0x531296149ca494029de4c0253b25a12bc79d)) (.leaf 0x5706943473)) (.fork (.fork
      (.leaf 0x274e8b9) (.leaf 0x154aa9f43ca1a0f4e757)) (.leaf 0x16f7a6352f22febdc5e92f2153e7a7)))
      (.fork (.fork (.fork (.leaf 0x346ba31) (.leaf 0x12818003fb114a837))
      (.leaf 0x9d14e3a6f53709ae4d49dd0dd0)) (.fork (.fork (.leaf 0x44cd9a6ca1)
      (.leaf 0x6852d8d52074d)) (.leaf 0x139a9c82b6d2e4742)))) (.fork (.fork (.fork (.fork
      (.leaf 0xe227103879c38e1a) (.leaf 0x5b89a0ebfa56dab39594aa44b825992b891d4352194e8e702))
      (.leaf 0xaa454d2a4148091f)) (.fork (.fork (.leaf 0x4d5552aa8b)
      (.leaf 0x2b955c75682aa10e485e)) (.leaf 0x9d7ce7a6d0cb75b02a7d52a7a7))) (.fork (.fork (.fork
      (.leaf 0x1fda72f) (.leaf 0x116b56829012be7a7)) (.leaf 0x20bcc9b)) (.fork (.fork
      (.leaf 0x6d5e2ff161) (.leaf 0x6d4b691b3db78db62daccfb56bab290ea6e5))
      (.leaf 0x15d94349e98f48751))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14a8a52)
      (.leaf 0x49fa4e8c045fd2e552c8734)) (.leaf 0x6416fdb7d9)) (.fork (.fork (.leaf 0x4e3536a96f)
      (.leaf 0xaddc9ce48c86f)) (.leaf 0x56564a12465caad8d2d2879))) (.fork (.fork (.fork
      (.leaf 0x32460e1) (.leaf 0x685301d5b6ad154529dd2d20a3))
      (.leaf 0x26c935a9a832d973c9ac4d126612e69664ae254929093e)) (.fork (.fork (.leaf 0x4e560a2ffb)
      (.leaf 0x54aa1e4eb4756)) (.leaf 0x1c69acab4219fccc15b1aa7cea4750)))) (.fork (.fork (.fork
      (.fork (.leaf 0x13689b34d926c5360) (.leaf 0x2b6d0f2756)) (.leaf 0x16deb6a2ef50e875c)) (.fork
      (.fork (.leaf 0x335577ab63) (.leaf 0x93f44da258cd55deaa8d5009684ad25610bc761))
      (.leaf 0x6d2ebb75c7ae0cda250924491f45d22c0d005fe2d89532a95545a9c12d2728))) (.fork (.fork
      (.fork (.leaf 0x576cf46753) (.leaf
      (words [0x7a73ce1d20e5e6d9, 0x2d295948ea18100a, 0xb45520a8053da9dd, 0xbec5ca24111c5b0a,
      0xd6ae752b25272798, 0x369b5]))) (.leaf 0x892aa552bc74d)) (.fork (.leaf 0x6d5652b279)
      (.leaf 0xb6e4e6a4fd2505b12b6d2d28794341d5ce9872b)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x112e891) (.leaf 0x51f56c6acd54d2a410e8860)) (.leaf 0x6d16ba35bb)) (.fork
      (.fork (.leaf 0x36c52a293d) (.leaf 0x38cb6eab6b2aa52d28653d39d84eac734))
      (.leaf 0xb7bd31a2febdc5e92f2153e7a7))) (.fork (.fork (.fork (.leaf 0x228e0df) (.leaf
      (words [0x8304131cf0e66703, 0x33c96f4b4a219074, 0xfe97a2bc6545a9ed, 0xb6450e27cd05673a,
      0x6293049722f71748, 0x3f39a9c04a5e4c92, 0x6701d804bfe4eba7, 0x1c6dc90e4])))
      (.leaf 0xd0656b26f914c78e)) (.fork (.fork (.leaf 0x368acfd) (.leaf 0xda92d8d366804))
      (.leaf 0x36a5b4b67da6d0dc66db)))) (.fork (.fork (.fork (.fork (.leaf 0x22f7179)
      (.leaf 0x36896e9b6ad77a98cd005fea1b90c8757)) (.leaf 0x13849bd4dc150a740)) (.fork (.fork
      (.leaf 0x57455c2a9b) (.leaf 0x2dbb5baadc52bd9a4bba5d4aa7d2bc86b42f1e8cec2703))
      (.leaf 0x117a8b834219fcca364d32414e495a))) (.fork (.fork (.fork (.leaf 0x497cede733)
      (.leaf 0x2b8f4af)) (.leaf 0xb715b610f0760)) (.fork (.fork (.leaf 0x57164fb241) (.leaf 0x86e))
      (.leaf 0x2dcf5cf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x17a2bcf)
      (.leaf 0x3b07b4bd9fd281a0cc0256bab45548a9552021a10c879d)) (.leaf 0x26b52428953329764869))
      (.fork (.fork (.leaf 0x442d4f6a71) (.leaf 0x22fcbb1543a9dcf4e761))
      (.leaf 0x5b8e6d328289b44c9a14ca25c52a94e54728))) (.fork (.fork (.fork (.leaf 0x334ceb6701)
      (.leaf 0x245eb63543a590e680a3)) (.leaf 0x3fe9dc4741)) (.fork (.fork (.leaf 0x56fe2c312d)
      (.leaf 0x760500e7fd)) (.leaf 0x6d4b691b3f67da6d51366d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b8f5c5) (.leaf 0x138b93a2d895b6ad04b4258ce68733)) (.leaf 0x129094332b54f4962))
      (.fork (.fork (.leaf 0x52457a2ba9) (.leaf 0x10bc761))
      (.leaf 0x3695b44aec52a64f123488e33f99f4b625672a550ea86a4342180f3a761))) (.fork (.fork (.fork
      (.leaf 0x1dbe833) (.leaf 0x9d7ce7e6b93566032fd96c4aa354f21e100a7a7)) (.leaf 0xa6353129854c0))
      (.fork (.leaf 0x577e75f35f)
      (.leaf 0x2b815ba9c8cda26a93528bf2d8555297243c21cd0dc8683ce9d30e8e743))))))

/-- A part of `db6_13`. -/
def db6_13_40 : Bank ℕ :=
  .fork db6_13_38 db6_13_39

/-- A part of `db6_13`. -/
def db6_13_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe8673d)
      (.leaf 0x15caa594d99a14d055b0ab41546a414b41e9cf3a703)) (.leaf 0x718e747399)) (.fork (.fork
      (.leaf 0x250a8b1) (.leaf 0xb7bd772ba517e669b0195b6a9f43c9e9ceae0c1))
      (.leaf 0xb71d71e6c516a8b244e225912889344899a4bba54fa1d4eb672e))) (.fork (.fork (.fork
      (.leaf 0x300b801) (.leaf 0x94349fa4f117e8b0ab695a2969)) (.leaf 0x36a1b46680ab2936489a))
      (.fork (.fork (.leaf 0x3b25932c8f) (.leaf 0x1593a542d8d5b6a95))
      (.leaf 0x127e56da57ce7c733)))) (.fork (.fork (.fork (.fork (.leaf 0x19fecfd) (.leaf
      (words [0x75d3ab9d34e046e5, 0xf28724322180f32, 0xb8559aaa8551271d, 0x7f33f1806bf8574a,
      0xcaa604e9a2fcd0a6, 0xe36dbdedcf5]))) (.leaf 0x75a3a81d18e006e3)) (.fork (.fork
      (.leaf 0x24cea7d) (.leaf 0x274b1744af21910bc74d)) (.leaf 0x24a31395682aa55280c0))) (.fork
      (.fork (.fork (.leaf 0x1dee753) (.leaf 0x55421e0f4e79d)) (.leaf 0x9c62e7d2dc73e)) (.fork
      (.fork (.leaf 0x60262f713b) (.leaf 0x16e9b6ad2c952a757))
      (.leaf 0x6d2b6896d4aead706972cfc))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x134a9a3)
      (.leaf 0x4a0a4f0c045fd2e4d2d0738)) (.leaf 0x717edcf6dd)) (.fork (.fork (.leaf 0x49d536a965)
      (.leaf 0x4372178f4e761)) (.leaf 0x16dcacaca5e51328293f494172ab6354a2a2d2d2879))) (.fork
      (.fork (.fork (.leaf 0x2b9a0c3) (.leaf 0x19195e8ab6d5a2968))
      (.leaf 0x1dccedc76932396ec89444522010ec86c43120e9066826)) (.fork (.fork (.leaf 0x6d45e92f2b)
      (.leaf 0xb60)) (.leaf 0x135091c4481980ba844a222910086c42fa0e9060826)))) (.fork (.fork (.fork
      (.fork (.leaf 0x252f291)
      (.leaf 0x718f695b44b71d7567352868b53429808bfc5b1ab6d53e8a743ca1a4f4e79d))
      (.leaf 0x14aca512e9d0bc746)) (.fork (.fork (.leaf 0x71855c2ad7)
      (.leaf 0xb6ed71e6c52868b545a2256cd25dd2a8d2c485e))
      (.leaf 0x2dbb6ccb6157066d135c928493e2c0d006692ee92e49684399e74ec20a4))) (.fork (.fork (.fork
      (.leaf 0x52e4f32749) (.leaf 0x2e4d6c2a8453925b12b4729)) (.leaf 0x21c90d085e)) (.fork (.fork
      (.leaf 0x6cf64fb273) (.leaf 0x6e5)) (.leaf 0x16e39d7ce6a2d6b6356da1e4f4e757)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ee875) (.leaf 0xbf654fa5a50dc8684321e9cec072e))
      (.leaf 0x5b66b73593)) (.fork (.fork (.leaf 0x2b3536a91f) (.leaf 0x660a178f4e79d))
      (.leaf 0x2b7f16a89b44892b272e))) (.fork (.fork (.fork (.leaf 0x1fea0a5)
      (.leaf 0xc07dfe180ead1)) (.leaf 0x1994bb254d21a8ea40c1)) (.fork (.fork (.leaf 0x571da0eccb)
      (.leaf 0x8b22d8d2b07a1)) (.leaf 0x36ab3af9c8342d7f4bdc5e92d8d2e496f4021ff0e8073c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x11428a044fa27913a)
      (.leaf 0x6d56db35dfadeceba6d112c89330190f07613a89cf0e72700)) (.leaf 0x16e2ae552c9a149bf))
      (.fork (.fork (.leaf 0x2b36a9f) (.leaf
      (words [0x95e439a194ec2747, 0x9a4bba5682a51520, 0x2be8e735a9ab3415, 0xa6dbaadad5cba5ed,
      0xd]))) (.leaf 0xb955b1a5a50f27a7))) (.fork (.fork (.fork (.leaf 0x45d4f3a72f) (.leaf
      (words [0x7a73ce9cf0e68701, 0x5aaa8b540a5b12c8, 0xba1ba0d0b5fcad8d, 0x3fc9e24e122d8bab,
      0x4b9d74e6a52728c9, 0x38dfb]))) (.leaf 0x63e6fc2cf1)) (.fork (.fork (.leaf 0x52ee51b23b)
      (.leaf 0x571552a968)) (.leaf 0x16e39cd2a2d2d89693ad9d5ce9a743))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x16ecb74) (.leaf 0xe36ed4eb9ccfe4dea6cd23a8b9458226ce046d9))
      (.leaf 0xee876f3b5192082f)) (.fork (.fork (.leaf 0x1a12adb)
      (.leaf 0x9232aa5536a8653925c8f4e761)) (.leaf 0x13a46512e294f8a725202588f4e72a))) (.fork
      (.fork (.fork (.leaf 0x154e761) (.leaf 0xb6256dab454ee972))
      (.leaf 0x275139e68433f996ec9a648321950896c)) (.fork (.fork (.leaf 0x52ee2e7123) (.leaf
      (words [0x91d43c1e8ce9a6e3, 0x5b6acd54c2a1937a, 0xe6e50927a682b3f1, 0xa55b8e9634a59d24,
      0xd]))) (.leaf 0x71b38cd39b94b45e62cac06)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14c6a62530a9814be) (.leaf 0x38d9c6694345a9a14b8b5b1a5c92c47a1))
      (.leaf 0x1e90f3e649a97128882c)) (.fork (.fork (.leaf 0x4a3d802b95)
      (.leaf 0x14a95b1a5a10bc761)) (.leaf 0x6d262e516c8b32568f3a72f))) (.fork (.fork (.fork
      (.leaf 0x2b85162807) (.leaf 0x15d4946aff1516a7751f21b90c87a7)) (.leaf 0x8a1450227d13a))
      (.fork (.leaf 0x56fe72335d) (.leaf 0x38cd6e3ae2b01d6c6aa854821e10c0757))))))

/-- A part of `db6_13`. -/
def db6_13_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a79b) (.leaf 0xb782aa50e8872))
      (.leaf 0x5bbe98f47d)) (.fork (.fork (.leaf 0x573d15e869) (.leaf 0x2b8ec065689e9ceac74d))
      (.leaf 0x5bdeb274bd8bfc4897ecb6154fa1910be7a7))) (.fork (.fork (.fork (.leaf 0x38c7c61)
      (.leaf 0x48bd95ab61)) (.leaf 0x1b54d0f641adad5be9c749da08cf2e)) (.fork (.fork
      (.leaf 0x49f5a0acab) (.leaf 0xda8d7616c675d)) (.leaf 0x271927c93925892b072e)))) (.fork (.fork
      (.fork (.fork (.leaf 0xfee7f63fa9fd0fe6) (.leaf 0x71beb8cd066032d8d5aead143c219100e78f))
      (.leaf 0x9274912474963)) (.fork (.fork (.leaf 0x4e3559aa87)
      (.leaf 0xda6db8e9874bda57ce922e8b615682194eae747)) (.leaf 0x12735caab6d2d0964))) (.fork
      (.fork (.fork (.leaf 0x203275b) (.leaf 0xec0f1a675f367682300d6c6adf4371e9cf2e6db))
      (.leaf 0x1b50680ab2936489a)) (.fork (.fork (.leaf 0x4d8e49722d)
      (.leaf 0x36976eda6252ee9611366803349774ad154aa578eb6756)) (.leaf 0x15c9682aff0ec274d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1516a87) (.leaf 0x2f517a0bce))
      (.leaf 0x8073bd9bbc755)) (.fork (.fork (.leaf 0x2bae9d3) (.leaf 0xaec56556c0868))
      (.leaf 0x12736022fe97b8bd25e42e552c8734))) (.fork (.fork (.fork (.leaf 0x2274f0a6db)
      (.leaf 0xae54e6da14adb568a9dce5e702)) (.leaf 0x24fd2746022fe97b8bd25e42e552c8734)) (.fork
      (.fork (.leaf 0x48be22f10d) (.leaf 0xad15522a550dc6e3)) (.leaf 0x3b02ad656629053927fd))))
      (.fork (.fork (.fork (.fork (.leaf 0x139a9cc4e5a729392) (.leaf 0x25cd2b4958))
      (.leaf 0x38c1b485fca721160798)) (.fork (.fork (.leaf 0x442d726b89)
      (.leaf 0x9464a2a508b6056a2b4550c969)) (.leaf 0x717e74538c9c52724f3a743))) (.fork (.fork
      (.fork (.leaf 0x63e4ef276f) (.leaf
      (words [0x8623ce1d0ce66728, 0x5009644aca2290d8, 0x7016c2ad054f2a2d, 0x59ca4a5072759293,
      0xa]))) (.leaf 0xa3ed1cd762ba9)) (.fork (.leaf 0x71b652f281)
      (.leaf 0x5b8e7352515b12b6d2d0761)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12aa94f) (.leaf 0x572eb7739a93a491248523e68533f19f4acd4b7a5792b891d))
      (.leaf 0x717eb9f5c5)) (.fork (.fork (.leaf 0x223a95b) (.leaf 0x33050bc7a7))
      (.leaf 0x129094334219fcc9a64832194f4962))) (.fork (.fork (.fork (.leaf 0x24f60a3)
      (.leaf 0x180ebd156dab452d27a7)) (.leaf 0xad054f2a514ec0a2)) (.fork (.fork
      (.leaf 0x45edc66dbb) (.leaf 0x1b3faedad8d52a805)) (.leaf 0xb7a5bc2da8c035511e9cec275a))))
      (.fork (.fork (.fork (.fork (.leaf 0x248f243) (.leaf 0x30194809724b41e74e86739))
      (.leaf 0xad6566290523c806)) (.fork (.fork (.leaf 0x5b6d5b6aa5) (.leaf 0x15d954fa1ad0bc757))
      (.leaf 0x1922c8c34219fcce964d3241340888))) (.fork (.fork (.fork (.leaf 0x4d44e9273f)
      (.leaf 0xa8b4afa1e4f4e79d)) (.leaf 0x434a1910c07fd)) (.fork (.fork (.leaf 0x577e52b245)
      (.leaf 0x91f)) (.leaf 0xaec57396c6aa543921a10c075d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x6033011804c00) (.leaf 0x2bb6d0668033f9804adf56a22e515e8643d19e0ce046d9))
      (.leaf 0x26c924c89a3351778879)) (.fork (.fork (.leaf 0x228aa71) (.leaf 0x38d87a7))
      (.leaf 0x16d5a54ce29a14cc95caad8d5a0a904b221e50d6734))) (.fork (.fork (.fork
      (.leaf 0x1baa747) (.leaf 0x12835fe2b6d5a295e)) (.leaf 0x9c549c99f489d)) (.fork (.fork
      (.leaf 0x57462db12f) (.leaf 0xb6cd2c294ed0054f2a612e674d))
      (.leaf 0x5b8edab39a94b4a09a14d074af9e74eb6701)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2bbb5d9) (.leaf 0x16e8b6e5b62b814b8685ad8d0ca748)) (.leaf 0x15daae8332553486a))
      (.fork (.fork (.leaf 0x2db6bbd) (.leaf 0x5d4aa7d2bc85e))
      (.leaf 0x38db5cb9c64d6a52d16a68530056c4adb54caa050de749))) (.fork (.fork (.fork
      (.leaf 0x223a865) (.leaf 0xbfd5b0a1e50d67a7)) (.leaf 0x5bc22f517889c2a7d52a8794342180e9a72e))
      (.fork (.leaf 0x5bd675b367)
      (.leaf 0x4e516c2a84520a6b13449984b9a5992b89524a424f8f3874c3a49cf0e060c0))))))

/-- A part of `db6_13`. -/
def db6_13_43 : Bank ℕ :=
  .fork db6_13_41 db6_13_42

/-- A part of `db6_13`. -/
def db6_13_44 : Bank ℕ :=
  .fork db6_13_40 db6_13_43

/-- A part of `db6_13`. -/
def db6_13_45 : Bank ℕ :=
  .fork db6_13_37 db6_13_44

/-- A part of `db6_13`. -/
def db6_13_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdb46d8)
      (.leaf 0xa5e2a9553e8744341e74ec074c)) (.leaf 0x646674b375)) (.fork (.fork (.leaf 0x22da8af)
      (.leaf 0xb6143c21c8f4e756)) (.leaf 0x16f08bd45e2270c045ee2f49790a9f54aa178ec072e))) (.fork
      (.fork (.fork (.leaf 0x16e2b705b7adb96da) (.leaf 0x1b5593f49e24e92728bf2b692d20a5))
      (.leaf 0x180ac00337532c87e)) (.fork (.fork (.leaf 0x649d80ebd5) (.leaf 0x2a7d2d085e))
      (.leaf 0x65ab2ad72ab61)))) (.fork (.fork (.fork (.fork (.leaf 0x1926c91)
      (.leaf 0x5b9e9794a4a39b3f19f4acd52021910be8073d39e74e986d9)) (.leaf 0x138c93a45719f889d))
      (.fork (.fork (.leaf 0x48b550aa7b) (.leaf 0x797)) (.leaf 0x13a865baa19508973))) (.fork (.fork
      (.fork (.leaf 0x1c5679d) (.leaf 0xc05600132c87e)) (.leaf 0x135a9a832d973c973)) (.fork (.fork
      (.leaf 0x5b662bf137) (.leaf 0x1c6fb6ed726b7b4b09d244a1a00aeb54c247513a8783d19d34dc60a4))
      (.leaf 0x8ba45a9a0ac025fe2a2d2d079d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12ce965)
      (.leaf 0xe36d75ab9f5cbaddce9a736b6356dab44f4e701)) (.leaf 0x71b6bbf5c9)) (.fork (.fork
      (.leaf 0x459d37e95b) (.leaf 0x4a09552a9e54a2a2cf4e761)) (.leaf 0xb73ca1e4a0879))) (.fork
      (.fork (.fork (.leaf 0x1389) (.leaf 0x1921c7cc5119e6bf856dab452e688b))
      (.leaf 0x129494049b24c524e7fb3b781840a5)) (.fork (.fork (.leaf 0x4135e6aec7)
      (.leaf 0x1b52a542d8d52a89c)) (.leaf 0x4da26cd362)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24f3273) (.leaf 0x369b6eab70db5ad856b89463c19bdcbfc56da5a52bc79d))
      (.leaf 0x104c8212e0529c836)) (.fork (.fork (.leaf 0x2ffaae1) (.leaf 0x4b9a1ad0bc761))
      (.leaf 0x5caad8d0f274d))) (.fork (.fork (.fork (.leaf 0x4dd4ede73f)
      (.leaf 0x5b9eba279c3cd1d4ce8c700)) (.leaf 0x5b899a4bba568aaa50f0872)) (.fork (.fork
      (.leaf 0x5b86503251) (.leaf 0xd01)) (.leaf 0x32b5946b63)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x105e82d)
      (.leaf 0xb785b76ba9593a6352bd774ada54fa1d10e48644301e70ec0756)) (.leaf 0x6d569874a1)) (.fork
      (.fork (.leaf 0x6d1515e89d) (.leaf 0xda5573d5a27a7)) (.leaf 0xb6a56f2948cfc))) (.fork (.fork
      (.fork (.leaf 0xdcb) (.leaf 0xdaa4e3a4ed17c8b4457e2a914a8233cb9a00ad14ae21e10c872f))
      (.leaf 0x16c4702)) (.fork (.fork (.leaf 0x4e359facb7)
      (.leaf 0x575625912889334196c6ad5568aa8d536a954dfa5a12be91d3d09e34ea674d)) (.leaf 0x1361))))
      (.fork (.fork (.fork (.fork (.leaf 0x1066832418a0c105e) (.leaf 0x56dab450f0760))
      (.leaf 0x26c53589a732d173896f)) (.fork (.fork (.leaf 0x2906a8f)
      (.leaf 0xa61d2f674929394333f950ca404b125790ca805)) (.leaf 0x71b580cb955b1a1e4f38749))) (.fork
      (.fork (.fork (.leaf 0x4434e6a72b)
      (.leaf 0x71b6db54c69cd45fd80cb6056dab312be8794039e9ce5c72b)) (.leaf 0x15b4ad0)) (.fork (.fork
      (.leaf 0x51ee497237) (.leaf 0x6d5eddb6ddb6cd72e9894bba5845d22b913267d2a54eb6756))
      (.leaf 0x16ed9d24a4a4991745fe2eed6c496443c9e8ce58728))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5542a99548aa2) (.leaf 0x6d2d6c4acc4e41e98f306e2)) (.leaf 0x3a11ce0e5c6d9)) (.fork
      (.fork (.leaf 0x71a53a29bd) (.leaf 0x4a0d2d07a73ce1d84eac74d))
      (.leaf 0xae552ca6d32825caad8d4ee969))) (.fork (.fork (.fork (.leaf 0x25bce7e6e5)
      (.leaf 0x94433e9516a7c5392590e7c73c)) (.leaf 0x2dc56d86022fe97b8bd25e42ef50f0760)) (.fork
      (.fork (.leaf 0x4d8e267115) (.leaf 0x16d8adeab29536a95))
      (.leaf 0xda56d1274928c9454a1a5092758b52ff12bc79d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x275f3a9) (.leaf 0x27493a29c5c9f24a0bf85fb2b6d50095a4ac9e9ceac74d))
      (.leaf 0xe376d5980e7a6)) (.fork (.fork (.leaf 0x45e5802b89)
      (.leaf 0x52a64f0b635542a452d095f42f1d84e92701))
      (.leaf 0x6d2b6896ecaecd2a5a0acfc67d2fdd544a8e51f21c90d475a))) (.fork (.fork (.fork
      (.leaf 0x26d513a7fd) (.leaf 0xa39c9e64752345b0ab454f686e4349e9cf3a735))
      (.leaf 0x49f249acac5ca2a94eba732)) (.fork (.leaf 0x529e71f355)
      (.leaf 0x3695b449d24a2a51328493ac5a97f895e))))))

/-- A part of `db6_13`. -/
def db6_13_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeae751) (.leaf 0x16e654faa550e80c1))
      (.leaf 0x564e8f7471)) (.fork (.fork (.leaf 0x26ea88d) (.leaf 0x56da1e4f4e757))
      (.leaf 0xa57d2a62bd15c89144712b472a))) (.fork (.fork (.fork (.leaf 0x324f921)
      (.leaf 0x1b4b9cace4650305a82b410a000ffa7f622c513a839)) (.leaf 0xad054f2a51500a76)) (.fork
      (.fork (.leaf 0x445596aca1) (.leaf 0x4e89fecdc66db)) (.leaf
      (words [0x7573a61ce0e060c0, 0x4829724af21ad0ca, 0x4156c2adb54f2a3d, 0x25491a47b16a892b,
      0xe2a52d1ce72924e9, 0x6d2b6896]))))) (.fork (.fork (.fork (.fork (.leaf 0xdc86e33711b84dc0)
      (.leaf 0x15cbade2b6d0dc86a)) (.leaf 0xaa254c2a3947c91d)) (.fork (.fork (.leaf 0x4a4d5d6a7d)
      (.leaf 0x572ab8eb625682aa10e485e)) (.leaf 0x2dc75ba6852eed72ab63552aa7d52a879))) (.fork
      (.fork (.fork (.leaf 0x1e8e7a3) (.leaf 0x2ba15ca8b5ab41530a404afa1bcf4e752))
      (.leaf 0x1b52601a7491747a2)) (.fork (.fork (.leaf 0x6d4e2f715d)
      (.leaf 0x15d5a57d2919f6ad454a9d6ceac753)) (.leaf 0x38cb6eca5e2ff153e86a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13929c7) (.leaf 0xcfe45c22b90087fa)) (.leaf 0x71bedef6e3))
      (.fork (.fork (.leaf 0x26d2971) (.leaf 0x13689af4d512e4970))
      (.leaf 0x2bb95d2ae456fab695aaad04d6e48d01477e37910d60c1))) (.fork (.fork (.fork
      (.leaf 0x31f60e1) (.leaf 0x4e6e4ff279603ab6d5a20a3))
      (.leaf 0x249924291c32b17289ac4d126612e09634ae254929093e)) (.fork (.fork (.leaf 0x4a0e0a2ff7)
      (.leaf 0x1d81da9db9e9814a8a502b4551c7a1))
      (.leaf 0xee676e3b4991cb7644a222910086c43120e9066826)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26bf359) (.leaf 0x24f92509274921958b94552a1c8eba701)) (.leaf 0x16dcb692eed0e475a))
      (.fork (.fork (.leaf 0x3305752b63) (.leaf 0x27213628b3459626ccd25dd2a8d522a8453f25a12b085e))
      (.leaf 0x2b8f27f923491247c0c1))) (.fork (.fork (.fork (.leaf 0x5754f3a757)
      (.leaf 0x252527e5b12b452d2799)) (.leaf 0x16f6aef531980c9ac4d126612e09664ae254929093e)) (.fork
      (.leaf 0x6d5e527271) (.leaf 0x4e9252510d53e29c94809724b22568f4072b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x111a889) (.leaf 0x4da9ff4dca6d9)) (.leaf 0x6486bbb5a5)) (.fork
      (.fork (.leaf 0x191293f) (.leaf
      (words [0x79c3c69d84e8e6db, 0x13a869432a01cf4e, 0x329764ba7565aaa5, 0x755b5aba34c19ab3,
      0xe32f18367f6f5b]))) (.leaf 0xb7bd65697b17f8912f717a4bc85b02a7d0d07a7))) (.fork (.fork (.fork
      (.leaf 0x22520c1) (.leaf 0xd1a647300879c)) (.leaf 0xcfa56526c9134782)) (.fork (.fork
      (.leaf 0x5f8d9e6cdf) (.leaf 0x6d5e952ad054ca90113a807)) (.leaf 0x65bae75726b61)))) (.fork
      (.fork (.fork (.fork (.leaf 0x11748b945c22dd16c) (.leaf 0x19f6bfc56da5a10de79d))
      (.leaf 0x16f6aef531980c9d3)) (.fork (.fork (.leaf 0x57155aaa99)
      (.leaf 0x52be9533a55d4ad8551ea414b725790bc703)) (.leaf 0x6e83719b78825))) (.fork (.fork
      (.fork (.leaf 0x491ceae739) (.leaf 0x36973a58b8b401552a8b4afa190f4e79d))
      (.leaf 0x36a5b4867da270dca6d9)) (.fork (.fork (.leaf 0x56fe4ef245) (.leaf 0x7a2))
      (.leaf 0xb71ce6a498adb54525a4eae74d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1796bc5)
      (.leaf 0x760f8c3b536852b451728a54392190f3a702)) (.leaf 0x9a648d2238863)) (.fork (.fork
      (.leaf 0x3d055c2a5f) (.leaf 0x26b3246916aec56c686f)) (.leaf 0x494248ec065caad8d53e879)))
      (.fork (.fork (.fork (.leaf 0x32fce8e701) (.leaf 0x139a943ca0a4fd22d685ab6d5a2973))
      (.leaf 0x38d1c5e683b3f9934c906432b513788a4)) (.fork (.fork (.leaf 0x565626b12b)
      (.leaf 0xd0056b1ff0f466e5)) (.leaf 0xb74db56ba94b25fbaa550c8757)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2b835bd) (.leaf 0x4a317fab6056da5cce8673e)) (.leaf 0x117e8ba328d4ec95e))
      (.fork (.fork (.leaf 0x51c5762ba7) (.leaf 0x66aaec9544a9a42f1d68ea40c1))
      (.leaf 0x54025a0f4e79d))) (.fork (.fork (.fork (.leaf 0x369d05e825)
      (.leaf 0x6d267212929474a1a2e2c015b12b455089684b11e9cf38728)) (.leaf 0xa45522290d482)) (.fork
      (.leaf 0x5766753359) (.leaf 0x9afaa7d2e4757))))))

/-- A part of `db6_13`. -/
def db6_13_48 : Bank ℕ :=
  .fork db6_13_46 db6_13_47

/-- A part of `db6_13`. -/
def db6_13_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe72735) (.leaf
      (words [0x96c4b41e9cf3a734, 0x238d00551a9f12e4, 0x9fa2f116c89b4482, 0x74db669773909494,
      0x3695b44b]))) (.leaf 0x6d5675b391)) (.fork (.fork (.leaf 0x24e289b)
      (.leaf 0xb7bd64d7faadb43c9e9ceae74d)) (.leaf 0x45912b0728))) (.fork (.fork (.fork
      (.leaf 0x2fb17d6) (.leaf
      (words [0x7a73c19cbce026db, 0x2b895a43c219500e, 0x419a00bfd568a9cd, 0xa4d29a94116188e3,
      0xd]))) (.leaf 0x36a5b4867eab3136889c)) (.fork (.fork (.leaf 0x36c5932c85)
      (.leaf 0x369b5d4a54ab6d530807)) (.leaf 0x49fd2c4732)))) (.fork (.fork (.fork (.fork
      (.leaf 0x68033f99f8cfa) (.leaf 0x2def6e78bf33f980ca8a53d25c92bc879))
      (.leaf 0x13ae94b45f980c8b9)) (.fork (.fork (.leaf 0x24baa7d)
      (.leaf 0x15c7ae0c91247d17489c44b1a00b62554aa012d09664399d84e5e0c1))
      (.leaf 0x2deeb955b1aa7d5288794301e9ceae74d))) (.fork (.fork (.fork (.leaf 0x1dda749)
      (.leaf 0x328d72ab63)) (.leaf 0x8222e052a0838)) (.fork (.fork (.leaf 0x5bd62ff137)
      (.leaf 0x685ab45550a9e4dea5c92bc72e)) (.leaf 0x10ea86b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x134699f) (.leaf 0x7183690c045fca721160798)) (.leaf 0x6d56def6d7)) (.fork
      (.fork (.leaf 0x2492969) (.leaf 0x2bbf5cfae5d6ee50717e60321bcf4e742)) (.leaf 0x334d776b63)))
      (.fork (.fork (.fork (.leaf 0x2b760c1) (.leaf 0x13a89cf33f950896c))
      (.leaf 0x2a79514a8053b21d90c4807)) (.fork (.fork (.leaf 0x5295e5aef1) (.leaf 0x16c6ade))
      (.leaf 0x45ea2e0d0867f32854e495a)))) (.fork (.fork (.fork (.fork (.leaf 0x251b289) (.leaf
      (words [0x7a63ce9d4ce9a701, 0x7f2adb54faa550f2, 0x64da14cfe603afe9, 0x37f18f6936d3aead,
      0xe]))) (.leaf 0x139a9c82e752e4742)) (.fork (.fork (.leaf 0x6d255c2acd)
      (.leaf 0x16eca57cd899a4bba551a5a52bc85e))
      (.leaf 0x2dd56ddb6b3419a08cd25dd2e4d5a2aa94399d84e7072e))) (.fork (.fork (.fork
      (.leaf 0x51f4eba749) (.leaf 0x5b9e97279c3cd1d40e92700))
      (.leaf 0x125092748ea270aa943c21910bc742)) (.fork (.fork (.leaf 0x6466513261) (.leaf 0x1b3f))
      (.leaf 0x1b56b78db8ebad4b994bc5ada02bfd5b1ab6d52a8794342180f4e757)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x43c21d90e8872) (.leaf
      (words [0x7a73ce1e5ce6672e, 0x2c4959435a1a10c8, 0xe4d53ea8b4b925b1, 0xb8c5a9a0ed015fb2,
      0xa5ed2a272117f8]))) (.leaf 0x71be98f4b3)) (.fork (.fork (.leaf 0x29f52ca91f)
      (.leaf 0x2b450be7a7)) (.leaf 0x5b62b754ae67eaa7d0c8860))) (.fork (.fork (.fork
      (.leaf 0x1e7e085) (.leaf 0x129293c2b695a2969)) (.leaf 0x2a292e4742)) (.fork (.fork
      (.leaf 0x56f59faccb) (.leaf 0x1b525b1aa510087a2)) (.leaf 0x6d5675d2866842b6d4f4969)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2273133) (.leaf 0x33ed5b6865)) (.leaf 0x16deae352b9a0c9bd))
      (.fork (.fork (.leaf 0x530d5d6a91) (.leaf 0xb755b86da716a5682aa52e495e43c21b8eae701))
      (.leaf 0xc065caad8d2d2879))) (.fork (.fork (.fork (.leaf 0x4594f1a729)
      (.leaf 0x16c0a8053d257cf4e743)) (.leaf 0x3461a28d0f33cd7bcbdb)) (.fork (.fork
      (.leaf 0x52ce50723d) (.leaf 0x6d4672116054aa7452e4968))
      (.leaf 0x2dc76d29cd2b6d5169694321d34e84703))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16c4b60) (.leaf 0xae221a90d0757)) (.leaf 0xdd06e336f190c825)) (.fork (.fork
      (.leaf 0x2eed546a3f) (.leaf 0x2bb5241554aa194f4a724b91e9cf38761))
      (.leaf 0x4942238c075caad8d2d2879))) (.fork (.fork (.fork (.leaf 0x152674d)
      (.leaf 0xb6356dab454ee0a3)) (.leaf 0x252528868433f9956c9a64832194f8964)) (.fork (.fork
      (.leaf 0x52ce2d3123) (.leaf 0xa5d52c694d27a8ae341552a9bd4b6257d2b474d))
      (.leaf 0x4a3222acfe65bb2857f8a86542a9c92be79d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14bca5d52e296d4b4) (.leaf 0x12868ba33e97f8a804b9257cf3a728))
      (.leaf 0xf4c7a13235290830)) (.fork (.fork (.leaf 0x4a157f2b93) (.leaf 0x2ee90bc761))
      (.leaf 0x94149e12d0738))) (.fork (.fork (.fork (.leaf 0x2b3513a807)
      (.leaf 0xb61568aa2d0de7a7)) (.leaf 0x82e416a0b1056)) (.fork (.leaf 0x56966ef35d)
      (.leaf 0x5b8da0eb6355421e10dc757))))))

/-- A part of `db6_13`. -/
def db6_13_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ce1e68f30796)
      (.leaf 0x9234911a0ccc85d82b4553e9624af21acea272e)) (.leaf 0x5b7695b47b)) (.fork (.fork
      (.leaf 0x56ed136869) (.leaf 0x571eb8324491f2b44f4e72e)) (.leaf 0x1b498bfc5795a2a77))) (.fork
      (.fork (.fork (.leaf 0x36afb53) (.leaf 0x1b51d9eca0609aee876a33ed7eeada565299d36678f))
      (.leaf 0xa6252c29394929a948ea014ef2)) (.fork (.fork (.leaf 0x492d9a6cab)
      (.leaf 0x3b07b4bae0d30e95f4a58b645a96c6ad1554a5c12d295c44e9e8cec26e5))
      (.leaf 0xae256ea71735e92549199f4cd25dd25650ca750)))) (.fork (.fork (.fork (.fork
      (.leaf 0xf3a79c3cd9e68f32) (.leaf 0x19feb63)) (.leaf 0x226512888f328171095f)) (.fork (.fork
      (.leaf 0x26fea87) (.leaf 0x38d36d4aef572ab8d4c15682b350f08754349d84e8e700))
      (.leaf 0x273cb955b1a5690f2860))) (.fork (.fork (.fork (.leaf 0x201e751)
      (.leaf 0x7606bb55d6a634ebe73f36694ac91580cbf6)) (.leaf 0xd1833cd354892)) (.fork (.fork
      (.leaf 0x76062ff16d) (.leaf 0x15c19c8cd9d5a2756)) (.leaf 0xb6e5712b274ac6802a410c085e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1502a7d) (.leaf 0xd1833f9354892))
      (.leaf 0xff87703721500733)) (.fork (.fork (.leaf 0x2b869bd)
      (.leaf 0xaefd73e73536360325cd0be7a7)) (.leaf 0x12d295f))) (.fork (.fork (.fork
      (.leaf 0x21acea66db) (.leaf
      (words [0x86e3b09d5ce8672f, 0x6c6ad153825b92d2, 0x9fa4f523891a45a9, 0xaa572e95b3569494,
      0xd]))) (.leaf 0x22cd15c6022fe97b8bd25e42e252b472a)) (.fork (.fork (.leaf 0x6d460c3043)
      (.leaf 0x6d4f67f4ac56a22e51386d8)) (.leaf 0x1b4b5fbab314829c74031e98dca6d9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x272338b) (.leaf 0x45ed2b679d)) (.leaf 0x38bdb465fba71915c796)) (.fork
      (.fork (.leaf 0x1e66b75) (.leaf 0x1774ad7551aa290bc761)) (.leaf 0x9494a214f8964))) (.fork
      (.fork (.fork (.leaf 0x5f5cede765) (.leaf 0x2dc739f9cd4e2e506b6256daa7d5009593d39e70e860a2))
      (.leaf 0x5756970bfd)) (.fork (.leaf 0x71be52327b) (.leaf 0x5b568e2ad043ca1a0eae74c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4a024f927893a)
      (.leaf 0x2fd95c2acd543a71d2be7a7)) (.leaf 0x6d56baf5c1)) (.fork (.fork (.leaf 0x44352ca95b)
      (.leaf 0x29674a58b5c48a23872f)) (.leaf 0x1353891b301750861))) (.fork (.fork (.fork
      (.leaf 0x249a0a5) (.leaf 0x180cbd15e32b6d5a2a7d4b625a511a7a7)) (.leaf 0x7a63b01d081840a4))
      (.fork (.fork (.leaf 0x3b1db5eda5) (.leaf 0x2bb34a95b1aa5500a0c1))
      (.leaf 0x5bb2dd14735b0ab6d5a27a7)))) (.fork (.fork (.fork (.fork (.leaf 0x2487241)
      (.leaf 0x5705a00adb4b4a1b8f3a743)) (.leaf 0x4532270ff86da)) (.fork (.fork
      (.leaf 0x5b4d596aa3) (.leaf 0xa984342178ec00c3)) (.leaf 0x16f0b7334219fccd564d3241544872)))
      (.fork (.fork (.fork (.leaf 0x4a3cf4e735) (.leaf 0xbfc545a57cf4e739)) (.leaf 0x648b0147a2))
      (.fork (.fork (.leaf 0x5766523241) (.leaf 0x806)) (.leaf 0x5b9adc739a56da1c8eae74d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x17f6bf7) (.leaf 0xec1ed4f6974c3a502b450c879d))
      (.leaf 0x9b44942270873)) (.fork (.fork (.leaf 0x44e5552a77) (.leaf 0x2bb95d66032a550c87a7))
      (.leaf 0x928342972ab635482a012c4879))) (.fork (.fork (.fork (.leaf 0x1b82735)
      (.leaf 0x2504bfd56dab452e6959)) (.leaf 0x124c89a3351778879)) (.fork (.fork
      (.leaf 0x57462e312b) (.leaf 0xa594e915a2a98542a7452e491d43c1d34e860c2))
      (.leaf 0x51cd6c475d)))) (.fork (.fork (.fork (.fork (.leaf 0x2bab5d3)
      (.leaf 0x13a49432d8d4faa714b925a12c879d)) (.leaf 0x14c0a5b330551c85e)) (.fork (.fork
      (.leaf 0x57457f2bb3) (.leaf 0x52e65152869424946472757))
      (.leaf 0x71b769bb3fae5d2be95335a944c9e2468d0a600ad89532a954b421bcf4e751))) (.fork (.fork
      (.fork (.leaf 0x413514a837) (.leaf 0x1c62b715b82db55dea57ab410dc7a7))
      (.leaf 0x49422d51386853349728aa554faa550f275d)) (.fork (.leaf 0x5b8e737369)
      (.leaf 0xf4c79c))))))

/-- A part of `db6_13`. -/
def db6_13_51 : Bank ℕ :=
  .fork db6_13_49 db6_13_50

/-- A part of `db6_13`. -/
def db6_13_52 : Bank ℕ :=
  .fork db6_13_48 db6_13_51

/-- A part of `db6_13`. -/
def db6_13_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e729) (.leaf 0xd065b1aa7d52a756))
      (.leaf 0x6d2e74b38f)) (.fork (.fork (.leaf 0x247e86f)
      (.leaf 0x5bdedc56d3ac9aff55b6a9c43ca1a8f4e760)) (.leaf 0x530151c85e))) (.fork (.fork (.fork
      (.leaf 0x2ddb6e7) (.leaf 0x6d2694d4a09c7c8ea2f716789144715aaad1539a274e9a72f))
      (.leaf 0x1a38d1733c5350890)) (.fork (.fork (.leaf 0x3696bfd) (.leaf 0x85e))
      (.leaf 0x718e9874bd9cd4e2e52d1708aec471a14b6256825a12b479d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1980cbe) (.leaf
      (words [0x8073d39e74e046d9, 0x37a9b345ca2c10c8, 0xff57f0ae15652721, 0xeb34299fccfc6022,
      0x1c6da]))) (.leaf 0x139e94345b97ec8af)) (.fork (.fork (.leaf 0x491d53aa7f)
      (.leaf 0x5542a91544878)) (.leaf 0xa3dc945a16cb75d3ad8d0f2860))) (.fork (.fork (.fork
      (.leaf 0x1db2739) (.leaf 0x15b6ad1)) (.leaf 0xb7357397ec9c9)) (.fork (.fork
      (.leaf 0x5b6e2cf139) (.leaf 0x2db35d5adeb42d5a2aa854f2a293a29bd4b9257d0f0751))
      (.leaf 0x48b5716b63))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12e696f)
      (.leaf 0x6d36dd96d4ae534299f8ace5652a610be7a73c29d30db20c1)) (.leaf 0x6cf6dbb6d3)) (.fork
      (.fork (.leaf 0x246a969) (.leaf 0x4a090bc7a7))
      (.leaf 0xe34d655a10cfe660b269920c865b1aa7cea4750))) (.fork (.fork (.fork (.leaf 0x14a3)
      (.leaf 0x2fe14809724b41e74e86739)) (.leaf 0x15dcae456d2b5535c80a3bf01860a4)) (.fork (.fork
      (.leaf 0x4a0de72edf) (.leaf 0x16c6a94)) (.leaf 0x530a970d0867f32fd520860)))) (.fork (.fork
      (.fork (.fork (.leaf 0x250727f) (.leaf 0xa61b01d5b68784371e98f3a7573a51cd8e58701))
      (.leaf 0x127c9392e4d2c4732)) (.fork (.fork (.leaf 0x3222adb) (.leaf 0x10d685e))
      (.leaf 0x4ea22fec07))) (.fork (.fork (.fork (.leaf 0x4e94f3a743)
      (.leaf 0x221aa8b53e257d0de7a7)) (.leaf 0x297b473664aa6952086a4301e58ea674d)) (.fork (.fork
      (.leaf 0x5bd652f24f) (.leaf 0x8a4)) (.leaf 0x275d2968b5b0196c0adb)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x10ca861) (.leaf 0x2b26b6354faa4151c86e4342190f38760))
      (.leaf 0x718e9774b1)) (.fork (.fork (.leaf 0x76051728af) (.leaf 0x56a9ff4dc66db))
      (.leaf 0xae3564e95cc045fd2f717a4bc8552aa7d52887443921b90d4864))) (.fork (.fork (.fork
      (.leaf 0x1da2085) (.leaf
      (words [0x72f3819b68db2084, 0xf4879d3c29d00e66, 0x25111488043620e8, 0x3ba99d2b893a45da,
      0xe156d2b4550aa805, 0xb8eda76c32dd73ea, 0xe000f3e7743b89d, 0xfc49a23906682f41,
      0x692745ee2e31678a, 0x93959c8ca3650327, 0x38dfc5edaa6d46b9]))) (.leaf 0x32712a883c)) (.fork
      (.fork (.leaf 0x52459d2cc1) (.leaf 0xa6252c29394928053bc9a0cb634dfa5a12bc72a))
      (.leaf 0x106482d32712a483a)))) (.fork (.fork (.fork (.fork (.leaf 0x112e89644aa251126)
      (.leaf 0x52a19f6bfc56da194f3a743)) (.leaf 0xb6356ba92c9ad)) (.fork (.fork (.leaf 0x293aa95)
      (.leaf 0x12935b12b412d095e)) (.leaf 0x71b580cb955b1a5a50f279c))) (.fork (.fork (.fork
      (.leaf 0x44b4eae72d) (.leaf 0x1d835201fe8f2e6d8)) (.leaf 0xd1c68d59e6897)) (.fork (.fork
      (.leaf 0x529e4ef23d) (.leaf 0x2b4152a874)) (.leaf 0x5b8e506adb4b42598eae74d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x15a2acf) (.leaf
      (words [0x7963c29d4ce9a701, 0x36691d45821b90c2, 0x11750b6354aa6f5, 0xd349ea244cfe6603,
      0xd3ae553129654b09, 0x1d83e36ed4edcf6]))) (.leaf 0x4b725912b47fd)) (.fork (.fork
      (.leaf 0x2e4d4f6a3f) (.leaf 0x5fe217cf4e748))
      (.leaf 0x5bc6b975c65caad8d5aca9f53e29ed2d274d))) (.fork (.fork (.fork (.leaf 0x274cf466e5)
      (.leaf 0x886b00d6c6a8753da5a0f4e73f)) (.leaf 0x38d1b50601afe97b8bd25e427411707a0)) (.fork
      (.fork (.leaf 0x529e2bf123) (.leaf 0x298e7a1)) (.leaf 0x127868025c92b49583991ca8e50700))))
      (.fork (.fork (.fork (.fork (.leaf 0x29534a5)
      (.leaf 0x572a50d273925c575a14bfd56dab4150896c4b125690f07a739e1cc8e54728))
      (.leaf 0x30197f8b61)) (.fork (.fork (.leaf 0x48fd762b95) (.leaf 0x5dd25a50bc761))
      (.leaf 0x3249294832))) (.fork (.fork (.fork (.leaf 0x297505a805) (.leaf 0xb61545a5b0f4e728))
      (.leaf 0x6df36f1b74db6)) (.fork (.leaf 0x52ee74b353)
      (.leaf 0x27353569a849d648d12e89334296c69734aca1b8e6472a))))))

/-- A part of `db6_13`. -/
def db6_13_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xec275d) (.leaf 0x2b8b12e89544992be751))
      (.leaf 0x573697b473)) (.fork (.fork (.leaf 0x529513a861) (.leaf 0xe37c5fd5a27a7))
      (.leaf 0x16f08bd45e2270a9f54aa8f90f272e))) (.fork (.fork (.fork (.leaf 0x1b4cda56d2368db44)
      (.leaf
      (words [0x89d4181e3c14a084, 0x4829b348ea2c514a, 0xfdd726ae156d2b29, 0x743b89db0ed467da,
      0xf07f63d09e78f287, 0x1b28182d4001ff4f, 0x47697b3d9cace465, 0xe32ed])))
      (.leaf 0xb755b5ad856b892744d9e0cdee)) (.fork (.fork (.leaf 0x459da0eca3)
      (.leaf 0x1b3daec52a56c6acc565aa5536a804)) (.leaf
      (words [0xa80520a5c90ca703, 0x9f4c025dead855b6, 0x8f62d5125682b3f1, 0xb449f24e52519234,
      0x44d9edb8ab973949, 0x3695b]))))) (.fork (.fork (.fork (.fork (.leaf 0xed676a3b49da0ece)
      (.leaf 0x7185a08cfd56dab450dc86a4302178e8e702)) (.leaf 0x80c403a008953)) (.fork (.fork
      (.leaf 0x4d8d546a85) (.leaf 0xe349e8ce006d8)) (.leaf 0x128793f49d1956ca25caae292c895a)))
      (.fork (.fork (.fork (.leaf 0x1fee739)
      (.leaf 0xdaad31e9413909aa4a564f127693949c247923691a34010c87a7)) (.leaf 0x9d032dd50c96e))
      (.fork (.fork (.leaf 0x718e2eb169) (.leaf 0xa6252c226d1326692ee95a2a954b4a578eb6756))
      (.leaf 0x5772b9135e896c051df8cc85d82a7d0d20c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14e6a71) (.leaf 0x7183690c045fea721160798)) (.leaf 0x7187693b3f)) (.fork (.fork
      (.leaf 0x4ea53a296d) (.leaf 0x15dfae5ceba735368603217cf4e742)) (.leaf 0x12835caa5a4e68732)))
      (.fork (.fork (.fork (.leaf 0x1b4f) (.leaf 0x139b56dab454ee0a3))
      (.leaf 0x2db15c0a54340136a9ac4d126612e09664ae254929093e)) (.fork (.fork (.leaf 0x4e7e0b6ffb)
      (.leaf 0xda9ecfe958ad74da22e51386d8)) (.leaf 0xdce6e236e9908b6c44a222910086c43120e9060829))))
      (.fork (.fork (.fork (.fork (.leaf 0x26df36d) (.leaf 0x13a49d025a52b07a7))
      (.leaf 0x5fcafd0bc9)) (.fork (.fork (.leaf 0x36956eab6b) (.leaf 0x49e19a6ad7568aaa15140c2))
      (.leaf
      (words [0x8733ce9d84e500c1, 0x6c4aa954025a12cc, 0x4e2258fec76a3401, 0xe3d70648923e8ba4,
      0xa])))) (.fork (.fork (.fork (.leaf 0x5b9cf2e75b)
      (.leaf 0x15dcae44da26c524480a3bf1968b9c54faa2d2de0c1))
      (.leaf 0x128293c30117f4bdc5e92f212d0738)) (.fork (.leaf 0x717e50f27d)
      (.leaf 0x2dd324d67f2d854f896c4b22588e78734)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x113889a) (.leaf 0xe366d517fab63)) (.leaf 0x6d2eb9b5c1)) (.fork (.fork
      (.leaf 0x3b452b2945) (.leaf
      (words [0x7a73ce1e34ec2747, 0x74eacb4daa1a50ca, 0x7469833566652ec9, 0x32ecfedeb6e7b6b5,
      0xe]))) (.leaf 0xb74db56b814c66802ff55a2864))) (.fork (.fork (.fork (.leaf 0x116f)
      (.leaf 0xc91e44320cc065e32d89114886)) (.leaf 0xc0057427411707a0)) (.fork (.fork
      (.leaf 0x36aacff) (.leaf 0xb635682a5537a9b54039fecf4278d)) (.leaf 0x22cecb75cfab5d2be73d))))
      (.fork (.fork (.fork (.fork (.leaf 0x22ff17b) (.leaf 0x2db0d004372190f4e79d))
      (.leaf 0x1a34c8e60115be79c)) (.fork (.fork (.leaf 0x2d7aaa3) (.leaf 0x2dbb3634b425790bc761))
      (.leaf 0x129294434219fccad64d32414f8964))) (.fork (.fork (.fork (.leaf 0x49f4f1a733)
      (.leaf 0xbfc545a57cf4e728)) (.leaf 0xae356f10d4752)) (.fork (.fork (.leaf 0x572e507247)
      (.leaf 0x1471)) (.leaf 0x2dc739a56da5a4eae74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x17aabd1) (.leaf 0x1d83daa342d6c6aa254faa550e8868)) (.leaf 0x26b5242895332976486b))
      (.fork (.fork (.leaf 0x4485522a73) (.leaf 0x5d8aa1cf4e761)) (.leaf 0x1250923ae556c6879)))
      (.fork (.fork (.fork (.leaf 0x33a4ee2703) (.leaf 0x1282685ab6d5a2973))
      (.leaf 0x105679f2fd95bc79d)) (.fork (.fork (.leaf 0x572e2cb127)
      (.leaf 0xe32abad5aea984afa2750f07a33c79d44e9a0c1)) (.leaf 0x2ba8c0754f21b8f4475b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2b975c7) (.leaf 0x274b17b5b1a9c12de79d))
      (.leaf 0x13aa9d032d550c96e)) (.fork (.fork (.leaf 0x530d806ba9)
      (.leaf 0xaeeb321760ba95b0aa7d51ea414b4a5790bc0c3)) (.leaf
      (words [0x86a4341e9cec2728, 0x2de9694ae21e10e4, 0xfd96c4aa254aa9dd, 0x41c91247d17e6852,
      0x9])))) (.fork (.fork (.fork (.leaf 0x3cb513a82f) (.leaf 0xb61568a1e10dc7a7))
      (.leaf 0xb7b5bd2de16ee)) (.fork (.leaf 0x5b6671f367) (.leaf 0xa5ece917f8aa954fa5cd2cc95c))))))

/-- A part of `db6_13`. -/
def db6_13_55 : Bank ℕ :=
  .fork db6_13_53 db6_13_54

/-- A part of `db6_13`. -/
def db6_13_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe92747)
      (.leaf 0xa632b69544a9f4371e74eac746)) (.leaf 0x71a6753395)) (.fork (.fork (.leaf 0x26ae86b)
      (.leaf 0x2def4b994b45f97faadb43c9e9cf38757)) (.leaf 0x9d74e91514972))) (.fork (.fork (.fork
      (.leaf 0x301f80b) (.leaf 0x1d8394bc5ee2eaed971236f1b6cd006012ba8f4e0a5))
      (.leaf 0xe367189a0aad8)) (.fork (.fork (.leaf 0x1e86c93) (.leaf 0xa542d8d5a0a95))
      (.leaf 0x56dab450c874c)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0ed05)
      (.leaf 0x38bdb52683b4059fccfc5feab595989be4da1e70f326d9)) (.leaf 0x75c3a91d20e046e5)) (.fork
      (.fork (.leaf 0x49d559aa7d) (.leaf 0x8ba21910bc74d)) (.leaf 0x8b5ab6ce5c728))) (.fork (.fork
      (.fork (.leaf 0x1e0275d) (.leaf 0x116b568257cf4e79d)) (.leaf 0xb6a2ef50e875c)) (.fork (.fork
      (.leaf 0x64862ff145) (.leaf 0xa9f)) (.leaf 0xa3eb35577ab61))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x135a9ab) (.leaf 0x19fc7a23cc1c04dc86da)) (.leaf 0x7196ddb6e3)) (.fork (.fork
      (.leaf 0x4a25392965) (.leaf 0x15009683d39d30e860c0)) (.leaf 0xacaca264a0b955b1aa010f27a7)))
      (.fork (.fork (.fork (.leaf 0x16d1) (.leaf 0x2f455b6ad1))
      (.leaf 0x26a923c892225111488042fa0e9060826)) (.fork (.fork (.leaf 0x45a60a2fed)
      (.leaf 0xbf6)) (.leaf 0x38c0d0767f2b5937c8a6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13549a94d4269d34c) (.leaf 0x56da1e4f3a756)) (.leaf 0x14aea522ea50c0748)) (.fork
      (.fork (.leaf 0x32356eab61) (.leaf 0x45ada16b6154226f52c8962)) (.leaf 0x443596ab61))) (.fork
      (.fork (.fork (.leaf 0x530cf46749) (.leaf 0x11665b0aa2d2d0962)) (.leaf 0x1b48da25756b82757))
      (.fork (.leaf 0x6d36517271) (.leaf 0x39f1cd0e54702)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x110287d) (.leaf 0x680aa7d0ca760)) (.leaf 0x5b9eb9f593)) (.fork (.fork
      (.leaf 0x2b8539291f) (.leaf 0x71b6bbf4c1a59ce9a7373569a94d41992ba754225ccea6747)) (.leaf
      (words [0x8793ae9cb8e58701, 0xa14cd25b1a9c92b4, 0x2f62e316a8b444e1, 0x315b9edc16daae55,
      0xe])))) (.fork (.fork (.fork (.leaf 0x101d) (.leaf 0x644320cc045fd2f5134488a))
      (.leaf 0xcd25dd2a890e475a)) (.fork (.fork (.leaf 0x5b559facd5) (.leaf 0x571d6c67a1))
      (.leaf 0xd9fa6d4f0a6e3)))) (.fork (.fork (.fork (.fork (.leaf 0x22c315d)
      (.leaf 0x19f6bfc56daa6d2e686f)) (.leaf 0x16e6ae752d97ec9c9)) (.fork (.fork (.leaf 0x2b56a9f)
      (.leaf 0xa39a1ad0c885e)) (.leaf
      (words [0x94849f226cf3474d, 0x2e09684b325712a4, 0xa554e09ac4d12661, 0x9144719f8c025b1a,
      0x5a9ac4d5a5252748, 0xd95c1a5e4e7a7373, 0xda56d12d])))) (.fork (.fork (.fork
      (.leaf 0x48b4e7a733) (.leaf 0x139a5b02a052be7a7)) (.leaf 0xb745742970bf8)) (.fork (.fork
      (.leaf 0x5306523237) (.leaf 0xa95)) (.leaf 0x49299fcb6154525a50e87573a69ccce5e0a3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1728b92)
      (.leaf 0x71b36a9b53b765ba1808b6356dab291748b043921acf4e7a2)) (.leaf 0x7fd3fc1fcc83b)) (.fork
      (.fork (.leaf 0x37154faa55) (.leaf 0x4919552a9b54325c8f4e761))
      (.leaf 0x1c66b78d77eb8cd0b6822d8d0dc756))) (.fork (.fork (.fork (.leaf 0x180a7a7)
      (.leaf 0x49195b6ad143721b0e8672f)) (.leaf 0x298d4bc68433f997ec9a6483219528864)) (.fork (.fork
      (.leaf 0x52ee2e7125) (.leaf 0x2dc76d39d2ce6d5b6acd))
      (.leaf 0x1b4b5e92f216c4acc4e41e98f306e2)))) (.fork (.fork (.fork (.fork (.leaf 0x298b4c3)
      (.leaf
      (words [0xacb4e4a564e820a5, 0xd9cd0a6022fe96c6, 0xfd9fe0f3c76f3b61, 0xcaca365071718b4b,
      0x139f9]))) (.leaf 0x106482d32652a483a)) (.fork (.fork (.leaf 0x4d65762b9d)
      (.leaf 0x14a84b425790bc761)) (.leaf
      (words [0x95a4ac21e10d479d, 0x6c4ad05672a392d0, 0x4b224d12288e3001, 0xec4e2e2eb15d8974,
      0x16eca])))) (.fork (.fork (.fork (.leaf 0x17a688d) (.leaf 0x9c8cd99a00a8551f21e4f4e79d))
      (.leaf 0x8bf45f22f5178)) (.fork (.leaf 0x572673735d) (.leaf 0x2dc6b6356d2aa10f0757))))))

/-- A part of `db6_13`. -/
def db6_13_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a3)
      (.leaf 0x5b668e6aa543a21c90c0748)) (.leaf 0x6cfe95f4a5)) (.fork (.fork (.leaf 0x5b4d136873)
      (.leaf 0x5b62bb34c6a56342d80c7a7)) (.leaf 0x2de15c0a5ec5fe270d005d3ad8d522a3f43ca190e5c701)))
      (.fork (.fork (.fork (.leaf 0x38dbc69) (.leaf
      (words [0x83a4181e8cf1e733, 0x1148804362189078, 0x9992d2952452a251, 0x2ba15a8aca5402,
      0x367153891938c896, 0xb50567fc3d39e94f, 0x5652328d941c5c60, 0x71bf6a3b3d9d0ce])))
      (.leaf 0x2018ff86da)) (.fork (.fork (.leaf 0x250acad)
      (.leaf 0x12508bc44a16c0ad5554a57d0ea761)) (.leaf 0x2b973909afab6d2e4757)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2017009) (.leaf 0xad748e9ff4e046d9)) (.leaf 0x928491a478965)) (.fork
      (.fork (.leaf 0x4e6d5b6a8b) (.leaf 0x57295a0aa843c21c90bc747))
      (.leaf 0x4a1a506d07603ae556c6739))) (.fork (.fork (.fork (.leaf 0x209678d)
      (.leaf 0x71a767ead5)) (.leaf 0x1c60685ab5937c8a6)) (.fork (.fork (.leaf 0x4e6e4f722d)
      (.leaf 0xda5dbb6b8b4bba5844dda00ad154a9d6ceac753))
      (.leaf 0x3b076f7b74d30e9773548bf44719f4c065b12a7d52a9724af2570f3a74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x152aa8f) (.leaf 0x4132084c045fd2e0529c836))
      (.leaf 0x104e79b38795ac78f)) (.fork (.fork (.leaf 0x2dde9d3)
      (.leaf 0x38db5dfae7d6f673535e4b625a10de7a7)) (.leaf 0x4942478b955b1a5a50f2861))) (.fork
      (.fork (.fork (.leaf 0x22c4f326db) (.leaf 0x5b12b6d5a29693ab9d34e5e0a5))
      (.leaf 0x27353906022fe97b8bd25e42e7d2e4742)) (.fork (.fork (.leaf 0x493626b10d)
      (.leaf 0x367eaa943c21a8eae6d8)) (.leaf 0xe364e91a14c025cfad8d2be7a63d21e74e7c6d9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x274339f) (.leaf 0x4e422f4bf65b12b6d2e496c))
      (.leaf 0xe326d317fa79c)) (.fork (.fork (.leaf 0x4475752b89) (.leaf 0x298728693c48f12d285e))
      (.leaf 0x94b44e2268aa354228f92be79d))) (.fork (.fork (.fork (.leaf 0x6d24f32785)
      (.leaf 0x2965297941c9e24eb24c6852d855b6a8b4b4a5650f086f3d39e70e68733)) (.leaf 0x564d982b63))
      (.fork (.leaf 0x7606523287) (.leaf 0x2bbd4b09cd49422cecfa5fe2d895b696843c1d84eae74c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12ba959)
      (.leaf 0xae5c5ae2591248912b6d2bc95c)) (.leaf 0x718eb9b5cb)) (.fork (.fork (.leaf 0x224e95b)
      (.leaf 0x5b9d0e87a7)) (.leaf 0x245f117))) (.fork (.fork (.fork (.leaf 0x25260a5)
      (.leaf 0x94b3018e8672f)) (.leaf 0xada5542a295000c2)) (.fork (.fork (.leaf 0x4a45c62dc3)
      (.leaf 0xd9fad8d52a805)) (.leaf 0x9d04e312e496e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24a324b) (.leaf 0xd0056da1e50dc79d)) (.leaf 0x68233e96c6700)) (.fork (.fork
      (.leaf 0x5b9d5beaa3) (.leaf 0x2a7d0d685e)) (.leaf 0xe30341d9fcc9a6482b5937c8a6))) (.fork
      (.fork (.fork (.leaf 0x4d5ceae73f)
      (.leaf 0x71b2db15deaee576abad5ba67daff56c287843921a0f4e75e)) (.leaf 0x19aaccb5d8aa890e475a))
      (.fork (.fork (.leaf 0x577e52f247) (.leaf 0xacd)) (.leaf
      (words [0x8724309d74e9a701, 0x726adb5542a8953e, 0x495980c065fb2ea1, 0x4951f649d2488b5c,
      0xc6a6252f296149ca, 0x5b72bbd4])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x180ec03)
      (.leaf 0x576eb8d59367e2ff15b6ace5652a7923a8644301e80e9a702)) (.leaf 0x9b5494a274881)) (.fork
      (.fork (.leaf 0x22aaa77) (.leaf 0xc01)) (.leaf 0x24a0d0a5caad8d0f286b))) (.fork (.fork (.fork
      (.leaf 0x1bbe751) (.leaf 0xbfc5b02b6d5a295f)) (.leaf 0x9cf4a197ec8b1)) (.fork (.fork
      (.leaf 0x576e2f712b) (.leaf 0x3b074c39d24e522d8d0056aaa1137a9724b6257114e74d))
      (.leaf 0x2dab5d454f21e4eae74c)))) (.fork (.fork (.fork (.fork (.leaf 0x2bbf5dd)
      (.leaf 0x36ab27e93ec9e24e92728bf2b692d20a5)) (.leaf 0x15deaea332d53c86e)) (.fork (.fork
      (.leaf 0x5bc5802bbb) (.leaf 0x925aea553e85e)) (.leaf 0xae549e57eea954b421e0f4e761))) (.fork
      (.fork (.fork (.leaf 0x224e86f) (.leaf 0xb6143c21b8f4e756))
      (.leaf 0x45aa270d0a6692e75728aa554faa550f275d)) (.fork (.leaf 0x5bd674f369)
      (.leaf 0x54faa550dc8683ce1d80eb674c))))))

/-- A part of `db6_13`. -/
def db6_13_58 : Bank ℕ :=
  .fork db6_13_56 db6_13_57

/-- A part of `db6_13`. -/
def db6_13_59 : Bank ℕ :=
  .fork db6_13_55 db6_13_58

/-- A part of `db6_13`. -/
def db6_13_60 : Bank ℕ :=
  .fork db6_13_52 db6_13_59

/-- A part of `db6_13`. -/
def db6_13_61 : Bank ℕ :=
  .fork db6_13_45 db6_13_60

/-- A part of `db6_13`. -/
def db6_13_62 : Bank ℕ :=
  .fork db6_13_30 db6_13_61

/-- A part of `db6_13`. -/
def db6_13_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x2978a9f43721a0f38760))
      (.leaf 0x63e66ff375)) (.fork (.fork (.leaf 0x229688b)
      (.leaf 0xae5cd6a250cc85feaec16c2a99540a1bcf4e751)) (.leaf 0x11386852d8d53ea95538a5610f2860)))
      (.fork (.fork (.fork (.leaf 0x2daf6d3) (.leaf 0x138a94949fe4f116056d2b454ee969))
      (.leaf 0x16f6b76334d550878)) (.fork (.fork (.leaf 0x603d80ebcb) (.leaf 0x2ea553e85e))
      (.leaf 0x36896d3a54aff16c4ad0551aa410f087243521a10c0761)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1912c85) (.leaf 0x576aba15955fb2a7d0c8756)) (.leaf 0x9bf499a29c895)) (.fork (.fork
      (.leaf 0x45955aaa71) (.leaf 0x7a5)) (.leaf 0x9282e556c6879))) (.fork (.fork (.fork
      (.leaf 0x1bca757) (.leaf 0x347d910c83603a6e8c075b0a9d92bc79d)) (.leaf 0x3779ba893f)) (.fork
      (.fork (.leaf 0x57762fb12f)
      (.leaf 0x760ebab5c7a61ce9272924491f45b22591266802b555169bd4b9229ce9a0c1))
      (.leaf 0x2950a9543c2190eae74c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12be95b)
      (.leaf
      (words [0xa775202578f4e0c0, 0x5d2ae1566aa55514, 0x48a014ef267e2fe1, 0xd34a325112748b54,
      0x53129613ac9]))) (.leaf 0x71a6bb75c3)) (.fork (.fork (.leaf 0x226e95f)
      (.leaf 0x38db5d6ae7d6ee98d4b29414492244c06554a5710de7a7)) (.leaf 0x25c92d095e))) (.fork
      (.fork (.fork (.leaf 0x26b60c3) (.leaf 0x6467205374673af455b699e4459d0ce72700))
      (.leaf 0x3401910084)) (.fork (.fork (.leaf 0x5715c3eddf)
      (.leaf 0x2bab4c4a584e9250512c894449a014ef25b1ab555a2a9b54aa5b12b07a1))
      (.leaf 0x115c683a568e52701)))) (.fork (.fork (.fork (.fork (.leaf 0x24b7257)
      (.leaf 0x38c74ad9a934297f8adb568a1e10d279d3ab9cd0e5e702)) (.leaf 0xf3a7982dd5294832)) (.fork
      (.fork (.leaf 0x2fd2acd) (.leaf 0x89caaa52bc761))
      (.leaf 0xdaadbdedcf6d39d7ce326cd36094b32dd80cb60568a9c12d07a7))) (.fork (.fork (.fork
      (.leaf 0x4d7ceae743) (.leaf 0x36abb4ada245e97ecb615432a114e49724b425692b079c))
      (.leaf 0x21a50c8860)) (.fork (.fork (.leaf 0x5b5e4f324f) (.leaf 0xad5))
      (.leaf 0x2dc739a56da178eae74d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xffa7fb) (.leaf 0x14736802a7d2d286e4341d80eae72f)) (.leaf 0x6d2e9774a7)) (.fork
      (.fork (.leaf 0x5b9d15e873) (.leaf 0x2b8d5c06032b44f4e74d)) (.leaf 0x3ae1d48e90702))) (.fork
      (.fork (.fork (.leaf 0x3b05d80) (.leaf 0x36a3b3d79f3ce1e64f2b685b2317f4b7552e26cd064087))
      (.leaf 0x28f9238804)) (.fork (.fork (.leaf 0x4d3d97ecb5) (.leaf
      (words [0x8753b09d4ce9a6da, 0x552a9b54aa6cd13a, 0x2c22d4d0067ead8d, 0xead706b2b4c4a5dd,
      0x1b4ba]))) (.leaf 0x334d77ab61547a1a0ea00c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x208b043) (.leaf 0x718769bb3fa5e52be9514a0)) (.leaf 0x249924291c32b1728969)) (.fork
      (.fork (.leaf 0x4ea55d2a85) (.leaf 0xe34d2f694b175683aa412be865))
      (.leaf 0xe335b4ab96c075b1aa790f2749))) (.fork (.fork (.fork (.leaf 0x20be7a1)
      (.leaf 0x4529fece046d9)) (.leaf 0x1b52601afe97b8bd25e427491747a2)) (.fork (.fork
      (.leaf 0x4e9e52f22d) (.leaf 0x16dd899c4b224475b))
      (.leaf 0x760edd35deadf4d52238efc6f233e97ecbd25e42d8953ea954b91e74e9a0c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1536a99) (.leaf 0x22f517067f328d4e495a))
      (.leaf 0x20c0f4871830015d07a3)) (.fork (.fork (.leaf 0x6d253929b5)
      (.leaf 0x577eb9f29754029e90de7a7)) (.leaf 0x48bd72ab89))) (.fork (.fork (.fork
      (.leaf 0x2564e526e3) (.leaf 0x2736d0a56dab454ee72f))
      (.leaf 0x2b8d5bc6022fe97b8bd25e42ec50d4752)) (.fork (.fork (.leaf 0x49fe2cf10d)
      (.leaf 0x1b3f554aa6952a8783d19d40e8c6e3)) (.leaf 0x2e7d72ab63)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27473a1) (.leaf 0xb71ce667172509272b6d0f0743)) (.leaf 0xe366d518027a4)) (.fork
      (.fork (.leaf 0x44ad766b8b) (.leaf 0x923aa7d2d0757)) (.leaf 0xb6cd2919f8cfa))) (.fork (.fork
      (.fork (.leaf 0x717cf2e78d) (.leaf 0x4e69a14adb4372190f4e79d)) (.leaf 0x15935b1aa410c0748))
      (.fork (.leaf 0x51ee6c734f) (.leaf 0x139a56dab452e4742))))))

/-- A part of `db6_13`. -/
def db6_13_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe9a749)
      (.leaf 0x5512a7d52a8744341d80eac748)) (.leaf 0x71be75b399)) (.fork (.fork (.leaf 0x26c2873)
      (.leaf 0xb7bd31a52cbfd56da1e4f4e757)) (.leaf 0x9c849e22c0d00))) (.fork (.fork (.fork
      (.leaf 0x3233917) (.leaf 0x117e5b0aa294ec969)) (.leaf 0xe367189a0ead8)) (.fork (.fork
      (.leaf 0x414da16c9d) (.leaf 0x760f8cbb3dae0d2c22d8cca5b1ab45552a9548f9d84ea674d))
      (.leaf 0x4da250727589c34290ca756)))) (.fork (.fork (.fork (.fork (.leaf 0x1a16d07) (.leaf
      (words [0x7993ab9d34e046e5, 0x172874439219100e, 0x3f1806ae1566a71d, 0xeb573a2fcd0a67f3,
      0x3b07c6da]))) (.leaf 0x43a21a90c07fb)) (.fork (.fork (.leaf 0x49fd5aea7d)
      (.leaf 0x2b954bc5b121d10dc0c1)) (.leaf 0x5caad8d53ea9443ca180f4e74d))) (.fork (.fork (.fork
      (.leaf 0x1e52785) (.leaf 0x920b2ad726b63)) (.leaf 0x1c5e5fba71915c796)) (.fork (.fork
      (.leaf 0x6d2e2e715f) (.leaf 0x36a73908b04579a00968)) (.leaf 0x2deecfa54fa1e10bc7a7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13689b2) (.leaf 0x52ba948c045fd2e9d0c0748))
      (.leaf 0x71a6de36dd)) (.fork (.fork (.leaf 0x26a6973)
      (.leaf 0xaed573e73536894949f5596a8e53da5910c87a73ce1e68ea4735))
      (.leaf 0xacaca0a4a0b955b1aa010f27a7))) (.fork (.fork (.fork (.leaf 0x16f3)
      (.leaf 0x4e9273738b68530195b6ad1538258d0f0702))
      (.leaf 0x26dd25689f337978c894445220d0ec86c43120e9060826)) (.fork (.fork (.leaf 0x48b5ffaff3)
      (.leaf 0xbf9)) (.leaf 0x603b008d0867f3375334882)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26a7351) (.leaf 0x2de96ee9cd45ae271136680b019726adb54faa552e49684b31e9ce70701))
      (.leaf 0x15c6ade2ec50d4752)) (.fork (.fork (.leaf 0x32ad726b61)
      (.leaf 0x89c44c99a4bba53da5a10ea761)) (.leaf 0x9d24a322e8bfc))) (.fork (.fork (.fork
      (.leaf 0x5654eba753) (.leaf 0xa8451f25a0f4e79d)) (.leaf 0x5b9ab9cbf6)) (.fork
      (.leaf 0x6d2e51b277) (.leaf 0x4e6a720adb5401ccce54702)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x110687f) (.leaf 0x575298cd015b0aa7d0e886e3ce1d80eac703))
      (.leaf 0x5bbebb7593)) (.fork (.fork (.leaf 0x179299b)
      (.leaf 0x13946032b2d514a8653b25b92d896848f9e9ce646e5)) (.leaf 0x38bed0456a26f115e797)))
      (.fork (.fork (.fork (.leaf 0x1055) (.leaf 0x1927c88641980ebd45b0a69133c88a))
      (.leaf 0x2f29334882)) (.fork (.fork (.leaf 0x2ddecd3) (.leaf 0x3b035cfa5e52a56c6a95))
      (.leaf 0x4e9a47d00a7fd)))) (.fork (.fork (.fork (.fork (.leaf 0x22cf165)
      (.leaf 0x16d9ae033ed5b686f)) (.leaf 0x16f0aec53018009d1)) (.fork (.fork (.leaf 0x2b6aa9f)
      (.leaf 0x152a85e)) (.leaf 0xb955b1a1e4eac74d))) (.fork (.fork (.fork (.leaf 0x48e4e92735)
      (.leaf 0x2d812be7a7)) (.leaf 0xc90645933c886)) (.fork (.fork (.leaf 0x531e52f23d)
      (.leaf 0xaa8)) (.leaf 0xb71ce6a50ed0a6832d892d275b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1752ba7) (.leaf 0x685ad8d5b6ad154f9e9cf3a756)) (.leaf 0x9a948ea24485f)) (.fork
      (.fork (.leaf 0x3b1d4cea5d) (.leaf 0xaed2aa0f4e761))
      (.leaf 0x28fb473685b019776ba75b1aa7d0f2756))) (.fork (.fork (.fork (.leaf 0x328ce56703)
      (.leaf 0x2b6d5a2a77)) (.leaf 0x2ded6ec68433f99aac9a6483219550878)) (.fork (.fork
      (.leaf 0x53162fb123) (.leaf 0xe34f18f69b6e3b69ce955b6acd)) (.leaf 0x26cf3549a732d173896d))))
      (.fork (.fork (.fork (.fork (.leaf 0x15c0adf56f2b755b8) (.leaf 0x941c9d22d4d0a5b1a5ccf4e72c))
      (.leaf 0x11788b732854e0958)) (.fork (.fork (.leaf 0x2726b9d)
      (.leaf 0x297b4a99463321760ba95b0aa7d48296842f1d5ce060c3))
      (.leaf 0x1b4ada25bb2bb14a993c491247d16b682b3f96c49724af21a90d079d))) (.fork (.fork (.fork
      (.leaf 0x190e829) (.leaf 0x6d2a72335c9ab45f22e7168685afe17ecb6254f2a152b28783d39e74e7e72f))
      (.leaf 0x9c34e1270137e)) (.fork (.leaf 0x572e73735f) (.leaf 0x2b8d5c556d2a89522a3e))))))

/-- A part of `db6_13`. -/
def db6_13_65 : Bank ℕ :=
  .fork db6_13_63 db6_13_64

/-- A part of `db6_13`. -/
def db6_13_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x39c1cd8e68732)
      (.leaf 0x5b6672113668032dd77aad7551a8f92e496c4b41e9cf3a75d)) (.leaf 0x6d4675338b)) (.fork
      (.fork (.leaf 0x2492875) (.leaf 0x1250923490a48123e897448953e96643721810be757))
      (.leaf 0x8b544e221acd35c5ad855a272e))) (.fork (.fork (.fork (.leaf 0x16f6b7a5bcade16ee)
      (.leaf
      (words [0x7a739a9cbce026db, 0x2b895a44ea1e100e, 0xff55aaad1539a6cd, 0x8e4001dd0d066802,
      0x3a8bdc59e2c31228, 0x593989c7ce126f52, 0xda4d29a7]))) (.leaf 0x1a3ad1833cd354892)) (.fork
      (.fork (.leaf 0x38cec01) (.leaf 0x111d)) (.leaf 0xb624352190eac74c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x19a8cd2) (.leaf 0x71b76a5b3fb785bbadc56da680b3f15509b443c21d0f4e799))
      (.leaf 0x139e94345b97ec8b1)) (.fork (.fork (.leaf 0x493554aa7d)
      (.leaf 0x2bb728d93f49e648d24491f2d895a2a99)) (.leaf 0x2ef5752b63))) (.fork (.fork (.fork
      (.leaf 0x1dc673f) (.leaf 0x76055be9c7)) (.leaf 0xd1764595be796)) (.fork (.fork
      (.leaf 0x5ba62db137) (.leaf 0x226abb1)) (.leaf 0x16dc9c5cda155075d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1332995)
      (.leaf 0x38dbb53b7bdb9ebb95caa6051ed9fcb634d9a1d10e4864430201ce9a701)) (.leaf 0x6d2eddb6d7))
      (.fork (.fork (.leaf 0x247e965) (.leaf 0x71b6dc2a9b42f1e9cec2742))
      (.leaf 0x24a0cab5deae556c6879))) (.fork (.fork (.fork (.leaf 0x14bf) (.leaf
      (words [0x7663a41cd0e540e1, 0x5b69a34469e60ede, 0x551fd8ed46732f39, 0x464dda4fb17c8b44,
      0x367f912a]))) (.leaf 0x34219fc7a23cc1c04dc86da)) (.fork (.fork (.leaf 0x4a5de96ed9)
      (.leaf 0x5766952d0a54aa1e0ea4750)) (.leaf 0x7743b79da882d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x251b285) (.leaf 0x17f88744391d5ce9a702)) (.leaf 0x127c9392e552c4732)) (.fork (.fork
      (.leaf 0x3446ad7) (.leaf 0xb76564e982cfb551aa410bc700)) (.leaf 0x10ee86b))) (.fork (.fork
      (.fork (.leaf 0x4eb4f4e741) (.leaf 0xa8b53e257d0de7a7)) (.leaf 0x1806b62)) (.fork (.fork
      (.leaf 0x5bd652b251) (.leaf 0x78d)) (.leaf
      (words [0x86c4342180eba757, 0x80eb6354aa9d90f2, 0xa0a2d6d0a67e33e9, 0xa56d12db94a994b4,
      0xd]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10da869) (.leaf
      (words [0x8643d39e70ec0701, 0x47e96f4b4a1b90d0, 0x197ecb63565aa7d, 0xaa4a5e50f27d8b53,
      0x9]))) (.leaf 0x719697b4b3)) (.fork (.fork (.leaf 0x297528a91d) (.leaf 0xa56ab450bc7a7))
      (.leaf 0x5bdeb274c68bfc4897b8bd25e42a7d0c87a7))) (.fork (.fork (.fork (.leaf 0x1dce087)
      (.leaf 0x106082b299929c836)) (.leaf 0x1958b9453e2590e680a3)) (.fork (.fork
      (.leaf 0x52b5a0acbf) (.leaf 0x1d83d9eca116c6adf568aa553668a744ea01ceb86da))
      (.leaf 0x56dab452bc72e)))) (.fork (.fork (.fork (.fork (.leaf 0x225b12b)
      (.leaf 0x19f6bfc56da5cd0ca79d)) (.leaf 0x16d8ae052a1a009b3)) (.fork (.fork
      (.leaf 0x52a55a2a95) (.leaf 0x5b56b955bba57cd595a0aa854a2a412cc95e43c2194e8e703))
      (.leaf 0xa63a1910bc7a7))) (.fork (.fork (.fork (.leaf 0x44d4eba72b)
      (.leaf 0x9c5ad815b695f3d39ce4db00a3)) (.leaf 0x3471a35d0f2f796c2adb)) (.fork (.fork
      (.leaf 0x52be4ff239) (.leaf 0x54aa6f52bc72e)) (.leaf 0x9b44d995149724b81d6ceae74d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x15b6ad5) (.leaf
      (words [0x7853a81d34e8c701, 0x23a8b04372184f2c, 0xd8d52a9bd4d9a571, 0x584e9a4f4cfe6022,
      0xcaac9d31a9894b2a, 0x7c6dda9db9eda75, 0x3b]))) (.leaf 0xa8653e29c9480805)) (.fork (.fork
      (.leaf 0x2e7d50ea41) (.leaf 0x71b0f4e761)) (.leaf 0x28fabfc5fb2a5151c879))) (.fork (.fork
      (.fork (.leaf 0x14ee72d) (.leaf 0xd9f9e34f066e3)) (.leaf 0x71bb6acc035ee2f497907a6)) (.fork
      (.fork (.leaf 0x529e2bf125) (.leaf 0x15326db)) (.leaf 0x16c4a814b925b12d09583d39cc8e540a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x295f4ad) (.leaf 0x125043c1d84e8672f))
      (.leaf 0x30197f8b63)) (.fork (.fork (.leaf 0x493577ab95)
      (.leaf 0xa57d2a56c29684b1a5790bc703)) (.leaf
      (words [0x95a43921a8f3a75a, 0x9f4bfc5b129c92c4, 0xd5a5272348b533f9, 0x765b4abb54b29ae4,
      0x1c63b])))) (.fork (.fork (.fork (.leaf 0x2a650d2805)
      (.leaf 0x45f22d11548a53fb1da8d06568a1b90c874c)) (.leaf 0x7f73fb1fd4fe8)) (.fork
      (.leaf 0x531675b353) (.leaf 0x14ad9cd4d4a6a0d015c4ad8d5009684ac1d84eae739))))))

/-- A part of `db6_13`. -/
def db6_13_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xee276f) (.leaf
      (words [0x94849f21e4f3a74d, 0x2d09664af25712a4, 0xa554829ac4d12661, 0xad4d599fcbfc568a,
      0xd9aead3129774b09, 0x15]))) (.leaf 0x575e983473)) (.fork (.fork (.leaf 0x52e5162861)
      (.leaf 0x1b4a685a1d0f4e746)) (.leaf
      (words [0x79c3cd1d6ce5c72c, 0x6c2aea4aca1d0f4e, 0x4aa240d0867f3305, 0xb8c5aa2d1134899c,
      0xcfae5564e73f2938, 0x1c6ddab5772bad5])))) (.fork (.fork (.fork (.leaf 0x369bb4b) (.leaf
      (words [0xa41452a0c0e5e085, 0x5aeaca53ea9c14ce, 0x709b80ca15c42b85, 0x9e3cc9db0e2a7123,
      0x81833417a000f427, 0xdfc65da8ecf651b2, 0x38]))) (.leaf 0xada5542a79514a80)) (.fork (.fork
      (.leaf 0x48bd96ecad) (.leaf 0x36a5b50d9ead8d36a804)) (.leaf 0x28facd55deaa410c0748)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1dc2edf)
      (.leaf 0x6d2f67f5b8685aff15b69be457a2990ea86e4302178e046d9)) (.leaf 0x89c44ba248959)) (.fork
      (.fork (.leaf 0x26eaa85) (.leaf 0xda6db8e97b39b8ba2b6d2be757))
      (.leaf 0x2dc6b955b1a5690f2860))) (.fork (.fork (.fork (.leaf 0x1ff6743) (.leaf
      (words [0x89b4379e9cf2e6db, 0x5aaad153ea57d162, 0xa564eaca35fead81, 0xa6ecf6ddd4a09d7c,
      0x1d81d]))) (.leaf 0xb74334d548874)) (.fork (.fork (.leaf 0x71962eb16b)
      (.leaf 0x2ddb4c4a5dd2c22e91376692ee95a2a954b4a578eb6756)) (.leaf 0xac9d1f68e2bb1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x14eea73) (.leaf 0x36a4c035fd27491747a2))
      (.leaf 0x760f6abb45)) (.fork (.fork (.leaf 0x29429b3) (.leaf 0x71b6bbf5cb9cd4da0f4e761))
      (.leaf 0x15d3664aa7953086b))) (.fork (.fork (.fork (.leaf 0x1fecdc66d9)
      (.leaf 0x4e6da14adb568a1e4e7272f)) (.leaf 0x2ded5dea6330193a29ac4d126612e09664ae254929093e))
      (.fork (.fork (.leaf 0x4ebe0cf003) (.leaf 0x14b2554aa550d6760)) (.leaf 0x4b41ce0e68732))))
      (.fork (.fork (.fork (.fork (.leaf 0x13869c24e0a70137e)
      (.leaf 0x2b9539b92848f2248d0a56da1e0e8c72f)) (.leaf 0x1910c832f4534488a)) (.fork (.fork
      (.leaf 0x370d726b6b) (.leaf 0x29874bd93c45d153ea8a54025c90bc757))
      (.leaf 0x5766ba35c19c8cd726ad11c5b12b695a2aa854aa5ccec20c2))) (.fork (.fork (.fork
      (.leaf 0x5bbcf4e75b) (.leaf 0xda6d71a4fb2798bec5ca2bd14a8a03b51b78ad14b4a1bcf4e735))
      (.leaf 0x8bd45c14e495a)) (.fork (.leaf 0x718e51b281)
      (.leaf 0x5b7273527e9282d895b696943ca1aceae74c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11608ae) (.leaf 0x1b56daa573d7f8b6356b2b51594807)) (.leaf 0x6d56bbf5b9)) (.fork
      (.fork (.leaf 0x1de694b) (.leaf
      (words [0x79c3c69d84e8e734, 0x2cc86e434a180f4e, 0x90d992ba7548a5cd, 0x59ce9a6ad35293d4,
      0x14c1a]))) (.leaf 0x16d5a632ff56c0a9f43a2190ec0756))) (.fork (.fork (.fork (.leaf 0x246e0a3)
      (.leaf 0x944c97180cbd15e32d855b6ad14b7a5a511a7a7)) (.leaf 0x3cc1e10ee07663a41cd0e540c0))
      (.fork (.fork (.leaf 0x38c6d0b) (.leaf 0x760767f5c1a57d29da0cb6354aa57923e74d))
      (.leaf 0xb762aa10f07a7)))) (.fork (.fork (.fork (.fork (.leaf 0x247b237) (.leaf 0x19f6adb))
      (.leaf 0x1a3ac9160295d27a2)) (.fork (.fork (.leaf 0x2d86aa9) (.leaf 0x15d954fa1ad0bc0c1))
      (.leaf 0x13a89cf34219fccb764d324150896c))) (.fork (.fork (.fork (.leaf 0x4a14f3a733)
      (.leaf 0x8baaff1552a8b4afa1e0f4e743)) (.leaf 0x52b10bc746)) (.fork (.fork
      (.leaf 0x574650b245) (.leaf 0x761)) (.leaf 0xb735b8e734c0356da1c8eae74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17bebd9)
      (.leaf 0x36a9b53d9fd6e2940d0b56a2b291748b04039e9cf1e702)) (.leaf 0x9ab48fa24c86d)) (.fork
      (.fork (.leaf 0x44ad536a73) (.leaf 0xf4e761)) (.leaf 0x1250685301d72ab635482a012ca879)))
      (.fork (.fork (.fork (.leaf 0x1b6e729) (.leaf 0x71b6b853958b5b0195b6ad14b9a564eac702))
      (.leaf 0xdcc6e132096d4829)) (.fork (.fork (.leaf 0x571e2cf12b)
      (.leaf 0x13a49c834015aea844b925b12c89624af2474f4672f)) (.leaf 0x52f651aaa954fa5a12cc79d))))
      (.fork (.fork (.fork (.fork (.leaf 0x2ba35cf) (.leaf 0x13a55b1a9c92de79d))
      (.leaf 0x13aa9d032dd50c96e)) (.fork (.fork (.leaf 0x2b72bb1) (.leaf 0x54fa8fd2be85e))
      (.leaf 0xe315b9edc56da8bf45ae26ed065fc2fd95b695e))) (.fork (.fork (.fork (.leaf 0x1ff6837)
      (.leaf 0x2d855a27a7)) (.leaf 0xd1f68f3471a36)) (.fork (.leaf 0x5b86727363)
      (.leaf 0x2958d065512a615288683b01d78e980c3))))))

/-- A part of `db6_13`. -/
def db6_13_68 : Bank ℕ :=
  .fork db6_13_66 db6_13_67

/-- A part of `db6_13`. -/
def db6_13_69 : Bank ℕ :=
  .fork db6_13_65 db6_13_68

/-- A part of `db6_13`. -/
def db6_13_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdca6e3) (.leaf 0x341980ebfd))
      (.leaf 0x6486753377)) (.fork (.fork (.leaf 0x246a861) (.leaf 0x2d850f07a7))
      (.leaf 0xac9b4119f4747))) (.fork (.fork (.fork (.leaf 0x2dc76dd)
      (.leaf 0x29714a09c7c8ea2f712489144714e689d)) (.leaf 0x180ac00337d32c87e)) (.fork (.fork
      (.leaf 0x68fd80ebdf) (.leaf 0x51c548285e))
      (.leaf 0x49e6475234655afd972ab6243c21c90d48644301d84ea274c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x193ac9b) (.leaf
      (words [0x8073ce9d34e046d9, 0x37a9b345821d10d4, 0xb6d59aa9f54aa721, 0x7f33f1808bfd570a,
      0x71b6dcf6e36]))) (.leaf 0x139693f4599a0c8a5)) (.fork (.fork (.leaf 0x48e5522a7d)
      (.leaf 0xbfb)) (.leaf 0xa3ed1cda16b955b1a1e50c074d))) (.fork (.fork (.fork (.leaf 0x1d9e72b)
      (.leaf 0x2ff17ee6022fe978a997)) (.leaf 0xb6956e99f49b3)) (.fork (.fork (.leaf 0x5b762cb133)
      (.leaf 0x2b7b3a489434015d6a98545a57d13a8783d19e3cea274d))
      (.leaf 0xb764da56c6a9f54aa57cf3a0a5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4b925c12dc96c) (.leaf 0x2734bf856dab4550095f3d39e68f2c702)) (.leaf 0x71b6bbb5cb))
      (.fork (.fork (.leaf 0x45ed3a695b) (.leaf
      (words [0x7a73cb9d24e7072f, 0x536a8a43721a50c0, 0x8f24752346652ec9, 0x56cd7a50528093d4,
      0xa]))) (.leaf 0x9ca4e292d873c))) (.fork (.fork (.fork (.leaf 0x13ab)
      (.leaf 0xc8ccdd16c4adb568a69511676f)) (.leaf 0xa5d529a9254888913bc9bb40a2)) (.fork (.fork
      (.leaf 0x45a5e72ed5) (.leaf 0xec0dbdedcf06482f415e03d018)) (.leaf 0x1514a8053b21b10c4807))))
      (.fork (.fork (.fork (.fork (.leaf 0x128294049fa4f927a)
      (.leaf 0xb755b86da75cb92334295b6aa94afa1a4ec2757)) (.leaf 0x11668ae2e252b472a)) (.fork (.fork
      (.leaf 0x3202ad1) (.leaf 0x21ad0bc760)) (.leaf 0xb6343a21a8eac74c))) (.fork (.fork (.fork
      (.leaf 0x4e2cf0673d) (.leaf 0xd0a545a9f12be7a7)) (.leaf 0xb6e5712958d04)) (.fork (.fork
      (.leaf 0x5ba650b24b) (.leaf 0x8a7)) (.leaf 0x125066ab2b56c6879)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x107a837) (.leaf 0x340153e96943721a0ec072f))
      (.leaf 0x6d5698f4a7)) (.fork (.fork (.leaf 0x6d4d17689d) (.leaf 0x1278601ad815a2969))
      (.leaf 0x21d50c885e))) (.fork (.fork (.fork (.leaf 0xe13)
      (.leaf 0x4d42018eeb6ee3419804a94542a194f4879a3a01cd8e580c3)) (.leaf 0x191cb7652f251905c085))
      (.fork (.fork (.leaf 0x274ecb7) (.leaf 0x295f12489134195a296843c1d80eac74d))
      (.leaf 0x41112a0838)))) (.fork (.fork (.fork (.fork (.leaf 0x222d114)
      (.leaf 0x52f694b3525fe2b6d5a29684af1e74e8e700)) (.leaf 0x9b04d5a698971)) (.fork (.fork
      (.leaf 0x2912a95) (.leaf 0x16e7ae552ca73f3668ba2b414ee968))
      (.leaf 0x1c6daef301972ab6354fa1e4eae748))) (.fork (.fork (.fork (.leaf 0x4484e9272b) (.leaf
      (words [0x78d3a19cb8e566db, 0x2be8a5432201cf4e, 0xd815b6acc53ea5bd, 0xb345fe2e310d6032,
      0x6db775b6a75339a9, 0x1c]))) (.leaf 0x6d53694cfb)) (.fork (.fork (.leaf 0x529e4ef23b)
      (.leaf 0xae352c952a756)) (.leaf 0x57266a8d015b12190f3a74d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1552aa5) (.leaf 0x38db6e7ae552ca6d32875b1aa7d52a79d))
      (.leaf 0x3a11ce0e5c6db)) (.fork (.fork (.leaf 0x2db54aaa41)
      (.leaf 0x26a93526602ea153ca9153b25b90be7a7)) (.leaf 0x57195aea91))) (.fork (.fork (.fork
      (.leaf 0x26f4f1a6e3) (.leaf 0xc0756dab454ee973)) (.leaf 0x644320cc045fd2f3d34488a)) (.fork
      (.fork (.leaf 0x4e862e3117) (.leaf 0xaecaa550dc6d8)) (.leaf 0x32b1728b63543a590e680a3))))
      (.fork (.fork (.fork (.fork (.leaf 0x28f947a) (.leaf
      (words [0x79c3a31d08e7c72e, 0x2d89654ad25650f0, 0xb39598a8454029f9, 0x4349422e2d0a56da,
      0xc69d44e2a6b93569, 0xe36f192b954]))) (.leaf 0x7a23cc1c0cdc86da)) (.fork (.fork
      (.leaf 0x48bd73eb95) (.leaf 0x295b27991bae9d2c8962)) (.leaf 0x4e2e4eaad056729f54e0a3e)))
      (.fork (.fork (.fork (.leaf 0x271d15e7fb)
      (.leaf 0x93cc8ea468b955b0ab5d5a2a7b43721a50748304131e9cf3a735)) (.leaf 0x916b2ad726b63))
      (.fork (.leaf 0x52c6737353) (.leaf 0xdaa5b62b8139a93fc8e59fcb6256da5a50c0748))))))

/-- A part of `db6_13`. -/
def db6_13_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b01d78eb875a)
      (.leaf 0x52f1a02a9f4b4a1b90d0760)) (.leaf 0x56f694b473)) (.fork (.fork (.leaf 0x27268a7)
      (.leaf 0x15de6802d8d53ea9054721e50c0748)) (.leaf 0x2def4c6a5e45fd7ecbdc5e92f2153e7a7)))
      (.fork (.fork (.fork (.leaf 0x346ba2f) (.leaf 0x4181932c965fba99929c836))
      (.leaf 0x128a93b498a4b124491d3b79b8c0a5)) (.fork (.fork (.leaf 0x44ad996ca3)
      (.leaf 0x6d4367b4a85b1a6d523e804)) (.leaf 0x367b6e2b6d4e5271736867d21a90c0752)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1bbadd9) (.leaf 0xe3352b68e6d0a5feafd91728af43aa194f4e796))
      (.leaf 0xaa254c2a3947c91f)) (.fork (.fork (.leaf 0x4d4d52aa89)
      (.leaf 0x5bdeb954ad6852a69480875434a178f1a702)) (.leaf 0xb955b1a1e50c074d))) (.fork (.fork
      (.fork (.leaf 0x1fda72d) (.leaf 0x4a26484cfa6562e5153c9634372190f4e79c39c1cd4e5c702))
      (.leaf 0x1c48c87)) (.fork (.fork (.leaf 0x6d562fb161) (.leaf 0x15d5ae32a54eac750))
      (.leaf 0xdab33f180eacc45d9e98f08700))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1482a3f)
      (.leaf 0x49fa4e8c045fd2e4d2c8734)) (.leaf 0x63e6fc37d7)) (.fork (.fork (.leaf 0x4e2d36696d)
      (.leaf 0x1c6daef9e9cec2743)) (.leaf 0x15d3a5eca2250d284928493a48c965))) (.fork (.fork (.fork
      (.leaf 0x322e0df) (.leaf 0x2736d0b56dab454ee0a3))
      (.leaf 0x26c53589a732d17389ac4d126612de9664ae254929093e)) (.fork (.fork (.leaf 0x4e46093003)
      (.leaf 0x21b8ec0756)) (.leaf 0x2dc76d39cdcd9a6babbb56da6b13449984a9252127c74d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x26bf35d) (.leaf 0xa5dc9f24e524e9222a012d07a7))
      (.leaf 0x16dcb692ef50e475a)) (.fork (.fork (.leaf 0x334d776b61)
      (.leaf 0x2dd95c0add56e28e739094649fa27312f5d3ab5d522a864ac2178e90734))
      (.leaf 0x54229e94e0a3e))) (.fork (.fork (.fork (.leaf 0x575cf4e753) (.leaf
      (words [0x7a73ce1d20e5e6d9, 0x4ee95943aa18100a, 0x4716c2ad154829ed, 0x2248fa2fb1728904,
      0xd6ae752b25272799, 0x369b5]))) (.leaf 0x15acacc520a74523a8bb)) (.fork (.leaf 0x6d5652f277)
      (.leaf 0x5b7295328393f49416c4ad04b625a50f28683ab9d30e8672b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x112a891) (.leaf 0xae7ad8d5b6ace56521a90c8860)) (.leaf 0x6d2ebab5b9))
      (.fork (.fork (.leaf 0x1936955) (.leaf
      (words [0x8603d39e70e8e734, 0x522968453a1b90d2, 0xd4a484cca5d92e9d, 0xefd7469834b39ab4,
      0x1c65a]))) (.leaf 0x16f7a6345fe244bdc5e92f2153e7a7))) (.fork (.fork (.fork (.leaf 0x228a0e1)
      (.leaf 0x92e25bd2b288b)) (.leaf 0xd0456a26f114878c)) (.fork (.fork (.leaf 0x368acfb)
      (.leaf 0xe37d76197eb635682a6152a91f44ea010f42749)) (.leaf 0x22c2ad7568a9c12bc95a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x117e8be45ea2f1176) (.leaf 0x33ed5b686f))
      (.leaf 0x126e93249694f6738)) (.fork (.fork (.leaf 0x573d5bea99) (.leaf 0x13669ae4d492e4970))
      (.leaf 0x117a8b834219fcca164d32414e495a))) (.fork (.fork (.fork (.leaf 0x4944ec2739)
      (.leaf 0x8b0b401552a714afa1910748303d39e74e7272b))
      (.leaf 0xb785ba2dccd0867f3269920c865b0a9050e8760)) (.fork (.fork (.leaf 0x57064f3247)
      (.leaf 0x753)) (.leaf 0x17f88744391d68eae74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5ea2f497a0bce) (.leaf 0x36a9b53d9fd6e2940d0b56dab515948ba458201cf4e702))
      (.leaf 0x26b12408943321760869)) (.fork (.fork (.leaf 0x41655c2a69)
      (.leaf 0x273f3669af4d6a48cbb15b02a5550e9684b321bcec272e))
      (.leaf 0xe36d6ee75d28293cc941a14c065caad8d5a0a9e53e29e90f2738))) (.fork (.fork (.fork
      (.leaf 0x332cea6703) (.leaf 0x48bd72ab63)) (.leaf 0xfe87682e214e072f)) (.fork (.fork
      (.leaf 0x56fe2bf12d) (.leaf 0x2978d0054c1e8ceb46e2)) (.leaf 0x9b44d9a6a896f3ad9d5ce8073e))))
      (.fork (.fork (.fork (.fork (.leaf 0x2b8f5c3) (.leaf 0x9c5c575956b6256dab412d0733))
      (.leaf 0x129694632ad500968)) (.fork (.fork (.leaf 0x51f577aba9) (.leaf 0x28fd0bc761))
      (.leaf 0x54525c8f4e79d))) (.fork (.fork (.fork (.leaf 0x3b1d06e82d)
      (.leaf 0xb61568aa7d0f07a7)) (.leaf 0x52f29754b8)) (.fork (.leaf 0x577675b35f)
      (.leaf 0x5baadad3689b145f9e0cdee6692ee95529724af21e10e679d))))))

/-- A part of `db6_13`. -/
def db6_13_72 : Bank ℕ :=
  .fork db6_13_70 db6_13_71

/-- A part of `db6_13`. -/
def db6_13_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe8273d)
      (.leaf 0xae552ca6ccd0a551aa054eea3e)) (.leaf 0x717e73f395)) (.fork (.fork (.leaf 0x250a8af)
      (.leaf 0x16f7aee574a2fd123669b0195b6a9f43c9e9ceae0c1)) (.leaf 0xacab355752b61))) (.fork
      (.fork (.fork (.leaf 0x1804c016002ffd7fc) (.leaf
      (words [0x7973a19cd4e020a2, 0x4e69c74b4a1e0f4e, 0xff55aaad1545aa01, 0xb3c585a0cd006512,
      0x49a534e6271f2818, 0xec1f1976abb]))) (.leaf 0x6d3b688cff)) (.fork (.fork (.leaf 0x1c6ac89)
      (.leaf 0xdabdb52952cfc54d290113a807)) (.leaf 0x93f49d12c8734)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a02cfb) (.leaf 0xb7bdb9edc717e67f30195b6aa855125790f28723ae9d5ce9a702))
      (.leaf 0x13ae94b45f980c8bb)) (.fork (.fork (.leaf 0x24cea7b)
      (.leaf 0x5bc6dd56d6aedd756b8f35c92248f96c4ada568aaa553296943c21ccec20c1))
      (.leaf 0x252116b67f3269920adb5682a50e500c0))) (.fork (.fork (.fork (.leaf 0x1dee751)
      (.leaf 0x9cd45ada14adb4372190f4e79d)) (.leaf 0x9c62e752dc73e)) (.fork (.fork
      (.leaf 0x600e2e7143) (.leaf 0x576553075a)) (.leaf 0x2ba95cea60d2f1550878))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x134a9a1) (.leaf 0x5b72da4c045fd2ef50e475a))
      (.leaf 0x718edcf6db)) (.fork (.fork (.leaf 0x49cd366963) (.leaf 0x16db))
      (.leaf 0x38c56f7b6e5b6a5051396853421a08a8b))) (.fork (.fork (.fork (.leaf 0x2b9e0c1)
      (.leaf 0x324591cbfc2f515a279c)) (.leaf 0x1b9cdc46dd32116d889444522010ec86c43120e9060829))
      (.fork (.fork (.leaf 0x6d2de8af2f) (.leaf 0xb63)) (.leaf 0xb6ed72a7313639a84d39a14742))))
      (.fork (.fork (.fork (.fork (.leaf 0x2527291) (.leaf 0x56f1a0e86e4351d58ea4701))
      (.leaf 0x139a9c82e7d2e4742)) (.fork (.fork (.leaf 0x717d5bead5) (.leaf 0xe32ce96720972))
      (.leaf 0x16eab6edb59a0cd046692ee95a2aa94399d84e7072e))) (.fork (.fork (.fork
      (.leaf 0x52bcf1e749) (.leaf 0x29f12be7a7)) (.leaf 0x21e10dc864)) (.fork (.fork
      (.leaf 0x68fe52f26f) (.leaf 0x9b4)) (.leaf 0x5b8e7352825b1ab6d0f2757)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10f2873) (.leaf 0x17eca9f4b4a1b90d08643d39e70ec072e))
      (.leaf 0x5b56b73593)) (.fork (.fork (.leaf 0x2b2d36691d)
      (.leaf 0x16ecb6a5706982bfc5d3a5992b88653d39e74ec2756)) (.leaf 0x11788b5ad815b672e))) (.fork
      (.fork (.fork (.leaf 0x1fe20a3) (.leaf 0x1927c8864199d2c075fba679114886))
      (.leaf 0x1990bb054c21a0ea00c1)) (.fork (.fork (.leaf 0x570da16ccb) (.leaf
      (words [0x95e44e9e84ea66e5, 0x14ef25b1ab4537e, 0x29e93949292248fa, 0x32d756b8b4c4a585,
      0x1d81e]))) (.leaf 0x56dab452d0738)))) (.fork (.fork (.fork (.fork (.leaf 0x2273137)
      (.leaf 0x36895daae056f698cd005fead85552a414352190eb875a)) (.leaf 0x16deae352b9a0c9bf)) (.fork
      (.fork (.leaf 0x2b36a99) (.leaf 0x1b4dae5d2f68e735a9ab4d4a2e916a682ad855b6a90520a5cd0c0748))
      (.leaf 0x1d80eac74c))) (.fork (.fork (.fork (.leaf 0x45c4f3272b)
      (.leaf 0x4ea673f3635fcae75548aa2)) (.leaf 0x347fa1e603afdd6c2adb)) (.fork (.fork
      (.leaf 0x52ee51723b) (.leaf 0x9ad2a552d095e))
      (.leaf 0x5b8e7352518bf45aa2c295e3ab9d34e86703))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16dab6b) (.leaf 0x36a75dcaeb571ab88a9e45ca1a8f4e757)) (.leaf 0xee876f3b5192082d))
      (.fork (.fork (.leaf 0x1a02acf) (.leaf 0x5b8a6d12468bf2e55712aa45512a6d500a764b49e9cec20a5))
      (.leaf 0x1273928491da14b955b1aa552d2879))) (.fork (.fork (.fork (.leaf 0x153e755)
      (.leaf 0x572e50727592025a50d4752)) (.leaf 0x275139e68433f996ac9a648321950896c)) (.fork (.fork
      (.leaf 0x52e62e3121) (.leaf
      (words [0x95a43c1e8ce9a6e3, 0x5b6acd54aa6f52bc, 0xe6e50927a8b04481, 0xa55b8e9634a69d24,
      0x38d3b4dd]))) (.leaf 0x104b)))) (.fork (.fork (.fork (.fork (.leaf 0x297b4bb)
      (.leaf 0x9d249f9804bfc5b1aa012be87843a9e74eac74d)) (.leaf 0x3d19e78c91)) (.fork (.fork
      (.leaf 0x4a45802b93) (.leaf 0x2952b6355425a10bc761)) (.leaf
      (words [0x872437a1a8ec26e3, 0x6c4ad05672a55136, 0x4719fccfc67d301d, 0x57c9e246916a8b04,
      0x6d26da55d9a])))) (.fork (.fork (.fork (.leaf 0x2b7d15e805) (.leaf 0x5b0ab415167a7))
      (.leaf 0x89c44da269132)) (.fork (.leaf 0x56fe71f35d)
      (.leaf 0x16e3a56d2a56c6ad055421e10ea757))))))

/-- A part of `db6_13`. -/
def db6_13_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799)
      (.leaf 0x52e1a00a9f43a21a0ec074c)) (.leaf 0x5bbe98347d)) (.fork (.fork (.leaf 0x571d14e86b)
      (.leaf 0x38d3b559d74e9a5252788b02b4513a738)) (.leaf 0xcfa5b12a7d0f0760))) (.fork (.fork
      (.fork (.leaf 0x38cbc5f) (.leaf
      (words [0x8a544ea0c104c78f, 0x50aa7d520a6cd162, 0x3ed7eeae156d2b29, 0x6c3b51c54e246e03,
      0x4279e3ca1dd0ee27, 0xb50007fd3fc1fd8f, 0x5672328d940c17a0, 0x6d47697b3d9d7ce])))
      (.leaf 0xb7a5b82d996c29b3493a03cf06)) (.fork (.fork (.leaf 0x49d59facad)
      (.leaf 0x36a3b3daecad8d36a804)) (.leaf 0x5b8a4f9272928c8dd9f4c0254f2a010ca747)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1e9af49) (.leaf 0x3419a08c06570ab5d5a28af432a01ce046d9))
      (.leaf 0x249924291c32b1728963)) (.fork (.fork (.leaf 0x4e2d596a85)
      (.leaf 0x14bda57c5d5a0acc15b0ab6d520865)) (.leaf 0x9d24a1a2f4cfa655ae755a0ace543a5b92c4958)))
      (.fork (.fork (.fork (.leaf 0x202a757)
      (.leaf 0x3b033af9aa4a562c2ca35b02bad5a29d14afa29d0dc7a73ce1e5ce726db)) (.leaf 0x3688cff))
      (.fork (.fork (.leaf 0x4d6648322d) (.leaf 0x1b4bb76d3129774b089b3349774ad154aa5cceb6756))
      (.leaf 0x2b92cfa5b12aa10c80c1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1516a85)
      (.leaf 0x68fb479a38)) (.leaf 0x2010ef06ec2ea1520747)) (.fork (.fork (.leaf 0x2bae9d1)
      (.leaf 0x5b4ab955c8ae133e90e475a)) (.leaf 0x3695b44b74db56952d07664afd953c86e))) (.fork
      (.fork (.fork (.leaf 0x226cf066d9)
      (.leaf 0x572a73727e93d493a4992488b2b42980cadb568a5b52b67573a41d0ce5e702))
      (.leaf 0x24fd2746022fe97b8bd25e42e4d2c8734)) (.fork (.fork (.leaf 0x48b622b10b)
      (.leaf 0xb7634010dc75b)) (.leaf 0x13a493f49d17f8b624b21e8ce58728)))) (.fork (.fork (.fork
      (.fork (.leaf 0x272338f) (.leaf 0x9434a0e4a0adb540256d0f074d))
      (.leaf 0x38bdb465fca71915c796)) (.fork (.fork (.leaf 0x415d7eeb7f)
      (.leaf 0x4a322f6b6056a2b4550c969)) (.leaf 0xae0c9e16c486a4342190ec274c))) (.fork (.fork
      (.fork (.leaf 0x5f8cef6767)
      (.leaf 0x273528393ac939a14b6156daa7d508a804b62564f4e79c3a19cf0e660a2)) (.leaf 0x2aa553ea95))
      (.fork (.leaf 0x71b652b281) (.leaf 0x16e39cd2b6d0f2757)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1296947) (.leaf 0xae7d72e73512489134297eca8653ea5b92b87a7))
      (.leaf 0x718ebab5c3)) (.fork (.fork (.leaf 0x223a959) (.leaf
      (words [0x7a73ce1d84e986db, 0x55297243721a50c0, 0xa0a24511c6652ec9, 0x755b5abbf5d1a52c,
      0xb]))) (.leaf 0x8bf45d14ec95e))) (.fork (.fork (.fork (.leaf 0x24e20a5)
      (.leaf 0x3231910673af455a288d)) (.leaf 0xad054a29d81800a2)) (.fork (.fork
      (.leaf 0x45d5c5adbf) (.leaf 0x16c6ad0548226d00a749)) (.leaf 0x48fa2e500a7fb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x248b243) (.leaf 0x1a00adb4b925a50dc79d)) (.leaf 0x2b695a0a3f)) (.fork
      (.fork (.leaf 0x5b755aaaa3) (.leaf 0x15d954fa5790d685e))
      (.leaf 0x1922c8c34219fcce764d3241340888))) (.fork (.fork (.fork (.leaf 0x4d3ce8e73d)
      (.leaf 0x5fe2a2d2be7a7)) (.leaf 0xaec5739530868)) (.fork (.fork (.leaf 0x577652f245)
      (.leaf 0x14a5)) (.leaf 0x2dc739a56d9d70eae74d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x17fabfb) (.leaf 0x5bb16c68694321e98ea46d9)) (.leaf 0x9b44942270875)) (.fork (.fork
      (.leaf 0x2282a77) (.leaf 0x71b6bac7a7)) (.leaf 0x4e2a4e4cfa))) (.fork (.fork (.fork
      (.leaf 0x1ba2743) (.leaf 0x2b6d5a2973)) (.leaf 0x9c549c99f489b)) (.fork (.fork
      (.leaf 0x57362e712f) (.leaf 0x7182dbb3a456baa613a29b54b924750f07a33a89d34dc60c1))
      (.leaf 0x36936d4a5ece2e52d28292348f1a14cfc67d2a7d2d095f43ca1b0f3a757)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2bb75d9) (.leaf 0xd9eb419a08b63568a1a90c8749)) (.leaf 0x15d8ae73325530868))
      (.fork (.fork (.leaf 0x2db6bbb) (.leaf 0xba954fa5a52bc85e)) (.leaf 0x24f0b624352190eac74c)))
      (.fork (.fork (.fork (.leaf 0x223a861) (.leaf 0x67d2d890e80c1)) (.leaf 0xadd33f553ea95))
      (.fork (.leaf 0x5bc6753363) (.leaf 0x52f153e86e4341e70ec074d))))))

/-- A part of `db6_13`. -/
def db6_13_75 : Bank ℕ :=
  .fork db6_13_73 db6_13_74

/-- A part of `db6_13`. -/
def db6_13_76 : Bank ℕ :=
  .fork db6_13_72 db6_13_75

/-- A part of `db6_13`. -/
def db6_13_77 : Bank ℕ :=
  .fork db6_13_69 db6_13_76

/-- A part of `db6_13`. -/
def db6_13_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf
      (words [0x9483ce9d5ce9273c, 0x3309704b325712a4, 0xff5514a404d62689, 0xd44e9a73734e683a,
      0x16f69]))) (.leaf 0x644e73737d)) (.fork (.fork (.leaf 0x22b289d)
      (.leaf 0x16c2aa943c21c8f4e756)) (.leaf 0x116a89c3429716aa554faa550f275d))) (.fork (.fork
      (.fork (.leaf 0x2db36d7) (.leaf 0x250d2788bf4585a16ad5568a5a4e640a3))
      (.leaf 0x1808bff337532887c)) (.fork (.fork (.leaf 0x648d806bd1) (.leaf 0x54fa5a10bc75b))
      (.leaf 0xe2fed536a5b4bb7bdbb2dcd6d945ca1d4ff46d8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1926c8f) (.leaf 0xb7652f159aaa5434201cf4e79d)) (.leaf 0x138a93945699f489d)) (.fork
      (.fork (.leaf 0x45ed5d6a73) (.leaf 0xbfd)) (.leaf 0x5b4eb813a89c74d8e69ccfd65baa45508742)))
      (.fork (.fork (.fork (.leaf 0x1c4a79d) (.leaf 0x648f2219066022fe97a888a))
      (.leaf 0x4d826ac971)) (.fork (.fork (.leaf 0x5b5e2bf137) (.leaf
      (words [0x9724b62474f4674d, 0x77aaeb56baa61508, 0x4a224d10d6803355, 0xded29e7493908964,
      0x71bedb35d5a]))) (.leaf 0x9cd4e412e4742))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12d2963) (.leaf 0x2bb95daaeb4eba7593a69acc91e2fcc06)) (.leaf 0x71b6bbb5c9)) (.fork
      (.fork (.leaf 0x459537a959) (.leaf 0x9412a390bc7a7))
      (.leaf 0x2def6e794345f995ac065fb29e92c4879))) (.fork (.fork (.fork (.leaf 0x1383)
      (.leaf 0x13816799cc8e50703)) (.leaf 0x129494049b24c524e7fb3b781840a3)) (.fork (.fork
      (.leaf 0x410de56ec7) (.leaf 0x531296116a8053bc96c6ad154aa6fcf420a5))
      (.leaf 0x4ea273cd0867f32dd50896c)))) (.fork (.fork (.fork (.fork (.leaf 0x24ef273)
      (.leaf 0x38c7b4dae5d30e97b4ad946c9fa47d23867f32fd762adb54da194f3a732))
      (.leaf 0x10528242dfd2a883c)) (.fork (.fork (.leaf 0x2ffaadf) (.leaf 0xcd24b9a1ad0bc761))
      (.leaf 0xb6343a21c90d486442f1e98eae74d))) (.fork (.fork (.fork (.leaf 0x4ddcede73d)
      (.leaf 0xae7ca1e48c86f)) (.leaf 0xb76d739392761)) (.fork (.fork (.leaf 0x5b8650724f)
      (.leaf 0xd05)) (.leaf 0x16e39cd2b6ceae74d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x41920c105c82c) (.leaf 0x51cd996bb3)) (.leaf 0x6d3697b4a9)) (.fork (.fork
      (.leaf 0x6cfd14e89d) (.leaf 0x6032b44f4e756)) (.leaf
      (words [0x8603d39e70e90702, 0x522a3f4aca1d10e4, 0x3f97ecb635682b39, 0xb545a2271136683b,
      0xc0adf56e2b271718, 0x16f0aee575ab955])))) (.fork (.fork (.fork (.leaf 0x1b860a3)
      (.leaf 0x297d4aaa41)) (.leaf 0x16c0700)) (.fork (.fork (.leaf 0x4d8d9a6cb5)
      (.leaf 0x1473895c489536a955381d4ce9a728)) (.leaf 0x1a3068433f9354892)))) (.fork (.fork (.fork
      (.fork (.leaf 0x105c82d41620ad054) (.leaf 0x1fe8e046d9)) (.leaf 0x9b44d7a6a896d)) (.fork
      (.fork (.leaf 0x51f554aa91) (.leaf 0xe34b3f947e9624af25712b07a1))
      (.leaf 0x16f7b7a5bbadcf3669b0494626ccb76513019714b6054faa54eba757))) (.fork (.fork (.fork
      (.leaf 0x442ce66729) (.leaf 0x298f17f8b8a57d0c87a7))
      (.leaf 0x1c60683b3f9934c906432b5937c8a6)) (.fork (.fork (.leaf 0x51ce47f23d)
      (.leaf 0xe31dbb6dbb5cbaddca3627113266925890de75b))
      (.leaf 0xb694d5269ccfa5b126b13449984b3257129093e3ad9d5ce800a3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x153ea9b) (.leaf 0x252728667f300d47e962)) (.leaf 0x73e39a1ca8e046d9))
      (.fork (.fork (.leaf 0x71853929bf) (.leaf 0xe36db8abbf3af54caa4551497342f9e9cf2e753))
      (.leaf 0x2b954b29b4ca09a14a77))) (.fork (.fork (.fork (.leaf 0x25b4e7a6e3)
      (.leaf 0x56dab454ee95f)) (.leaf 0x2db96d26022fe97b8bd25e42ef50e475a)) (.fork (.fork
      (.leaf 0x4a4e2f710d) (.leaf 0xd9fd301552a9543c21a8eb86d8))
      (.leaf 0x760f8c6d0a5b1ab7d2be7a63d21e74db20a3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x275b3a9) (.leaf 0x274538e9282fe17ecadb5542a2d2de9593d39d58e9a743))
      (.leaf 0x38d5b52603a7491747a2)) (.fork (.fork (.leaf 0x45c57f2b8b)
      (.leaf 0x29531615b1aaa15229684afa178e92701))
      (.leaf 0x3695b44aecd2a59fccfc67d2d8951c87843921a8f4e761))) (.fork (.fork (.fork
      (.leaf 0x26cd1367fb) (.leaf 0x147393cc8ea468b61568a9ed0f08724371e9cf3a735))
      (.leaf 0x2e55716b63)) (.fork (.leaf 0x52a671f353) (.leaf 0x9c8c5719f8cfa))))))

/-- A part of `db6_13`. -/
def db6_13_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeaa751) (.leaf 0x2978aa254fa1b90d0760))
      (.leaf 0x760675339f)) (.fork (.fork (.leaf 0x26e2883) (.leaf 0xbfd56da1e4f4e757)) (.leaf
      (words [0x85e3d39d6ce060c1, 0x7a4bc85b0aa9153e, 0x2fd802bfa5fb2f71, 0xb544e2244d066803,
      0xa9949c8ea46917f8, 0xd36e3aeb531a9794, 0x38])))) (.fork (.fork (.fork (.leaf 0x324b921)
      (.leaf 0xda89e8cf0a6db)) (.leaf 0xec02ba13a08b8)) (.fork (.fork (.leaf 0x443595aca3)
      (.leaf 0xd9ed2c29514a05b1a71d23e8a74021d4ce9a6db))
      (.leaf 0x2dd96ccb6157527353949b1c93a47b12580f3c19a0ab6154f28f90dc757)))) (.fork (.fork (.fork
      (.fork (.leaf 0xdbe6de36e9b70db6) (.leaf 0x36a8cfe4df26d123a8ba4582190e046d9))
      (.leaf 0x43c21b90c87fd)) (.fork (.fork (.leaf 0x4a255c2a7d)
      (.leaf 0x5bb2da95c1a61340559a860)) (.leaf 0x56568e6bb3))) (.fork (.fork (.fork
      (.leaf 0x1e8679d) (.leaf 0x16f4b71c5ad6c6ad0551257d0f07a7)) (.leaf 0x1b52600a7491747a2))
      (.fork (.fork (.leaf 0x6d362eb161) (.leaf 0x1b3faead7069894afa53c4e1a00ada56a2a552bc756))
      (.leaf 0x6cfd37e8a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13909c6)
      (.leaf 0x129094333f94f4962)) (.leaf 0x71b6deb6e3)) (.fork (.fork (.leaf 0x26ba973)
      (.leaf 0xe36dbbadc55c8ae14e6e6ccbbb5d99e9cec2743)) (.leaf
      (words [0x9524322180f4e75d, 0x53e9ac4b825992b8, 0x19776b8a5b1aa95, 0x4b4a0a26cef66ef3,
      0xdeadd530a75d3699, 0x15])))) (.fork (.fork (.fork (.leaf 0x17ff)
      (.leaf 0x9cdc9fe4f2c0756dab452e40a3)) (.leaf 0xd0867f3269920c864e9272123c7fc)) (.fork (.fork
      (.leaf 0x4a060a6ff7) (.leaf 0x4e9a7251727fd)) (.leaf 0x150ca7c53929010d886241d20c104c807))))
      (.fork (.fork (.fork (.fork (.leaf 0x26bb359) (.leaf
      (words [0x8723d39d74e9a701, 0x3449984a9252127c, 0xe4d5b6aa855126b1, 0x71db4e97739b9b32,
      0xb]))) (.leaf 0x15caae02ecd0dc756)) (.fork (.fork (.leaf 0x32fd74eb61)
      (.leaf 0x4d8a2cd1656692ee9546a8053f25a12b085e)) (.leaf 0x12e6969))) (.fork (.fork (.fork
      (.leaf 0x5744f32753) (.leaf 0x24feb6154225b12c8962)) (.leaf 0x564e8e2cc9)) (.fork
      (.leaf 0x6d3651b279)
      (.leaf 0x2db94a49cd4e4271927e92833f17f4b6356daa4150096343ca1aceae72b)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1116889) (.leaf 0x1c68e2f6d4da0ead445c9fecdca6d9))
      (.leaf 0x5bbebb3595)) (.fork (.fork (.leaf 0x190e941)
      (.leaf 0x2bbf4c194a4a3a48924291f48dd992ba753d2588e640a5))
      (.leaf 0x16f7acad2f62ff1225feaf717a4bc85b02a7d0d07a7))) (.fork (.fork (.fork
      (.leaf 0x224e0c3) (.leaf 0xc045fe1794ad1)) (.leaf 0x2f7935c896)) (.fork (.fork
      (.leaf 0x5f859e2cdd) (.leaf 0x718f6af6e7aecd2a5a14cfc5b1ab6d52a89d4039e84ea474c))
      (.leaf 0x196eb9d5c529c92b472a)))) (.fork (.fork (.fork (.fork (.leaf 0x22d7167)
      (.leaf 0x19f6bfc56da5cd0de79d)) (.leaf 0x16f2aed53098049d3)) (.fork (.fork
      (.leaf 0x57055a2a9f) (.leaf 0x2bb8a9f435a178eae0c1))
      (.leaf 0xb7bdb9e9733669b04a5a51b12288e30197f0bf654aa9c115e74d))) (.fork (.fork (.fork
      (.leaf 0x4914eaa739) (.leaf 0x8bcaa2d2be7a7)) (.leaf 0xbfc2f295a2995)) (.fork (.fork
      (.leaf 0x56f64eb243) (.leaf 0x15da)) (.leaf 0x16e39cd49315b6a8a4b49d5ce9a0a5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x5e52f2178cbc4)
      (.leaf 0xec1f1876a74c6a59341d806a9045ca2950be748)) (.leaf 0x9aa48f2248861)) (.fork (.fork
      (.leaf 0x3cdd5aea5f) (.leaf 0x4d6a48f17e5d8a9dcf4e761))
      (.leaf 0x5bdab83296946c942488d0a6032e556c6a9f54021e4f38753))) (.fork (.fork (.fork
      (.leaf 0x32dce7e703) (.leaf 0x273528794149fa45ad0b6032b6d5a2973))
      (.leaf 0x3475a3068433f99e6c9a6483219354892)) (.fork (.fork (.leaf 0x564e267129)
      (.leaf 0xe34dbdda00a9b54aa1a8f46752)) (.leaf 0x15d4a592fdd552a9543a21a10c8757)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2b7f5bd) (.leaf 0x899b285712b63)) (.leaf 0x117a8b8328d4e495a))
      (.fork (.fork (.leaf 0x4ea5802b9d) (.leaf 0x2b815baa5ed1ce6bd12e5d9aa690bc761))
      (.leaf 0x5baadad6c2b5c45a9a14bf64af9e9cf3a761))) (.fork (.fork (.fork (.leaf 0x193a83b)
      (.leaf 0x16c2ad154525c92bc79c)) (.leaf 0x9d74eb27513a6)) (.fork (.leaf 0x575674b35f)
      (.leaf 0x5b719f68723b01d78eb4703))))))

/-- A part of `db6_13`. -/
def db6_13_80 : Bank ℕ :=
  .fork db6_13_78 db6_13_79

/-- A part of `db6_13`. -/
def db6_13_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe6e735)
      (.leaf 0x45aa2c910b6552e495a29724b825b8f4e79d)) (.leaf 0x6d5674f391)) (.fork (.fork
      (.leaf 0x24c688d) (.leaf
      (words [0x85f3d39d08e700c0, 0x750b8a56daa450f2, 0x5aa2491206603289, 0x5ed2ce50127e9284,
      0x2dbb5c9a]))) (.leaf 0x5bdeb2739f8bfc5ad97ea9f4302178f4e0c3))) (.fork (.fork (.fork
      (.leaf 0x2def6f5) (.leaf 0xda4d2a294d4a068033f57faad143c2194f4e701))
      (.leaf 0x36a1b4667eab2936489a)) (.fork (.fork (.leaf 0x760d806bf9)
      (.leaf 0x369b5daae8d2c9a14b63)) (.leaf 0x274128668433f96c4a7a4b425892bc79d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19e4cf0) (.leaf 0x38db3a668533f180cbf8574ab8559a9c74af9e64e046e5))
      (.leaf 0x13aa94945e98048b9)) (.fork (.fork (.leaf 0x24baa7b) (.leaf 0x135e9a9aaa52e0761))
      (.leaf 0x89c44ba24895c))) (.fork (.fork (.fork (.leaf 0x1dda747)
      (.leaf 0x4e82718c0254029c12b079d)) (.leaf 0x8222dfd2a0838)) (.fork (.fork
      (.leaf 0x5bc62f3133) (.leaf 0x16ddaded2c2270d0054c274537a91d43c1e8cea274d))
      (.leaf 0x15caae052a17f8b6254faa550f0761))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1336999) (.leaf 0x275139e67f32dd50896c)) (.leaf 0x6d56deb6d7)) (.fork (.fork
      (.leaf 0x24a2967) (.leaf 0x2dc16da4372178f4e761)) (.leaf 0xac9b34d776b63))) (.fork (.fork
      (.fork (.leaf 0x2b5e0c1) (.leaf 0xc8cce92518bd156dab452d079d))
      (.leaf 0x2a29500a7643b21b10c4807)) (.fork (.fork (.leaf 0x4ebde9eeeb) (.leaf 0x2d8d5bc7fb))
      (.leaf 0x252128668433f94f4962)))) (.fork (.fork (.fork (.fork (.leaf 0x2517289)
      (.leaf 0x1c63b69d756b2716a68533497f2adb54faa552a48794349d4ce9a701))
      (.leaf 0x13969c62e752dc73e)) (.fork (.fork (.leaf 0x346eaeb)
      (.leaf 0x5b86ba95bda5ece426c535d6692ee95acaa3548aa1137a9694af229d0bc7a3))
      (.leaf 0x5baadbb6d69b43419a08cd25dd2e4d5a2aa94b421ccec2738))) (.fork (.fork (.fork
      (.leaf 0x51eceb6747) (.leaf 0x71b295317b8b0afd95a295f4371e9cf3879a))
      (.leaf 0x24a124e91d44e15528784322178ff6742)) (.fork (.fork (.leaf 0x646651b25d)
      (.leaf 0x784)) (.leaf 0xda9dbc6dc717c8b5c4d9806adb552a8fd2bc7a7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x10de86d) (.leaf 0x15cf9cfcd7a6b9356)) (.leaf 0x71b698b4b3))
      (.fork (.fork (.leaf 0x29ed2c691d) (.leaf 0xa5dab450be7a7))
      (.leaf 0x5bdeb2b4bd54fa1e10c8760))) (.fork (.fork (.fork (.leaf 0x1e6e087)
      (.leaf 0x4e2a2fcb6354525bd2d272a)) (.leaf 0xcb45ce2a112d873c)) (.fork (.fork
      (.leaf 0x56ed9f6cc9) (.leaf 0xda96cf56c6804)) (.leaf 0xda4a7251627fb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x226f133) (.leaf 0x67dab6d0ca757)) (.leaf 0x16dcae252b1a089bd)) (.fork (.fork
      (.leaf 0x52e55c2a91) (.leaf 0x369b6eaae5b4057f2b6356daaa5520a3f4afa1d50ca7a1))
      (.leaf 0x2bbcc065caad8d2d2879))) (.fork (.fork (.fork (.leaf 0x4574f0a72b)
      (.leaf 0x5b02b6d2be7a7)) (.leaf 0x3461a28d0f33cd7b69af)) (.fork (.fork (.leaf 0x52c650323d)
      (.leaf 0x2a554e095f)) (.leaf 0x9c649d22b8cfc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15d4ae8) (.leaf 0x1b53aee575ab8ca9e45ca1a90d27a7)) (.leaf 0x5452a014ec807)) (.fork
      (.fork (.leaf 0x2ecd536a41) (.leaf 0x49056c0a71)) (.leaf 0x16d2a593429992c0754f21e4f4479d)))
      (.fork (.fork (.fork (.leaf 0x1516741) (.leaf 0x71b6def6e2b6d4ebe72b366))
      (.leaf 0x252128668433f995ac9a64832194f4962)) (.fork (.fork (.leaf 0x52c62d7123)
      (.leaf 0xda552ea94d3a494249d62d4a9553e2590e9a0a5)) (.leaf 0xd09)))) (.fork (.fork (.fork
      (.fork (.leaf 0x29674af) (.leaf 0x2b9ca9f54aa1e10dc86a)) (.leaf 0xe367163225280828)) (.fork
      (.fork (.leaf 0x24f6b95) (.leaf 0x14c1a5eaaa52e685e))
      (.leaf 0x38d939a8ba45a9a0ac026002ff12d079d))) (.fork (.fork (.fork (.leaf 0x2b2d136805)
      (.leaf 0x5b0aa2cf4e728)) (.leaf 0x829414209904a)) (.fork (.leaf 0x564e6c7359)
      (.leaf 0xb71b41d6c6aa843c21b8eae0c1))))))

/-- A part of `db6_13`. -/
def db6_13_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c)
      (.leaf 0x1b4ba5dd2962eb12488e2b452bc79d)) (.leaf 0x5b6694347d)) (.fork (.fork
      (.leaf 0x56550ea86b) (.leaf 0x3b03c69b7bdb9e98b3af9ae334d7faad14021ff0f4e797))
      (.leaf 0x5bc2bad593a5ec5fe2711225fb2d85546a9f43ca1910c07a7))) (.fork (.fork (.fork
      (.leaf 0x36abb53) (.leaf
      (words [0x8b144ea0e906c78f, 0x7eeada5652905366, 0xfddfd8ee876a33ed, 0xc8ca060b50007fd3,
      0xda8ed2f67b3959]))) (.leaf 0x9d64e6270937a9b34d72000ee8)) (.fork (.fork (.leaf 0x490d996cad)
      (.leaf 0x6d2edcf5c1acad30e9614a067ead8d5aaad144ea1bd0087a03ae1d68e9a6d8)) (.leaf
      (words [0xcfa5b12b6d500865, 0x47b16a892b4159f8, 0xda24f9272928c91a, 0xa56d12dc55cb9ca4,
      0xd]))))) (.fork (.fork (.fork (.fork (.leaf 0x1e5ef2b)
      (.leaf 0x1b5467f26f936891d45d22c0e046d9)) (.leaf 0x898449a23895d)) (.fork (.fork
      (.leaf 0x26fea85) (.leaf
      (words [0x78f3b09d5ce8e6d9, 0x37c87843aa194f46, 0x415982b615682a7d, 0xe4d2be7491288933,
      0xe34ed36dc75d1a]))) (.leaf 0x273cb955b1a5650f2860))) (.fork (.fork (.fork (.leaf 0x201674d)
      (.leaf 0x16c6ad1453a1d10c874c)) (.leaf 0xd1833c5354892)) (.fork (.fork (.leaf 0x71be2ff16b)
      (.leaf 0x113889b44c9992875)) (.leaf 0x571ab88ad154fa1e10bc760))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1502a7b) (.leaf 0x324591867f339d340888))
      (.leaf 0x1fd0ed06dc2e214e072f)) (.fork (.fork (.leaf 0x2b729b3) (.leaf 0xaec2a7d0d4868))
      (.leaf 0x574e4a12395caad8d2d2879))) (.fork (.fork (.fork (.leaf 0x21a4ea26d9)
      (.leaf 0x9cdc9f9a14adb568a9c0e7272f)) (.leaf 0x20990426022fe97b8bd25e42e0529c836)) (.fork
      (.fork (.leaf 0x6d2e0bb047) (.leaf 0xec0a7451727fd)) (.leaf 0x76078bcbf748fa014ffa796))))
      (.fork (.fork (.fork (.fork (.leaf 0x271f38b) (.leaf 0x27493a05402560f4e79d))
      (.leaf 0x688b430bdd)) (.fork (.fork (.leaf 0x3b6d726b75)
      (.leaf 0x15c9adf52f64e8efc6f22d8553ea8a4b4a178e000c3))
      (.leaf 0xda5d746b834bda39c58625912889344715a279d))) (.fork (.fork (.fork (.leaf 0x5bdcf4e761)
      (.leaf 0x48b6216cab)) (.leaf 0xb7652f17f8757)) (.fork (.leaf 0x71b652f27b)
      (.leaf 0x5b72da94a493e49e24a124e924459d9f8cfa5b12a012d087443921b90d0757)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x123e91d) (.leaf 0x139a68533f180cacd539a57cf4e702))
      (.leaf 0x6d56bbf5bf)) (.fork (.fork (.leaf 0x4165392951) (.leaf
      (words [0x78d3b09d1cdca6db, 0xdc8694301e9cf38, 0xe9d3929b54b9a599, 0xa949e99a6cca5d92,
      0xb73d30674d3569]))) (.leaf 0x564e8f6b63))) (.fork (.fork (.fork (.leaf 0x24920a3)
      (.leaf 0x5fe180cbd15e52f195a27a7)) (.leaf 0x79c3ab1d30e7072e)) (.fork (.fork
      (.leaf 0x38dad0b) (.leaf 0x1b3fa542d8d52a805)) (.leaf 0x180cbfc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1246922490a48123e) (.leaf 0x17f8adb568a1e4eb4757)) (.leaf 0x4522268ff46d8))
      (.fork (.fork (.leaf 0x2d9aaa9) (.leaf 0x1776b6154c21a0e8e0c3))
      (.leaf 0x14c6a5e34219fccbf64d3241528864))) (.fork (.fork (.fork (.leaf 0x4a44f42733)
      (.leaf 0x5bb22f71616802ff14e295f43c2190f4e739)) (.leaf 0x17eeb63)) (.fork (.fork
      (.leaf 0x575651b247) (.leaf 0x1b53)) (.leaf 0x5ba6dab4c66802ff553e864))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17f2bf7) (.leaf 0x1b5368330097f2a994342190f46702))
      (.leaf 0x9b3493a26c873)) (.fork (.fork (.leaf 0x44d554aa73) (.leaf 0x54aa56d0c87a7))
      (.leaf 0xe36f1876a9b50a63d2ca95d4a968433f9934c9044d217d00c797))) (.fork (.fork (.fork
      (.leaf 0x1b82733) (.leaf 0x30097f0b60)) (.leaf 0x134e91b32f974c865)) (.fork (.fork
      (.leaf 0x572e2d712f) (.leaf 0xe32d6f69653a493844a1a00a9854226f52e48783c79d44e9a743))
      (.leaf 0x1a00a9f4b421e4e98738)))) (.fork (.fork (.fork (.fork (.leaf 0x2bab5d1)
      (.leaf 0x6d5369539a945c5a97f279a)) (.leaf 0x14c6a5e32fd528864)) (.fork (.fork
      (.leaf 0x573d7eebb1) (.leaf 0x15a29624af1cf0e64700))
      (.leaf 0x1c6dae5cd6a2d4d0a600ad89532a814379e9cea2732))) (.fork (.fork (.fork
      (.leaf 0x411513a839) (.leaf 0xb7bcd8e504b615682a152d095e43ca1acf380a5))
      (.leaf 0xe3771b38d1c66)) (.fork (.leaf 0x5b86733369) (.leaf 0xa5752b153ea9543ca180eb474d))))))

/-- A part of `db6_13`. -/
def db6_13_83 : Bank ℕ :=
  .fork db6_13_81 db6_13_82

/-- A part of `db6_13`. -/
def db6_13_84 : Bank ℕ :=
  .fork db6_13_80 db6_13_83

/-- A part of `db6_13`. -/
def db6_13_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe56729)
      (.leaf 0x1c62683a1d10c88603ce9d58ea874d)) (.leaf 0x6d2674338d)) (.fork (.fork
      (.leaf 0x247e86b) (.leaf 0x16f7b73d3129734a789130197f0adb552aa6d52aa8043ca184f4e74d))
      (.leaf 0x1c69ac9b4119f485e))) (.fork (.fork (.fork (.leaf 0x2dd76e7)
      (.leaf 0xda4d2f29411758b0c48d5a27a7)) (.leaf 0x1922c8c33a5340888)) (.fork (.fork
      (.leaf 0x3696bfb) (.leaf 0x16c285e)) (.leaf 0xadd49e56c486a4342190ec274c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x196ecb5) (.leaf
      (words [0x79d3cd1e58e9a702, 0x7f0aca54da570f4e, 0x91247d12c8913429, 0xe5d6ee74d35c9ab4,
      0x71b6bad5cfa]))) (.leaf 0x139a94145a9a148a7)) (.fork (.fork (.leaf 0x490d536a7d)
      (.leaf 0x551a1a10bc74d)) (.leaf 0x5bdede15c0a5ec5fda00ba75b1aa450f27a7))) (.fork (.fork
      (.fork (.leaf 0x1db2735) (.leaf 0x1922c8c33f97a89a3)) (.leaf 0xb7357397ec9c7)) (.fork (.fork
      (.leaf 0x5b6e2cb139) (.leaf 0x3b035d96802a613a675a)) (.leaf 0x136854faa5551696d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x12e296f) (.leaf 0x1c6db73d72a8faaca42fa01cf2c702))
      (.leaf 0x760ebb75d1)) (.fork (.fork (.leaf 0x247a967)
      (.leaf 0xb78db866bd2969413329764acb54daa290dc8694301e9cec2757)) (.leaf 0x9aa48f2248879)))
      (.fork (.fork (.fork (.leaf 0x1497) (.leaf 0x13a49462f455b6ad154225a0f3a72f))
      (.leaf 0x15dcae456d2b5535c80a3bf01820a4)) (.fork (.fork (.leaf 0x4a05e76edf)
      (.leaf 0x16c67a0)) (.leaf 0x5bc2dccd0867f3355544872)))) (.fork (.fork (.fork (.fork
      (.leaf 0x250327f) (.leaf
      (words [0x7573a49cd8e68701, 0x5288784349e84f3a, 0xec95b6ad0554aa6d, 0xa94a31a02cca603a,
      0xe1b69d6f695b3569, 0xe34ed36dcf6]))) (.leaf 0x116a8b02e2d2bc72e)) (.fork (.fork
      (.leaf 0x3216adb) (.leaf 0x257d0d685e)) (.leaf 0x9d44a422f0c00))) (.fork (.fork (.fork
      (.leaf 0x4e84f3273f) (.leaf 0x4435516a7c4afa1bcf4e739)) (.leaf 0x54a2a4151c864)) (.fork
      (.fork (.leaf 0x5bc652324b) (.leaf 0x1c61))
      (.leaf 0x71badef6dca524e324a116b89c33f99f8cac5fd2d8d5b6a9043ca1a10c0757)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10c6861)
      (.leaf 0x249d24868333f19f4bfd5fb2b6d59ca9f4b925912bc86e4342190f4e72e)) (.leaf 0x71869734af))
      (.fork (.fork (.leaf 0x719d1728a7) (.leaf 0x2b5ce046da)) (.leaf 0x1a0eb61))) (.fork (.fork
      (.fork (.leaf 0x1d92087) (.leaf
      (words [0x72c3819b68186084, 0xf4879a3c29d00e6c, 0x1b10ca83a4182098, 0x9d22ed12888a4402,
      0xd1542aa014eea674, 0xa8cb75cfab855b4a, 0x89dbeedc76d3b61d, 0x13cf9e78f2a7743b,
      0x8234112000fec7a, 0x71718b3c57e23905, 0x650327692748da2f, 0x6d536a33959c8ca3, 0x1c68e2f])))
      (.leaf 0xc965bf299929c836)) (.fork (.fork (.leaf 0x51f59aacc1)
      (.leaf 0xd9ead8d5a2aa44d9a57d23a89d3d09e34eb8748)) (.leaf 0xec0ab7d15e807)))) (.fork (.fork
      (.fork (.fork (.leaf 0x224b123) (.leaf 0xa5433ed7f8adb4afa194f3a743))
      (.leaf 0xb5e56929189a3)) (.fork (.fork (.leaf 0x2926a95) (.leaf 0x15ca5682aa10e485e))
      (.leaf 0x2bbd5baac9d2e9a08c065caad8d5b6aa54b4a1e4eb4748))) (.fork (.fork (.fork
      (.leaf 0x44acea672b) (.leaf 0x2716b6056da57d14a7fb3d39ce4db60a3)) (.leaf 0x68bb22c796))
      (.fork (.fork (.leaf 0x529e4e323d) (.leaf 0x14b3))
      (.leaf 0x16e3b6ac5ae26d12c8912568eb672a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15a2acd) (.leaf 0x71b78c36e7ae552ca94b36993d448a238cfe5b1aa7d52a9c74dea6ccf3a74d))
      (.leaf 0x4b625892b07fd)) (.fork (.fork (.leaf 0x2e2d4e6a41) (.leaf 0x5fe217cf4e74d))
      (.leaf 0xb7b577a98cc06))) (.fork (.fork (.fork (.leaf 0x2744f426e3)
      (.leaf 0x250cadb568a9dd48096f)) (.leaf 0x38c1b486022ff57b8bd25e42721160798)) (.fork (.fork
      (.leaf 0x52962bb121) (.leaf 0x11726db)) (.leaf 0x110d656ad8d50ea844b62568e7e73c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x294f4a5) (.leaf 0x916ad8d508a724b62568e7872a))
      (.leaf 0x6012fe16c2a40)) (.fork (.fork (.leaf 0x4905762b93) (.leaf 0xbba4b4a178ec2747))
      (.leaf 0xcfa5b129c12bc958))) (.fork (.fork (.fork (.leaf 0x294d046805)
      (.leaf 0xb6243720e90608263d39e74ec2747)) (.leaf 0x28f713889b334d716b63)) (.fork
      (.leaf 0x52ee747353) (.leaf 0x5b8e73527556dab452d2757))))))

/-- A part of `db6_13`. -/
def db6_13_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xebe75d) (.leaf 0x895b32d766b61))
      (.leaf 0x571e95f473)) (.fork (.fork (.leaf 0x51f50ea861) (.leaf 0x94ba1e4f4e757))
      (.leaf 0x5bdeb274bd8bfc4897eebdc5e92f2153e7a7))) (.fork (.fork (.fork (.leaf 0x367db3c)
      (.leaf 0x6d4767b281826bba1da8e2267dafdd5b4aca52e26ccf1e087))
      (.leaf 0x15d2adf56aab412448963bf1bc80c3)) (.fork (.fork (.leaf 0x4595a0aca1)
      (.leaf 0x1b3db69d762952b60565aa5536a804))
      (.leaf 0xb715b6a737251682aa012e496843c21d10e6703)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d90ec6) (.leaf 0xdaa6cfda14cfe56526f923a8b9457a194e046d9)) (.leaf 0x7803bd9dd8949))
      (.fork (.fork (.leaf 0x4d7d53ea8b) (.leaf 0x566a6fcf1a6d9)) (.leaf
      (words [0xa9f54a9e90eba757, 0x80cc046002e296c0, 0xd824a313665bb289, 0x73db8e7373689b34,
      0x36a96eeb])))) (.fork (.fork (.fork (.leaf 0x1fe2739) (.leaf 0x45ad2be7a7))
      (.leaf 0x9d032d550c96e)) (.fork (.fork (.leaf 0x718e2db167) (.leaf 0x2b833919b42b452e4756))
      (.leaf 0x15dcae95722b7d35f80a3bf1bc8cc85d82a7d0d20c3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53b29d14e4a70) (.leaf 0x16f7a6345fd53e7a7)) (.leaf 0x68e72438f9)) (.fork (.fork
      (.leaf 0x4e8539296f) (.leaf 0x275d39a939b0192e67a7)) (.leaf 0x897aa7d2bc757))) (.fork (.fork
      (.fork (.leaf 0x1b47) (.leaf 0x2736adb568a9dd2b40a3))
      (.leaf 0x2db15c0a5434013669ac4d126612e09664ae254929093e)) (.fork (.fork (.leaf 0x4e7e0b2ffb)
      (.leaf 0x3b03b53a6052b2940ad154a9e84f1a6d8)) (.leaf 0x324991cc8c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26d3367) (.leaf 0x9d02fe1500a7653829012b67a7)) (.leaf 0x17f8bf72f1d330880))
      (.fork (.fork (.leaf 0x33c57b2b61) (.leaf 0x6692ee90bc761)) (.leaf 0x39e1cc8e50700))) (.fork
      (.fork (.fork (.leaf 0x5b74f1a75b) (.leaf 0x2b5d37e8a7)) (.leaf 0x45e14e0958)) (.fork
      (.leaf 0x719651327b) (.leaf 0x127592821e4eb6733)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x112e895) (.leaf 0x71b6b9f5ca56522e50d08073cb1d40e8c702))
      (.leaf 0x6d2ebab5bf)) (.fork (.fork (.leaf 0x3b252a2947)
      (.leaf 0x717b67f6f5b73db5aba35c7a60cd59994bb25d3ab310d28653d39e70ec2747))
      (.leaf 0x14c65fb2ee96c2a9f4321d80eac0c1))) (.fork (.fork (.fork (.leaf 0x1163) (.leaf
      (words [0x8304131cf0e66703, 0x33c96f4b4a235074, 0xf3978ca8b53da68d, 0xa1c4f9a0ace75fd2,
      0x6092e45ee2e916c8, 0x3f39a9c04a5e5072, 0x4a919488a414eba7, 0x8642b01d804a5e52,
      0x71b7243919c8]))) (.leaf 0x17f879c)) (.fork (.fork (.leaf 0x3696d01)
      (.leaf 0x16ecb745739a14aa454aa900f42752)) (.leaf 0x16c2a8553da590e680a3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x22fb17b) (.leaf 0x33ed5b679c)) (.leaf 0x1a2ec8b5ff95be796)) (.fork
      (.fork (.leaf 0x2d72aa9) (.leaf 0x5b7695ecd25dd2d8953e9724af21ad0bc761))
      (.leaf 0x129294434219fccab64d32414f8964))) (.fork (.fork (.fork (.leaf 0x49d4f0a735)
      (.leaf 0x1a16bfc545a57cf4e728)) (.leaf 0xada51f26f514e804)) (.fork (.fork
      (.leaf 0x572e503245) (.leaf 0x879)) (.leaf 0x5b8e734adb552a5a4eae74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17a6bd1) (.leaf 0x1a0cb63434a190f4e79d))
      (.leaf 0x26b1240894332176086b)) (.fork (.fork (.leaf 0x445d50ea73)
      (.leaf 0x13595d8aa1cf4e761)) (.leaf 0x52ca8fb4736853325980c075d42d8d53c879))) (.fork (.fork
      (.fork (.leaf 0x339cede701) (.leaf 0x22c8cfe603a9e94ec95e)) (.leaf 0x79b38795ac78f)) (.fork
      (.fork (.leaf 0x57062c312f) (.leaf 0x1c659d22bad5aea984afa2750f07a33c79d44e9a0c1))
      (.leaf 0x2986cfb4321e74e986d9)))) (.fork (.fork (.fork (.fork (.leaf 0x2b935c7)
      (.leaf 0x245ab6354229c92de72a)) (.leaf 0x13a89cf32d550896c)) (.fork (.fork
      (.leaf 0x5305802ba7) (.leaf 0x14bd6642ec1752b6154fa9050bc0c3))
      (.leaf 0x250724491f34297ecb625512a554f6a774b7a5a52b887843921a8f4e761))) (.fork (.fork (.fork
      (.leaf 0x1dc6833) (.leaf 0x3b06bfd5b0aa7917686b)) (.leaf 0xb765baadd16e6)) (.fork
      (.leaf 0x5b5e723367)
      (.leaf 0x5702b753a49c8cd526a4c075b0aaa551497243c21cd0dc8683ce9d84e98747))))))

/-- A part of `db6_13`. -/
def db6_13_87 : Bank ℕ :=
  .fork db6_13_85 db6_13_86

/-- A part of `db6_13`. -/
def db6_13_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a61d28e90746)
      (.leaf 0xa5e2a8d53e96943721a0f4e760)) (.leaf 0x719674b39b)) (.fork (.fork (.leaf 0x26ae869)
      (.leaf 0x5bdedcf6e39b1c5f980cadb43c9e9ceb4757)) (.leaf 0x925c4e226c875))) (.fork (.fork
      (.fork (.leaf 0x301b80b) (.leaf 0x48e2018e006e2)) (.leaf 0x38d5c60682ab5937c8a6)) (.fork
      (.fork (.leaf 0x3ceda16c93) (.leaf 0x5b1aa5123e7fb))
      (.leaf 0x14aca524da25071386852b6d0ca756)))) (.fork (.fork (.fork (.fork
      (.leaf 0x6853421a0cd04) (.leaf 0x71938bdb52d9fb4057faacc4da1e70f326d9))
      (.leaf 0x75a3a81d18e006e5)) (.fork (.fork (.leaf 0x49cd596a7b) (.leaf 0x946a1910bc74d))
      (.leaf
      (words [0x8793d39d34e5e728, 0x544a9f54a2a112b8, 0x3e996ec065ceaa91, 0xe7cd5a4a2d0a67f3,
      0x38db5dfa])))) (.fork (.fork (.fork (.leaf 0x1e0275b) (.leaf 0x22d6ad04afa190f4e79d))
      (.leaf 0xb6a2eed0e875c)) (.fork (.fork (.leaf 0x64862f7145) (.leaf 0xa9b))
      (.leaf 0x1c6ce335b8ebbd4c1600aef50bc75b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x135e9a9) (.leaf 0x29854b867f32fd520860)) (.leaf 0x718edd76e3)) (.fork (.fork
      (.leaf 0x4a1d38e963) (.leaf 0xae7ca1a506c064b4a17cf4e743)) (.leaf
      (words [0x95c4a921910c07a7, 0x6c6a9f4d625c12cc, 0x4e5e00ef66ef3019, 0xdd530a6d32969414,
      0x2d795dea])))) (.fork (.fork (.fork (.leaf 0x2d7a0df) (.leaf 0x5e8ad895b6ad1))
      (.leaf 0x2939492a444d4a4751228053bc9bb4861)) (.fork (.fork (.leaf 0x4455ffafe9)
      (.leaf 0xd07)) (.leaf 0x71a38bcd0767f2b513788a4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x252f295) (.leaf 0x16e39cd4a0d808bfa56da54929093e43c9e9cf3a701))
      (.leaf 0x14aca512ea50bc746)) (.fork (.fork (.leaf 0x760d5d6ae1)
      (.leaf 0x33497749bf4b4a5790bc761)) (.leaf 0x32d5942b61))) (.fork (.fork (.fork
      (.leaf 0x5304f42747) (.leaf 0x8b2b4192ca959))
      (.leaf 0x16ecaea52f17f89ac4d126612e09664ae254929093e)) (.fork (.leaf 0x6d36513271)
      (.leaf 0xb71ce6a2d6b6356da1e4f4e757)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10fe87d) (.leaf 0x2a7d2d286e4342190ec072e)) (.leaf 0x5b8eb87593)) (.fork (.fork
      (.leaf 0x2b7d38e91d) (.leaf 0x36adb54565a2ed13a807))
      (.leaf 0x718adcf6e0b6d572a97b1718b545a2270d0a6692e2d6c68793ae9cb8e58701))) (.fork (.fork
      (.fork (.leaf 0x201e0c1) (.leaf 0xc93e44320cce75ea2d8534888a)) (.leaf 0x54f21b8eac0c3))
      (.fork (.fork (.leaf 0x5b4d9f6cd3) (.leaf 0xd9fad8d5a2a954dfa6cd13a8073d09d34dca6db))
      (.leaf 0x2d890086d8)))) (.fork (.fork (.fork (.fork (.leaf 0x22bf15d)
      (.leaf 0x5bb2b80d0043c2190f4e79d)) (.leaf 0x16ecaea52f17f89c7)) (.fork (.fork
      (.leaf 0x2b4aa9f) (.leaf 0xaec2d8d0c885e)) (.leaf 0x5caad8d2d2879))) (.fork (.fork (.fork
      (.leaf 0x45fcf4e72f) (.leaf 0x16ec8b0ad81548a734afa194f4e79d)) (.leaf 0x5bc2bbec07)) (.fork
      (.fork (.leaf 0x52f651b23d) (.leaf 0x2b8aa95)) (.leaf 0x12865fb2d85514972))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1716b89) (.leaf 0x36a94b8685aff16c6aa254faa550e8868))
      (.leaf 0x10007fb3fb1934839)) (.fork (.fork (.leaf 0x36bd4cea53)
      (.leaf 0x1246916aaa5536a7c53b25c8f4e761)) (.leaf 0x494248eb955b1aa552d2879))) (.fork (.fork
      (.fork (.leaf 0x17fa79b) (.leaf 0x15ca56dab454ee972))
      (.leaf 0x29854b868433f997ec9a6483219520860)) (.fork (.fork (.leaf 0x52ee2db125)
      (.leaf 0x1c69da6db8e9754b1a534e92734d0a67d2a552bc8783c79d84e9a6e3)) (.leaf 0xbdd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x298f4c1)
      (.leaf 0x4e7e72b28d941c5c62d2ffb7fb3fc1e78ee876f3b61d9cd0a5b1ab2d2b20a5))
      (.leaf 0x20c105664ca99929c836)) (.fork (.fork (.leaf 0x4d45752b9f)
      (.leaf 0x2bb2a8a4b42178ec2738))
      (.leaf 0x16ecaec530e2f717589744b224d12288e30017f8a8e538a8f90f086a))) (.fork (.fork (.fork
      (.leaf 0x1792883) (.leaf 0x2d855167a7)) (.leaf 0x8ba45ca2e116c)) (.fork (.leaf 0x572673335d)
      (.leaf 0x5b8d80eb6356d2aa10f0757))))))

/-- A part of `db6_13`. -/
def db6_13_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a1)
      (.leaf 0x28e6d005522a7d2d286e4341d80eae72f)) (.leaf 0x6466973491)) (.fork (.fork
      (.leaf 0x576d17686b) (.leaf 0x2b9d5c6ae0d31980cada55221a90d07a7))
      (.leaf 0x2de117a8bc44e174eb63548a8fd2be879))) (.fork (.fork (.fork
      (.leaf 0x1c6ee3671ab8d1c66) (.leaf
      (words [0x8304029ccce5e085, 0x23a8944452201074, 0xb29500a704b7a5a5, 0x7dafdd710b61570a,
      0x3c77438a9c48dd06, 0xe305e8003fe9e84f, 0xf675f3a1946ca0e2, 0x1c6fda8ec])))
      (.leaf 0x2010ff46d8)) (.fork (.fork (.leaf 0x250acab) (.leaf 0x4e3a2ed00e7fb))
      (.leaf 0x135e92344b90dc86c)))) (.fork (.fork (.fork (.fork (.leaf 0x10028003ff9ff8ffa)
      (.leaf 0x571d9fac035b1ab5d23a87443921b90c87a7)) (.leaf 0x9274912474965)) (.fork (.fork
      (.leaf 0x4e655b6a89) (.leaf 0x1992cc05d9aa410c0748)) (.leaf 0xb955b1a56d0f2860))) (.fork
      (.fork (.fork (.leaf 0x203e761) (.leaf 0x2717297943459d6c0ad154329e92d07a7))
      (.leaf 0x38ccd09)) (.fork (.fork (.leaf 0x4e564fb22d)
      (.leaf 0xb76d3129774af89b342d992ad154aa6f4eb6756)) (.leaf 0x531296135454aa5cd0f274d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1526a8f) (.leaf 0x9b8496228087f))
      (.leaf 0x104c79a38715a878f)) (.fork (.fork (.leaf 0x2dde9d1)
      (.leaf 0x38db5dcaed575ab9f3a69cdcda5596a8e4b9a190f4e752)) (.leaf 0x10f286f))) (.fork (.fork
      (.fork (.leaf 0x22bcf2e6d9) (.leaf 0x572a736d0a56dab454ee72f))
      (.leaf 0x27353906022fe97b8bd25e42e752e4742)) (.fork (.fork (.leaf 0x490e25710d)
      (.leaf 0x4351d84eae6e3)) (.leaf 0x71b38cd3a494b45e5a14cfe65aa57cf3a728)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13a49d14e8273d39c) (.leaf 0x38d9c64e314e7e507171))
      (.leaf 0x38bdb465fea71915c796)) (.fork (.fork (.leaf 0x445d73eb8b)
      (.leaf 0x24f2bba56a2a8d0bc761))
      (.leaf 0x717f6976e9b6cd71e9874bd93c45ee2d911c68334015b4aa354fa7250de79d))) (.fork (.fork
      (.fork (.leaf 0x6cfcf1e785)
      (.leaf 0x52ca52f28393c49d6498d0a5b0ab6d5169694aca1e10de7a73ce1d58e68733))
      (.leaf 0x3355982b63)) (.fork (.leaf 0x71be52f283)
      (.leaf 0x15deaea52e22f716789233e96c4ad043c1d84eae74c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x12b6959)
      (.leaf 0x572eb7728392248fa24500a77937699f4adb54aa9f13669704b724750c20c3))
      (.leaf 0x718ebab5c9)) (.fork (.fork (.leaf 0x224e959) (.leaf 0xa6321b90bc7a7))
      (.leaf 0x656b28d712b63))) (.fork (.fork (.fork (.leaf 0x251e0a3) (.leaf 0x2a29500a76))
      (.leaf 0xada5542a795140a4)) (.fork (.fork (.leaf 0x4a35c5adc9) (.leaf 0x52022bd00a7fb))
      (.leaf 0x38c0d0756b1e3cdca6db)))) (.fork (.fork (.fork (.fork (.leaf 0x249f24b)
      (.leaf 0xd0056da5c90dc79d)) (.leaf 0x3429a00b61)) (.fork (.fork (.leaf 0x5b8d5b6aa9)
      (.leaf 0x54fa5c90d685e)) (.leaf 0x1c68e2f342d9fcc9a6482b513788a4))) (.fork (.fork (.fork
      (.leaf 0x4d64ea273d) (.leaf 0xa8b4afa1b8f4e79d)) (.leaf 0xb7b5bb1550878)) (.fork (.fork
      (.leaf 0x577652b247) (.leaf 0x15c4))
      (.leaf 0x53129754b0a5352729254888914029de4dda6602ea10f2861))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x180ac03) (.leaf 0x36a9b52d9fb42d9fcc0256a26d123a8b9457a190e046d9))
      (.leaf 0x137092c450179087f)) (.fork (.fork (.leaf 0x2296a77) (.leaf 0x79c))
      (.leaf 0x24a0d0a5caad8d500879))) (.fork (.fork (.fork (.leaf 0x1bb674d)
      (.leaf 0x941aff15b6ad1)) (.leaf 0x9cf4a197ec8af)) (.fork (.fork (.leaf 0x57662f3129)
      (.leaf 0xec1d30e7493948b634015aa9bd4af25712b474d)) (.leaf 0x5b61a0cd004342190ea074c))))
      (.fork (.fork (.fork (.fork (.leaf 0x2bbf5db) (.leaf 0x4e52506d0b))
      (.leaf 0x15daae8332d53486a)) (.fork (.fork (.leaf 0x5bbd806bbb) (.leaf 0x13635d4aa7d0bc732))
      (.leaf 0x24f2bf65b125a10d48684321d84ea274c))) (.fork (.fork (.fork (.leaf 0x224e86b)
      (.leaf 0x2d850d67a7)) (.leaf 0x113854faa552b272e)) (.fork (.leaf 0x5bc674f369)
      (.leaf 0x5bd2ddd363943b2d580ca9f54aaa112d89684b31e70e980c0))))))

/-- A part of `db6_13`. -/
def db6_13_90 : Bank ℕ :=
  .fork db6_13_88 db6_13_89

/-- A part of `db6_13`. -/
def db6_13_91 : Bank ℕ :=
  .fork db6_13_87 db6_13_90

/-- A part of `db6_13`. -/
def db6_13_92 : Bank ℕ :=
  .fork db6_13_84 db6_13_91

/-- A part of `db6_13`. -/
def db6_13_93 : Bank ℕ :=
  .fork db6_13_77 db6_13_92

/-- A part of `db6_13`. -/
def db6_13_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0)
      (.leaf 0x52f153e8743ce9d80e980c1)) (.leaf 0x63e670f375)) (.fork (.fork (.leaf 0x229a88b)
      (.leaf 0x2d85552a9943c21c8f4e756)) (.leaf 0xd065b1aa7d52a85e))) (.fork (.fork (.fork
      (.leaf 0x2daf6d5) (.leaf 0x4a4a4ff2788b02b695a2969)) (.leaf 0x16f2b743355548874)) (.fork
      (.fork (.leaf 0x64657f2bd1) (.leaf 0x135093c4942480a9f4b925a10bc700))
      (.leaf 0x15ba5fbad895a086a4342190ec274c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x649324191cc8c) (.leaf 0x15daae734297f8a954322180e9a702))
      (.leaf 0x138c93a45719f889b)) (.fork (.fork (.leaf 0x45ad5b6a77) (.leaf 0x1c67))
      (.leaf 0x2dd3593a63342d9a6bfd5b1a1e50c0756))) (.fork (.fork (.fork (.leaf 0x1c4a797)
      (.leaf 0x2b6d5a279d)) (.leaf 0x449a23895d)) (.fork (.fork (.leaf 0x5af628f137)
      (.leaf 0x760edc55d56802a610ea86f3a91d34dc60c1)) (.leaf 0xa59ab690f0760))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4b425992c8962) (.leaf
      (words [0x7963c29d34e046e5, 0x59a9b348ea184f34, 0x4299f8c045fd2fe1, 0xddd3129613a68913,
      0x83e36ed4eb9f5cba, 0x1d]))) (.leaf 0x71a6bb35c5)) (.fork (.fork (.leaf 0x451534a95b)
      (.leaf 0x2bbf5cfa6252ea96149ca49522252f2828914029de4dda54521bd0c27a7))
      (.leaf 0xb69c9f24a0c035caad8d54aa804b121e4f4e701))) (.fork (.fork (.fork (.leaf 0x136b)
      (.leaf 0x19cebd156dab4534a0df)) (.leaf 0x8b9457a2951408913b51b780c0)) (.fork (.fork
      (.leaf 0x760dc66e29) (.leaf 0x1d81a5e52c294f2868b54029de4b6356aab4552a9c74df9e84eb8748))
      (.leaf 0x94845ad9fcadb5682a50e500c0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x127893b49d24e5270) (.leaf 0xe31d2b66a523a91a448a238d0a5fe2b6d5a28784349e74eae702))
      (.leaf 0x104c8212dfd29c836)) (.fork (.fork (.leaf 0x2fdead1) (.leaf 0x2748cd24b9a1ad0bc761))
      (.leaf 0xb7bc5fe26d12254aa9c12b874d))) (.fork (.fork (.fork (.leaf 0x4d9cebe743)
      (.leaf 0x252717b)) (.leaf 0x2b94bb1568a1b8eac0c1)) (.fork (.fork (.leaf 0x5b764fb24b)
      (.leaf 0xa91)) (.leaf 0x5bdedb924e92445f9956c065c9aaa15449684391e9ceba701)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x100e805) (.leaf 0x1c6f9d7ab452e47a7))
      (.leaf 0x6d369774a7)) (.fork (.fork (.leaf 0x5bc5172873) (.leaf 0x2b9cc06568a1a0f4e756))
      (.leaf 0x2b26b63552aa450e475a))) (.fork (.fork (.fork (.leaf 0xdb9)
      (.leaf 0x4e464fd17b8b03b61716ada568a9f54e09c74b4a229100703)) (.leaf 0x16c0a3e)) (.fork (.fork
      (.leaf 0x4d65992cb5)
      (.leaf 0x6d2eb834c4a5845a9a00cfd5b1aaa5536a954d9a2750ea75c3ad1d34e906da))
      (.leaf 0x14c15b12aa0f380c1)))) (.fork (.fork (.fork (.fork (.leaf 0x1052828413a09904a)
      (.leaf 0x571d5208a744da1a0e90702)) (.leaf 0x26c53589a732d173896d)) (.fork (.fork
      (.leaf 0x51cd536a91) (.leaf 0xe34a9c12b07a1)) (.leaf 0x14b94309e70f34749))) (.fork (.fork
      (.fork (.leaf 0x20be7a7) (.leaf 0x5b0257cf4e729)) (.leaf 0x13a068433f996ac9a648321950c96e))
      (.fork (.fork (.leaf 0x4ebe51f22d) (.leaf 0x1c6fda4dbb6dbad05664a57d0de75b))
      (.leaf 0xbd3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x153ea99)
      (.leaf 0x13a094333f96c4a7a4b425892bc79d)) (.leaf 0x20c4f4a71930095d47a7)) (.fork (.fork
      (.leaf 0x6d4d3a69b5) (.leaf 0x9d7c9cd53ca9454525ccf4e797)) (.leaf 0x14ea95e))) (.fork (.fork
      (.fork (.leaf 0x258ce666e3) (.leaf 0x9cdab6d5a2a77))
      (.leaf 0x2b955c06022fe97b8bd25e42ecd0dc756)) (.fork (.fork (.leaf 0x4a162eb10d)
      (.leaf 0x1595)) (.leaf 0x71b38cd3a4949c4da25912268530016c09724b425712b07a63d21e74e7c6d9))))
      (.fork (.fork (.fork (.fork (.leaf 0x13ae9d64eaa7513a6) (.leaf 0x2717273))
      (.leaf 0xe366d518067a4)) (.fork (.fork (.leaf 0x44d577ab8b) (.leaf 0x1774b6156a2a8d0bc761))
      (.leaf 0x2bb34a98b0b4156c4a954afa17cf3a75a))) (.fork (.fork (.fork (.leaf 0x71a4f4278d)
      (.leaf 0x5b0ab4151696c4b4a588f4e79d)) (.leaf 0xb71572a964d0a)) (.fork (.leaf 0x529e71f353)
      (.leaf 0x2dc739a5b12b6d2d0757))))))

/-- A part of `db6_13`. -/
def db6_13_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ab1d50ea4750)
      (.leaf 0xa6352f1544a9f43721a0ec0756)) (.leaf 0x71b675b39b)) (.fork (.fork (.leaf 0x26c2879)
      (.leaf 0x2deebfd56da1e4f4e757)) (.leaf 0x12e695f))) (.fork (.fork (.fork (.leaf 0x323b919)
      (.leaf 0x36893959c8c5eda16b6154525c8f4e733)) (.leaf 0x38d5c60685ab5937c8a6)) (.fork (.fork
      (.leaf 0x20cac9d) (.leaf 0xec1f19696116c8b52d8d5a2a954b49d80e9a6db)) (.leaf 0x3429a0cb63))))
      (.fork (.fork (.fork (.fork (.leaf 0x1b4cda4) (.leaf
      (words [0x8744321e64e046d9, 0x38e9b448ea2e515e, 0x4299fccfc601ab35, 0x9fdbbadb55d68bf3,
      0x38dbb52d]))) (.leaf 0x43921a10bc7fd)) (.fork (.fork (.leaf 0x4a0d5b6a81)
      (.leaf 0x2aa50bc74d)) (.leaf 0x2e556c6a9443ca180f4e74d))) (.fork (.fork (.fork
      (.leaf 0x1e7a797) (.leaf 0x92349122d6bb356829012be7a7)) (.leaf 0x3688bfb)) (.fork (.fork
      (.leaf 0x6d2e2db161) (.leaf 0x36a7b4bb7ad75695f4a793834015aea9553b257ceac753))
      (.leaf 0x71a55aa8a5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x137c9bc)
      (.leaf 0x252d28c67f32ad500968)) (.leaf 0x71b6def6e1)) (.fork (.fork (.leaf 0x26ae96f)
      (.leaf 0x71b6bbf5cf9b4217cf4e743)) (.leaf 0x56564a0b955b1aa010f27a7))) (.fork (.fork (.fork
      (.leaf 0x17eb) (.leaf 0x4e6e4fed0756dab454e00a3)) (.leaf 0x2aa153ca9454025c12b891d)) (.fork
      (.fork (.leaf 0x49d6086ff1) (.leaf 0xcff)) (.leaf 0x8003fd9fd8837)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26ab353) (.leaf 0x5b4eb82ad45682a510e88724372190f38756))
      (.leaf 0x15c4add2ecd0d0750)) (.fork (.fork (.leaf 0x32d573ab61) (.leaf 0xcd25dd25790bc761))
      (.leaf 0x5baadbb6d6aedd74ab995c7ae0b4017f8b62554aa690e686a4322178ec272e))) (.fork (.fork
      (.fork (.leaf 0x571cf1e753) (.leaf 0x2524d0b5b12a052d279c))
      (.leaf 0xb74d752b82ccb5b0a1b8f380c3)) (.fork (.leaf 0x6d2e50b279)
      (.leaf 0xb6e529273539093f49f24a0cfc5b1ab6d520a8043ca1aceae72a)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1116887) (.leaf 0x6d4d9fcacb45c22b8dca6d9))
      (.leaf 0x5bc6bb3593)) (.fork (.fork (.leaf 0x17aa9a3) (.leaf 0xe32ca092e47a7))
      (.leaf 0x1c65b71d772b9116a89c4051df8d0a651ae51712b6054fa1e4f4e0c1))) (.fork (.fork (.fork
      (.leaf 0x22160a3) (.leaf 0xc93e44320cc076022fe96c288a)) (.leaf 0x19ccbce4cf2218edc0e1))
      (.fork (.fork (.leaf 0x5f5d9cecdd) (.leaf 0x6cfd6c6ad154aa6fd36689d4039e84dca6db))
      (.leaf 0x45ca014ff86e4)))) (.fork (.fork (.fork (.fork (.leaf 0x22d7165)
      (.leaf 0x15c067dab6d0de743)) (.leaf 0x16f6aef531980c9d1)) (.fork (.fork (.leaf 0x56f559aa9b)
      (.leaf 0x29874bda57c5d16c4aa954fa5c92bc85e)) (.leaf 0x5741806a9e54e2a6947e86a))) (.fork
      (.fork (.fork (.leaf 0x4904ea2733) (.leaf 0x545a9c12be7a7)) (.leaf 0xbfc2f295a287d)) (.fork
      (.fork (.leaf 0x565649b243) (.leaf 0x14c3)) (.leaf 0x2dc739a943493245aadb54525a4eae74d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1766bb1)
      (.leaf 0xec1ed5b6a9b3fa50342d804b6356daa915448724342190f4e79d))
      (.leaf 0x26a12388903301750861)) (.fork (.fork (.leaf 0x3b9550aa5d) (.leaf 0xaedb00d47e868))
      (.leaf
      (words [0xa9f54aaa010f2861, 0xde4dda6032e556c6, 0x9f24a12448914029, 0x78d6ea94d296946c,
      0x1c6db])))) (.fork (.fork (.fork (.leaf 0x32b4e6a703)
      (.leaf 0x16e2b6d4e566c728293f49ea4a322d)) (.leaf 0x324591868433f99cec9a6483219340888)) (.fork
      (.fork (.leaf 0x53162fb125)
      (.leaf 0x1c69da6ed2ab8f4b1a534e91a14cfa566aa552bc8783d19d84e9a0c1))
      (.leaf 0x274acb75431e74e7c73c)))) (.fork (.fork (.fork (.fork (.leaf 0x2b7f5bb)
      (.leaf 0x24f8b6353d2588e6a72b)) (.leaf 0x117e8ba32854ec95e)) (.fork (.fork
      (.leaf 0x4e857f2b9f) (.leaf 0x128d54d2178ec20c3)) (.leaf 0x16f7b7657616c4a9043921a10c0761)))
      (.fork (.fork (.fork (.leaf 0x1926831) (.leaf 0x2718b61568a5b92bc79c))
      (.leaf 0x9cd4e62729392)) (.fork (.leaf 0x574674335b) (.leaf 0x28e73549a9330573ab61))))))

/-- A part of `db6_13`. -/
def db6_13_96 : Bank ℕ :=
  .fork db6_13_94 db6_13_95

/-- A part of `db6_13`. -/
def db6_13_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe6e733) (.leaf 0x116a8b22b452dc969))
      (.leaf 0x6d5675f38f)) (.fork (.fork (.leaf 0x249e879)
      (.leaf 0x38db6f7b6ed72a75f366685334d74eaa354faa452e07a7)) (.leaf 0x4e7a50cbf6))) (.fork
      (.fork (.fork (.leaf 0x2deb6f1) (.leaf
      (words [0x7973a19cd4e020a2, 0x2d289444521e0f4e, 0xb555a2a8b5402725, 0xb0b419a00ca25fea,
      0x989c7c5ee2eb1678, 0x1d83e32ed4a7593]))) (.leaf 0x36a5b4867dab3136889c)) (.fork (.fork
      (.leaf 0x38cec07) (.leaf 0x873)) (.leaf 0x24fd279682ad892c8962)))) (.fork (.fork (.fork
      (.fork (.leaf 0x19bccdc) (.leaf
      (words [0x8683cc9d34e046d9, 0x36891d45ca1d10de, 0x3f180cbf8574a71d, 0x775b6ab9ed0a67f3,
      0x71b76a5b3fb]))) (.leaf 0x13a494645d17f88b1)) (.fork (.fork (.leaf 0x24a6a7d) (.leaf
      (words [0xa9954aa598ec20c1, 0x14ef26802d89552, 0xa3648923e896449a, 0xead71eb834c4a584,
      0x15dba]))) (.leaf 0x2de16d39d44d8e22ecb75ceab6d59ca844b9a1c8e5c728))) (.fork (.fork (.fork
      (.leaf 0x1dd2741) (.leaf 0x274538e7fb)) (.leaf 0xc9160295d27a2)) (.fork (.fork
      (.leaf 0x5ba62db139) (.leaf 0xb6ed6f696113889b34015309d14dea1e0ea274d))
      (.leaf 0xb71342953ea95))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1332997)
      (.leaf 0x27353906022fe92e4742)) (.leaf 0x6d36ddb6d9)) (.fork (.fork (.leaf 0x247e969)
      (.leaf 0x38db6e142f1e9cec2742)) (.leaf 0x26d328289cb42953ea95))) (.fork (.fork (.fork
      (.leaf 0x2b360c3) (.leaf
      (words [0x7483a11cf4e6872a, 0x5b6a854d1a234f30, 0xfb1da8bd15e32d85, 0x2c45d22a91438a03,
      0x969474a1e5052739, 0x11804a464e6e70d2, 0x1c6dc8ce3e70])))
      (.leaf 0x2018ef46ee2a50f4879a3a39d00e6c72c)) (.fork (.fork (.leaf 0x4e45e62eeb)
      (.leaf 0x5b02b84ff46db)) (.leaf 0x4a4a510d0867f32ad4f8964)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2517287) (.leaf 0xe37db9eb954b29b4ca1da14b6354faa550f279d))
      (.leaf 0x128293c2e552d0738)) (.fork (.fork (.leaf 0x3452adb)
      (.leaf 0xb70ce425111335b0aa8d508a3e4dea5a50ea7a3)) (.leaf 0x1804a95434a190eb8756))) (.fork
      (.fork (.fork (.leaf 0x51c4ea2747) (.leaf 0x5b52964ad143ca1b8f38700))
      (.leaf 0xec1a2ed00a7fb)) (.fork (.fork (.leaf 0x64364fb25f) (.leaf 0x1b50))
      (.leaf 0xb71ce6a504c075b1ab6d0f2757)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10da86b) (.leaf 0x71878bd4b88bfb41d7eca9f4dfa2950d67a73ce1e5ce7072e))
      (.leaf 0x71b698b4b1)) (.fork (.fork (.leaf 0x29c52b291d) (.leaf 0xae3ab4552a7a7))
      (.leaf 0x5bdeb2b17f8912a7d0ca7a7))) (.fork (.fork (.fork (.leaf 0x1e56085)
      (.leaf 0x272329293f45fa2c0ed856d2b452d2703)) (.leaf 0x1954b9253d2588e640a5)) (.fork (.fork
      (.leaf 0x564d9a6cc9) (.leaf 0x16c6ad04de26cd0086d9)) (.leaf 0xdaaed364f2968)))) (.fork (.fork
      (.fork (.fork (.leaf 0x225f12d) (.leaf 0xcfb603ab6d0ca79d)) (.leaf 0x16d4ade52919f89b5))
      (.fork (.fork (.leaf 0x52bd5aea91) (.leaf 0x57295a085e)) (.leaf 0x38d8c065caad8d2d2879)))
      (.fork (.fork (.fork (.leaf 0x44e4ec272f) (.leaf 0x2716b6056da57cf4e739))
      (.leaf 0x68e345da1e679af795b6897)) (.fork (.fork (.leaf 0x52c650723b)
      (.leaf 0x27212448972a55508a77)) (.leaf 0x139a6852d852bc958))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x15b6ad9) (.leaf 0x16d4acaad8d0e886a)) (.leaf 0xa8453d29c147c807)) (.fork
      (.fork (.leaf 0x2ea5522a41) (.leaf 0x576ab97368941c906248a8b53d2588f4e761))
      (.leaf 0x147da39b4199aacc96012d8d51c879))) (.fork (.fork (.fork (.leaf 0x1502737)
      (.leaf 0x1c61da46cfe52d29494749d5a02c06566271d2c691f4029e70f2c701))
      (.leaf 0x22f517068433f9946c9a64832194e495a)) (.fork (.fork (.leaf 0x52be2cf121)
      (.leaf 0x6d8)) (.leaf 0x570648d161568a1b90d6743)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29674ad) (.leaf 0x52f19fcc025b1a8fce900c3)) (.leaf 0xe34715321527c826)) (.fork
      (.fork (.leaf 0x24e2b95) (.leaf 0xa61d2be95328c5b0aaa553ea414cc25892be93e42f1d84eae703))
      (.leaf
      (words [0x86f42f9e74eb46e3, 0x800b625672a55136, 0x5859fccfc67d3325, 0xecd72eb774bda54c,
      0x718f6afb49a])))) (.fork (.fork (.fork (.leaf 0x2a8d0e6805) (.leaf 0x16c2a9f545a194f4e728))
      (.leaf 0x810407a035018)) (.fork (.leaf 0x531e75b353)
      (.leaf 0x295b39a9a949d5a14d015b1ab6d2d086e3b09d5ce7272f))))))

/-- A part of `db6_13`. -/
def db6_13_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782)
      (.leaf 0x5bc2dd36ddb6cd30e9774b091a45d2014ef26833411a00bfc4b4257d0f279d))
      (.leaf 0x576e987473)) (.fork (.fork (.leaf 0x530d176861)
      (.leaf 0xb73cea26d13669ae4d499a6b60)) (.leaf
      (words [0x8744371e9cf38746, 0x802b6154faa452bc, 0x5fe2691338954481, 0xeb573eb815939cfc,
      0x15dca])))) (.fork (.fork (.fork (.leaf 0x36abb51) (.leaf
      (words [0x89d3fe9e58e5e6d9, 0x5a2a7d5382565162, 0x3ed7eeb8b5b0ab69, 0x713b61c54e246e03,
      0xf07a13cf1e50ee87, 0xf505e82d4001ff4f, 0x7e72b391946c9fa4, 0x6d47697b3d9d7ce,
      0x3b03c6fe3]))) (.leaf 0x3429938c92)) (.fork (.fork (.leaf 0x48e5982cad)
      (.leaf 0x6d4767ab6356bab29364804)) (.leaf 0x3349774a8f4392180eb4748)))) (.fork (.fork (.fork
      (.fork (.leaf 0xf307973cb1e54f28) (.leaf
      (words [0x86e4351e8cf1e702, 0x804aeb56baa910f0, 0x732b895b86833411, 0xc1ed2f67f5d4ae75,
      0xe]))) (.leaf 0x89b44b224495b)) (.fork (.fork (.leaf 0x26eaa8b)
      (.leaf 0x14bda57c9fe2e8b6154525890ca747))
      (.leaf 0x1c66aed4ea6519283916ae555b696c4b42588e92732))) (.fork (.fork (.fork
      (.leaf 0x2002743) (.leaf 0x275f35494ac93a487161685b0196c69d14b7a57d0dc7a7))
      (.leaf 0xc04337532887c)) (.fork (.fork (.leaf 0x71b62ff169)
      (.leaf 0x6d2eba35c18ba458625086f))
      (.leaf 0x28e335e9ad4d5a6a93529a832d1738a8f3b09d5ce8e73e))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x54029f94f8a7a) (.leaf 0x71a36a0c035fd27411707a0)) (.leaf 0xc9664632096c0701))
      (.fork (.fork (.leaf 0x296a9c7) (.leaf 0x2bb15caa634e6a52f2519234575806a8b53ba17cf4e72f))
      (.leaf 0xae9c942472b955b1a5a50f274c))) (.fork (.fork (.fork (.leaf 0x217ce8e6d9)
      (.leaf 0x4e6da14adb5689d34e7272f)) (.leaf 0x34199f8bdc5e92f216c6702)) (.fork (.fork
      (.leaf 0x5bde0cf021) (.leaf 0x2db15c7a56341153c760)) (.leaf 0x48ea2c500e7fd)))) (.fork (.fork
      (.fork (.fork (.leaf 0x13909c74e32715388) (.leaf 0x298d3af9cfcd726acc065fb2aa10f07a7))
      (.leaf 0x1a28d0f2f65358894)) (.fork (.fork (.leaf 0x3b25702b77)
      (.leaf 0x15d9ae4c9e22cecc85d82d8953ea8a51f2178ec20c3)) (.leaf 0x15c1680ad890c874c))) (.fork
      (.fork (.fork (.leaf 0x5bbcf4e75d) (.leaf 0x4a4a4fcb62568a5a4f38728)) (.leaf 0x5bc2dda879))
      (.fork (.leaf 0x718e517283) (.leaf 0x19f4b6243a21a90c8752)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x11768b9) (.leaf 0xae5d6ee73735c9ad4d595b6acd53e2900f4e79d))
      (.leaf 0x6d4ebb75bd)) (.fork (.fork (.leaf 0x3fa52b294f)
      (.leaf 0x1c6daefd3069673a69ab4d4a504cc95d3aa45514a804b99e9cea6747))
      (.leaf 0xb782eed74eb6054d2a450e8864))) (.fork (.fork (.fork (.leaf 0x49041820a3)
      (.leaf 0x245aa8454029e92d895e4ad1e9cf3a72f)) (.leaf 0x79c3ab1d30e5c0a2)) (.fork (.fork
      (.leaf 0x38ced07) (.leaf 0x1d8148fa014f40701)) (.leaf 0x8b229c12b07a1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x247b239) (.leaf 0x2ba8a9e4371d6cea4702)) (.leaf 0x1a3ac9160295d67a2))
      (.fork (.fork (.leaf 0x2d8eaa5) (.leaf 0x15d96692ee953e9734af21ad0bc761))
      (.leaf 0x13ae9d234219fccb564d3241514972))) (.fork (.fork (.fork (.leaf 0x4a24f32735)
      (.leaf 0x2518bfc545a57cf4e743)) (.leaf 0xa5752910c0748)) (.fork (.fork (.leaf 0x574e51b245)
      (.leaf 0x1472)) (.leaf
      (words [0x85f3ab9d34e640a3, 0x3309664ae21b90d6, 0xd895b6ad14d62689, 0x46491a4791365fe2,
      0xa8a53d27292539a9, 0xb6ad3129614])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x17bebdd)
      (.leaf 0x3b07b53da5d732b70d046012bad5a28af452a1a50ca8073d19e74e046d9))
      (.leaf 0x26b5242895332976486f)) (.fork (.fork (.leaf 0x44bd53ea77)
      (.leaf 0x13a09cd4e424f92725fc2a014ec7a7))
      (.leaf 0x1369926c4da26510d68532ad806b95552aa7d52a732))) (.fork (.fork (.fork
      (.leaf 0x1b6e72f) (.leaf 0x38db39a8b5b0195b6ad14dfa5cd2b2702)) (.leaf 0xff47f5326170083d))
      (.fork (.fork (.leaf 0x57262d712d) (.leaf 0x76076a35d954c22e4eb40c1))
      (.leaf 0xb6c340153ea95)))) (.fork (.fork (.fork (.fork (.leaf 0x2bab5cf)
      (.leaf 0x8b32b695a8a7d)) (.leaf 0x14c0a5b32fd51c85e)) (.fork (.fork (.leaf 0x2b86bb1)
      (.leaf 0x2eed53e85e)) (.leaf 0x49e16c49694352190eac74c))) (.fork (.fork (.fork
      (.leaf 0x1ff683d) (.leaf 0x17fab615422a04f4e734)) (.leaf 0xdab6d536a5b50)) (.fork
      (.leaf 0x5b86737367) (.leaf 0x29794ad54fa1e50d68684321e70eb474d))))))

/-- A part of `db6_13`. -/
def db6_13_99 : Bank ℕ :=
  .fork db6_13_97 db6_13_98

/-- A part of `db6_13`. -/
def db6_13_100 : Bank ℕ :=
  .fork db6_13_96 db6_13_99

/-- A part of `db6_13`. -/
def db6_13_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe06701)
      (.leaf 0x26ccd065feaa7d0e88644301e74eae74d)) (.leaf 0x68f675b387)) (.fork (.fork
      (.leaf 0x2476865) (.leaf 0x5bdedcf4b99b3448a238c065fc2a55500a704b422bcf4e74d))
      (.leaf 0x1a14d0667d2a7d0f0760))) (.fork (.fork (.fork (.leaf 0x16ecb755ba2dcd6e4)
      (.leaf 0x14b8a5352819fac0356aab45524a9051fa274e90746)) (.leaf 0x1922c8c339d340888)) (.fork
      (.fork (.leaf 0x368abf9) (.leaf 0x1b56da8b3f159891e3d19e10e006d9))
      (.leaf 0x4e8196ecad5c9a9ed482733)))) (.fork (.fork (.fork (.fork (.leaf 0x1958caa) (.leaf
      (words [0x8073d39e74e046d9, 0x37a9b345821d10c8, 0x117faae15652721, 0x36db9da14cfe67e3,
      0xe]))) (.leaf 0x139493e4591a088a7)) (.fork (.fork (.leaf 0x48f552aa81)
      (.leaf 0xda25bb2da75d5a56b41d0bc756)) (.leaf 0x28e2b63))) (.fork (.fork (.fork
      (.leaf 0x1daa72f) (.leaf 0xd1468797b2893)) (.leaf 0xae352b9a0c9bd)) (.fork (.fork
      (.leaf 0x5b862d7137) (.leaf 0x14a7897449224095c3c29d84e9a728)) (.leaf 0x9b44d7a6a895f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x12e296d)
      (.leaf 0xdaa6d4eb9ed046022b595a89b348ea2e515e89b3cb1e14e046e5)) (.leaf 0x7606bb35cf)) (.fork
      (.fork (.leaf 0x48bd2de965) (.leaf 0x5bc67593a69b31e9cec2743)) (.leaf 0x2a012d0738))) (.fork
      (.fork (.fork (.leaf 0x1485) (.leaf 0x68e343d91cc022d855b679c))
      (.leaf 0x15d2adf56aab4112c77e37901820a2)) (.fork (.fork (.leaf 0x45c5e82ed3)
      (.leaf 0x36a4b63)) (.leaf 0x21e10e8872)))) (.fork (.fork (.fork (.fork (.leaf 0x250327d)
      (.leaf
      (words [0x7a13ce9d84eae739, 0x5a0aa954daa510d2, 0x32580ebb15b1ab6d, 0xab4a324fd248680b,
      0x4db73db86da75cb9, 0x38d3b]))) (.leaf 0x11648ad2e2d2b0728)) (.fork (.fork (.leaf 0x3216ad5)
      (.leaf 0x56ba5790d685e)) (.leaf 0x139a94b44da2591226852570f3a728))) (.fork (.fork (.fork
      (.leaf 0x4e54f1a73d) (.leaf 0x15ce600aa6d482868)) (.leaf 0xa39b355776b61)) (.fork (.fork
      (.leaf 0x5ba650b251) (.leaf 0x14a8))
      (.leaf 0x2de16e3941c939958b9456dab412cc8744391d5ce640a3)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x10c285f) (.leaf 0x4e417ecb6156da5c92d80a3)) (.leaf 0x6d5698b4a9))
      (.fork (.fork (.leaf 0x71851628a7) (.leaf 0x14ad56d2a9151ea40)) (.leaf 0xaed574153486a)))
      (.fork (.fork (.fork (.leaf 0xe27) (.leaf 0x2b7f4a88be45a22bf1548a53fb1da8d00))
      (.leaf 0x1918b7452e2511058087)) (.fork (.fork (.leaf 0x51cd996cc1) (.leaf 0x4d99fece046e4))
      (.leaf 0x2dd08783b01d78eb46db)))) (.fork (.fork (.fork (.fork (.leaf 0x2247121)
      (.leaf 0x14bd8bdc5d5520865)) (.leaf 0x9b44d7a6a8973)) (.fork (.fork (.leaf 0x291aa91)
      (.leaf 0xb73d72a97b4b29cfcd9a2f6ad054825a12bc865)) (.leaf 0xe36b01972ab6354fa5a50f2748)))
      (.fork (.fork (.fork (.leaf 0x4494e9a72f)
      (.leaf 0x6cfedc56d4ae14e8a73338e9bd4dc250727591b48d1dd0dd0680a2950e4865))
      (.leaf 0x71b38c4d05)) (.fork (.fork (.leaf 0x52a64e323b) (.leaf 0x14ae))
      (.leaf 0x5bde6cd17e6032b6d5a29684af1e9ceb6700))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x159aacb) (.leaf 0xe36f18675d39a94349e99fcb6053d26f52d879d)) (.leaf 0x4b725912b47fb))
      (.fork (.fork (.leaf 0x2e054d2a41)
      (.leaf 0x16e29d74e2e6a52826603019750a9e548a5b92d085f3d39d4cea0742))
      (.leaf 0x16f1ae552ca4a123c5caad8d5acad153e25a50f274d))) (.fork (.fork (.fork
      (.leaf 0x271cf2e6e3) (.leaf 0x16c4adb568a5b0e780a3))
      (.leaf 0x38c1b486022fdd7b8bd25e42721160798)) (.fork (.fork (.leaf 0x51ce257121)
      (.leaf 0x1b4ab6e52f69533a19c84e3a6d0aa854f21e50e8757)) (.leaf 0x4a4e50cd0867f300d47e962))))
      (.fork (.fork (.fork (.fork (.leaf 0x1494a49524291d48c)
      (.leaf 0x245b1745b1aa112d895e4ad1e9ce7872f)) (.leaf 0x45c22b90087fa)) (.fork (.fork
      (.leaf 0x48d574eb95) (.leaf 0x5dd2a8d0bc761)) (.leaf 0x9d04a5996ea7051f25a12bc79d))) (.fork
      (.fork (.fork (.leaf 0x27451727fb) (.leaf 0x3bdd0dc756)) (.leaf 0x49fa2ccd06)) (.fork
      (.leaf 0x52ce737355) (.leaf 0x6d2e96539093ac8da4691253b09d5ce8672f))))))

/-- A part of `db6_13`. -/
def db6_13_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xebe75b)
      (.leaf 0x94645d22d4d055fe25c92d079d)) (.leaf 0x570e95b473)) (.fork (.fork
      (.leaf 0x51c50d285f) (.leaf 0xa9f43ca1a0f4e757))
      (.leaf 0xa54c5e22c313889144719aabbd5689d6ce9272e))) (.fork (.fork (.fork
      (.leaf 0x1a3ed1e68eb471a36) (.leaf
      (words [0x89d41d20d8f1e084, 0x5b4aca520a6cd162, 0xfb1dd0ed467dafdd, 0x40c16a000ffa7fbb,
      0x51da5ecf672b3919, 0x1b]))) (.leaf 0xa5d529a92548891d4489de4dda)) (.fork (.fork
      (.leaf 0x44d59aaca3) (.leaf 0x14a46839d30e90701)) (.leaf 0x24f927267d2d89500973)))) (.fork
      (.fork (.fork (.fork (.leaf 0xe2c71538a1c4ce24) (.leaf 0x1a14aca48ea2e515e8754329e9cf2c702))
      (.leaf 0x5542a7952891f)) (.fork (.fork (.leaf 0x4d65532a85) (.leaf 0x42f1d70e8e702))
      (.leaf 0xb71c5ae26d13256daa954e0728))) (.fork (.fork (.fork (.leaf 0x1fe2733)
      (.leaf 0x8b5ab412be7a7)) (.leaf 0x8bc32854e0958)) (.fork (.fork (.leaf 0x717e2db167)
      (.leaf 0x136989b44c9992875)) (.leaf 0x5bc17eeaa85532a89482872))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x14bca5c) (.leaf 0x38bcc045fca71915c796)) (.leaf 0x64670037d9)) (.fork
      (.fork (.leaf 0x4e5537a96d) (.leaf 0x15dfae24eba734c064b9217cf4e742))
      (.leaf 0x2b2b2509232e556c6879))) (.fork (.fork (.fork (.leaf 0x1a19)
      (.leaf 0x342980eadb568aa294ee0a3)) (.leaf 0x26d135e9aa26b13449984b6a54929093e)) (.fork (.fork
      (.leaf 0x4e560a6ffb) (.leaf 0x5bd9550878)) (.leaf 0x1a10cfe4e9272123c7fc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x26cf363) (.leaf 0x93f33e96c295b)) (.leaf 0x16e2b6c2ef50f0760)) (.fork
      (.fork (.leaf 0x339d79eb61) (.leaf 0x2db92788b3aef574ea9f4b92178ec2748))
      (.leaf 0x15c1a59cebe7293669ae4a4648923e8b034016c4a704b2229ce780c1))) (.fork (.fork (.fork
      (.leaf 0x577cf4e757) (.leaf 0x14af949c5f62cf11c5b0ab5d5a2a8b53da6f52d29593d39e70e7a0a4))
      (.leaf 0x760e9874bb8bdc5b224911c)) (.fork (.leaf 0x6d5e52f279)
      (.leaf 0xb6e4e4650727e92833f19f4b624b4a1e4eae74c)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x112a893) (.leaf 0xb74aff553e87443721910c07963a91d40e9a702))
      (.leaf 0x6d26ba35bd)) (.fork (.fork (.leaf 0x37252d2941) (.leaf
      (words [0x7a73ce1e34ec2747, 0x74eacb4daa1a50ca, 0x7469833566652ec9, 0x306cfedeb6e7b6b5,
      0x1c65e]))) (.leaf 0x117889c449153ea77))) (.fork (.fork (.fork (.leaf 0x114f) (.leaf
      (words [0x8304131cf0e66703, 0x33c96f4b4a219074, 0xfe97a2bc6545a9ed, 0xb6450e27cd05673a,
      0x6293049722f71748, 0x3f39a9c04a5e5072, 0x4a919488a414eba7, 0x76012ff94bca4a52,
      0xdc90e46722190ac0, 0x1c6]))) (.leaf 0x1a14ada)) (.fork (.fork (.leaf 0x3696cff)
      (.leaf 0x16c6acb551aa4100e752)) (.leaf 0x196eb9f542a9c52b472a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x22fb179) (.leaf 0xcfb56da5c92bc79c)) (.leaf 0x13869be4dc950a742)) (.fork (.fork
      (.leaf 0x57655d2a99) (.leaf 0x2dbb5baadc52bd9a4bba5d4aa7d0d685e3d19d84e90703))
      (.leaf 0x129094334219fccab64d32414f4962))) (.fork (.fork (.fork (.leaf 0x4974ede739)
      (.leaf 0xa39ad85544a904392180ebc747)) (.leaf 0x42f9d30e906d9)) (.fork (.fork
      (.leaf 0x571e4ff243) (.leaf 0xc0)) (.leaf 0xb71ce695b6aa54b49d5ce9a0c3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x17a6bcf) (.leaf 0x54a2190f4e79d)) (.leaf 0x9ae4912258869))
      (.fork (.fork (.leaf 0x44354faa73) (.leaf 0x139a53ba5cd2c47a7))
      (.leaf 0x38db6f794149e64a124491e342980cb955b1ab4153ca7c53d21e4e70735))) (.fork (.fork (.fork
      (.leaf 0x3354eba703) (.leaf 0x24feb6353b29d12dc96c3a11cf0e68732)) (.leaf 0x8213ca9594783))
      (.fork (.fork (.leaf 0x57062bf12d)
      (.leaf 0x71bedb35d5aded29e74939b89644a224cd0b66aaef55d6ad154c257cf4674d))
      (.leaf 0x36a5b4b67da6d0e006d8)))) (.fork (.fork (.fork (.fork (.leaf 0x2b935c5)
      (.leaf 0x25a12c8962)) (.leaf 0x129294432b54f8964)) (.fork (.fork (.leaf 0x2942ba9)
      (.leaf 0xa61d2f695f35e8972d8953e85e)) (.leaf
      (words [0x95c43c21c90d4761, 0x51ca7b53ba5bd2d2, 0x491a14bf65b12a89, 0x594d5250724491f4,
      0x16f6a])))) (.fork (.fork (.fork (.leaf 0x1dc682d) (.leaf 0x49e16c4ad1437a1a90d074c))
      (.leaf 0xb6c5b5ada96d2)) (.fork (.leaf 0x5b4e717363) (.leaf 0x51cd6c4a904301d80ebc747))))))

/-- A part of `db6_13`. -/
def db6_13_103 : Bank ℕ :=
  .fork db6_13_101 db6_13_102

/-- A part of `db6_13`. -/
def db6_13_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe8673f) (.leaf 0x2978bfd54fa1b90d0760))
      (.leaf 0x718e74b399)) (.fork (.fork (.leaf 0x251e8b9) (.leaf 0x5bdd7faadb43c9e9ceae74d))
      (.leaf 0xadec57a2591288932b4553ea77))) (.fork (.fork (.fork (.leaf 0x3017809)
      (.leaf 0x250f27e6832d8d508a7d53b25bd2d272a)) (.leaf 0x36a5b48680ab3136889c)) (.fork (.fork
      (.leaf 0x3cad9f6c8d) (.leaf 0x6d5f6a1b3d5b1a6d523c804))
      (.leaf 0x38d9c669d7ca4650528093f49ea2d4d0a)))) (.fork (.fork (.fork (.fork (.leaf 0x1a02cfd)
      (.leaf 0x14b8601aa3d47e860)) (.leaf 0x75c3a91d20e046e3)) (.fork (.fork (.leaf 0x24cea81)
      (.leaf 0x13a58ba21910bc74d)) (.leaf 0x928c4915a0aa954faa512b80c0))) (.fork (.fork (.fork
      (.leaf 0x1dee757) (.leaf 0x2b891648972b41548a90520257d0d48683d39e74ec274a))
      (.leaf 0xa562e9d0bc746)) (.fork (.fork (.leaf 0x602e2f713f) (.leaf 0x153075b))
      (.leaf 0x573953ea9a54aa1e10dc86a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13569a9)
      (.leaf 0x5b72da4c045fd2eed0e475a)) (.leaf 0x718edd76e1)) (.fork (.fork (.leaf 0x49f537a963)
      (.leaf 0x2178f4e761)) (.leaf 0x54329f14e4a40))) (.fork (.fork (.fork (.leaf 0x2bb60c3)
      (.leaf 0x1922c8c33f9340888)) (.leaf 0x26a1238890330175089444522010ec86c42fa0e9060826)) (.fork
      (.fork (.leaf 0x7195e8af3b) (.leaf 0xa40)) (.leaf 0x4e6a731394)))) (.fork (.fork (.fork
      (.fork (.leaf 0x252b293) (.leaf 0x718f6935d58b5b41d5b6a9f4349e9cf3a701))
      (.leaf 0x14aea522e9d0c0748)) (.fork (.fork (.leaf 0x71a55d2ad5) (.leaf
      (words [0x85e3c29d84e84740, 0x7749b34b925912c4, 0xe3a6c52868973349, 0xe3d6fe9633a49c84,
      0x16dda]))) (.leaf
      (words [0x9684399e74ec272e, 0x24cd006692ee9552, 0xd724a116789644a2, 0x755b76dad5c7ae0c,
      0xb])))) (.fork (.fork (.fork (.leaf 0x52ecf3674d) (.leaf 0x12be7a7))
      (.leaf 0x5522a69520a40)) (.fork (.fork (.leaf 0x6cfe4ff275) (.leaf 0x7fd))
      (.leaf 0x2bbcb635522a410e886e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10f2875) (.leaf 0x13a49d14a1d7f2b93)) (.leaf 0x5b6eb97593)) (.fork (.fork
      (.leaf 0x2b5537a91d) (.leaf 0x1b3f5659fe8f1a6db))
      (.leaf 0x5b82db55caadfd1ee2f116a89c4489a14b63552a8fd0f285f3d39d74e5c701))) (.fork (.fork
      (.fork (.leaf 0xfff) (.leaf 0x3245917673af513489a0)) (.leaf 0x54f21b8eac0c1)) (.fork (.fork
      (.leaf 0x2b9acc9) (.leaf 0x1b3fa57d29e4e0b63568a57cf4274d)) (.leaf 0x1b55601a47d174805))))
      (.fork (.fork (.fork (.fork (.leaf 0x114c8a5452228d144)
      (.leaf 0x71bedb35bda53b3ed80cadb54aa5c90de783)) (.leaf 0x16e6ae752d97ec9c7)) (.fork (.fork
      (.leaf 0x2b42a9f) (.leaf 0x2b410ca85e)) (.leaf 0x6012d8d0e886e43521910bc74c))) (.fork (.fork
      (.fork (.leaf 0x45e4f42729) (.leaf 0x245eb6353e2590e680a3)) (.leaf 0xb785762980c00)) (.fork
      (.fork (.leaf 0x52ee50b23d) (.leaf 0x44bd52a969)) (.leaf 0xb71ce695b6a8b4b49d6ceae74d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b7e) (.leaf 0x54f21b8f4e79d))
      (.leaf 0x7713b61d9c831)) (.fork (.fork (.leaf 0x1a16ad9)
      (.leaf 0x248cb955c4aaa5536a7c53b25c8f4e761))
      (.leaf 0x4d5a4e52506852ff572ab6354f2a5550096243c9e9ce92738))) (.fork (.fork (.fork
      (.leaf 0x155275f) (.leaf 0xae54a0da14adb568a5c90de72f))
      (.leaf 0x27553a068433f996ac9a648321950c96e)) (.fork (.fork (.leaf 0x52ee2eb123)
      (.leaf 0xa5d52c694d39a6852a552be74d)) (.leaf 0x3d31e00ef671a3779930b624182098f3a747))))
      (.fork (.fork (.fork (.fork (.leaf 0x29874c1) (.leaf 0x4a1a4f922f5c4ad8d2c47a1))
      (.leaf 0x20c105664ba99929c836)) (.fork (.fork (.leaf 0x4a4d806b95) (.leaf 0x5b1a5a10bc761))
      (.leaf 0x5766953278680ad8952a875437a1a90be761))) (.fork (.fork (.fork (.leaf 0x2ba5172805)
      (.leaf 0x1b4b946ca1a48ebfc568aa2d4eea3e4b925610dc7a7)) (.leaf 0x45822bd15c)) (.fork
      (.leaf 0x570672335f) (.leaf 0x5b8d6c6adb56821e0eae74c))))))

/-- A part of `db6_13`. -/
def db6_13_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d31e90f447a0) (.leaf
      (words [0x94849f21e50c875d, 0x3589a24b4a5712a4, 0xe516c6aa854faa45, 0xbf44e5a00cd36032,
      0xdcadc564e97b2478, 0x2def6]))) (.leaf 0x5f66923487)) (.fork (.fork (.leaf 0x574516286b)
      (.leaf 0x2b8d5c556d2a91532a40)) (.leaf 0x19f6b63))) (.fork (.fork (.fork (.leaf 0x38cbc61)
      (.leaf
      (words [0x83a418209900a733, 0x2d291d44a2229100, 0xd855c2a80533a5bd, 0x64b8a9c48da764ca,
      0x4279f3cf1dd0ed47, 0x946c5c5ff0f]))) (.leaf 0x1c00dc46d8)) (.fork (.fork
      (.leaf 0x49eda16cad) (.leaf 0xaec56ed6c675c)) (.leaf 0xae5ca0e4e525167d2d892c6865)))) (.fork
      (.fork (.fork (.fork (.leaf 0xff87fb3fd1fe4ff0) (.leaf 0x38ded006032b5d15e878432201cf1e702))
      (.leaf 0x928491a478963)) (.fork (.fork (.leaf 0x4e455a2a8b) (.leaf 0x2da73a59ca4da159aa8a))
      (.leaf 0x14b29cfcd9a6c1355941c9462fcd0a6032fd92d086e))) (.fork (.fork (.fork
      (.leaf 0x203275d) (.leaf 0xe34ce2e6ccd045b1aa2d0ca7a7)) (.leaf 0x1c60682ab5937c8a6)) (.fork
      (.fork (.leaf 0x4dde4bf22d) (.leaf 0x1133568a57ceb6756))
      (.leaf 0x2db95c9ac9d319a0ab6255421d50d0864))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x54a2a49520a8e) (.leaf 0x301d80467f3375334882)) (.leaf 0x10427953849594783)) (.fork
      (.fork (.leaf 0x2db69bd) (.leaf 0xaec573a6d136354f25a10d07a7))
      (.leaf 0x33257fab6354f21b8eb6749))) (.fork (.fork (.fork (.leaf 0x2294f1a6d9)
      (.leaf 0x15ca941b4295b6ad14b92251114880437a098e5e700))
      (.leaf 0x25052786022fe97b8bd25e42e4d2d0738)) (.fork (.fork (.leaf 0x48e624310d)
      (.leaf 0x14a45682aa50f0760)) (.leaf 0x26fcffa6e5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2733395) (.leaf 0x2e554e2a3f)) (.leaf 0xe316d297f279a)) (.fork (.fork
      (.leaf 0x443572ab8b) (.leaf 0x25272869202b5d5a2aa354328fd2d2701))
      (.leaf 0x1c5fda5d71e72317e6832b695a2aa854fa7250de79d))) (.fork (.fork (.fork
      (.leaf 0x6434f1a76f) (.leaf 0x572e5072754b4a1a8ea2733)) (.leaf 0xa39ad8d544a904392180ea2748))
      (.fork (.leaf 0x71b651f283) (.leaf 0x6852d895a08784321d84eae74c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12aa951) (.leaf
      (words [0x95c48ea18900e7a7, 0x7ecae1566a9f52bc, 0x489a14cfc67d2fe1, 0xe7d72eb7739a8924,
      0xa]))) (.leaf 0x7186ba35c7)) (.fork (.fork (.leaf 0x223a95f) (.leaf 0xa5921b8f4e756))
      (.leaf 0x1170601a9c547e95a))) (.fork (.fork (.fork (.leaf 0x24fe0a5) (.leaf 0x648d33c886))
      (.leaf 0xad054a2a014ec0c0)) (.fork (.fork (.leaf 0x4a05c42dc7)
      (.leaf 0x7606bb14c0a5233f16c6adb5672b2952089d)) (.leaf 0x1b4d8bac5a92bc79d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x248f245) (.leaf 0x117589144717f879d3b09d5ce56702))
      (.leaf 0x2b695a0a41)) (.fork (.fork (.leaf 0x5b855b6aa7) (.leaf 0xaecaa7d0d685e))
      (.leaf 0xd1834219fccf364d3241354892))) (.fork (.fork (.fork (.leaf 0x4d4ce9a741)
      (.leaf 0x135e92344b90dc860)) (.leaf 0x575a2e4ff86e4)) (.fork (.fork (.leaf 0x575e527247)
      (.leaf 0x751)) (.leaf 0xe34db72b9cd005b1aa950e48644301d74ea0748))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1806c01) (.leaf 0x6d2f67f4a068333f9804ad448ea2e515e8643d19e0ce046d9))
      (.leaf 0x9b44942270879)) (.fork (.fork (.leaf 0x228aa73) (.leaf 0x7a7))
      (.leaf 0x138c91d48e1980ba85cea5cd0be749))) (.fork (.fork (.fork (.leaf 0x1baa749)
      (.leaf 0xb6354329c52de79d)) (.leaf 0x93f4599a0c8a5)) (.fork (.fork (.leaf 0x574e2e712f)
      (.leaf 0x3b03b51aecaa60eb40c1)) (.leaf 0xb715729a14a95)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2bbf5d9) (.leaf 0x294d4a09c849e24ed27293848e624ad00)) (.leaf 0x15deaea332553c86e))
      (.fork (.fork (.leaf 0x5b9d7eebbb) (.leaf 0x44ce25885e3ad9cc8e000c2))
      (.leaf 0x2b972795fb2d892d096643c21c90de86a4321d84ea274c))) (.fork (.fork (.fork
      (.leaf 0x2246865) (.leaf 0x5b0a1e50d67a7)) (.leaf 0x28fb4735b1aa410c075d)) (.fork
      (.leaf 0x5bd675f367) (.leaf
      (words [0x79c3a61d24e780c0, 0x2b89524a424f90e8, 0xa7d51ca8a4cc2599, 0x39ce6e6c6cfa5b12,
      0xdeae5571ab8548ca, 0x15])))))))

/-- A part of `db6_13`. -/
def db6_13_106 : Bank ℕ :=
  .fork db6_13_104 db6_13_105

/-- A part of `db6_13`. -/
def db6_13_107 : Bank ℕ :=
  .fork db6_13_103 db6_13_106

/-- A part of `db6_13`. -/
def db6_13_108 : Bank ℕ :=
  .fork db6_13_100 db6_13_107

/-- A part of `db6_13`. -/
def db6_13_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdb66d9)
      (.leaf 0x1b4aae32fd9548a9f43c9e74eae74c)) (.leaf 0x6466743379)) (.fork (.fork
      (.leaf 0x22da8b1) (.leaf 0x5b0a1e0f4e756)) (.leaf 0x21e50c085e))) (.fork (.fork (.fork
      (.leaf 0x2dc76db) (.leaf 0x52ca479124568a1e10c8743)) (.leaf 0x180ec023375334882)) (.fork
      (.fork (.leaf 0x68bd7eebd9) (.leaf 0x2d8153e85e))
      (.leaf 0x2b895ba93cafdd6c486a4342190ec274c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x64e3269930c96) (.leaf 0xb6343a21a90c874c)) (.leaf 0x139093c4581a0089d)) (.fork
      (.fork (.leaf 0x48bd50ea7d) (.leaf 0x799)) (.leaf 0x16f79d7cd4596ea9f548aa112e07a7))) (.fork
      (.fork (.fork (.leaf 0x1c6a7a7) (.leaf 0x2d855b6ad1)) (.leaf 0x566a904999)) (.fork (.fork
      (.leaf 0x5b5e2bf139) (.leaf 0x2b7b3a48bc45aa2c913489434015d6a984b925b913a8783d19e3cea274d))
      (.leaf 0x2da4d065b1aa7d52a878))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12d2965)
      (.leaf 0xae5c5ae25912256da570e9a72f)) (.leaf 0x71bebbb5c9)) (.fork (.fork
      (.leaf 0x45c539295b) (.leaf 0x94845ad51e7a7))
      (.leaf 0x2def6e7b71db4e50717e601ad8d5b6a3f4b121e4f4e701))) (.fork (.fork (.fork
      (.leaf 0x1397) (.leaf 0x26eaa88)) (.leaf 0x9d14e3a6f53709a93ba1ba00c0)) (.fork (.fork
      (.leaf 0x415de7eec7) (.leaf 0xda952a16c6a95)) (.leaf 0x4a4a510d0867f32b54f8964)))) (.fork
      (.fork (.fork (.fork (.leaf 0x24ef275) (.leaf
      (words [0x8693ce9d5ce92738, 0x7f8bb256daa6d2bc, 0xa31e0cdee67e3329, 0xe5d6f697b4ad9a94,
      0xeab70db4ed856b8a, 0x369b6]))) (.leaf 0x104e8222e052a0838)) (.fork (.fork (.leaf 0x3202acb)
      (.leaf 0xa38a1ad0bc760)) (.leaf 0x16c68744352190ea474c))) (.fork (.fork (.fork
      (.leaf 0x4dd4ede743) (.leaf 0x2bbf5cea5434017ecb614379e9cf3879a)) (.leaf 0xa9e54d2a610dc0c1))
      (.fork (.fork (.leaf 0x5b8e507251) (.leaf 0x1b4a))
      (.leaf 0x5bdedc74a48b5b3f195abfa5b1ab6d5208794342180eba750)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x41e20e9070836)
      (.leaf 0x16f0b6ed752b274c6a57d1cd80cada54fa1e50e88644301e70ec0756)) (.leaf 0x6d4e9874a5))
      (.fork (.fork (.leaf 0x6d2516289d) (.leaf 0x6032b450c87a7))
      (.leaf 0x5bc2bad593a5ec5fe27112267f33f17ecb635672a7d47e8794322180f4e702))) (.fork (.fork
      (.fork (.leaf 0x1bbe0c3) (.leaf 0x8bdc5c62cf12156d2a29500a3e453a1b10ca805))
      (.leaf 0xc845b62951278824)) (.fork (.fork (.leaf 0x4e55a0acb5)
      (.leaf 0x5756b8b4c4a5dd2c293949292248fa2e91245b1ab452d27603ae1d34e9072a))
      (.leaf 0x5bd675b362)))) (.fork (.fork (.fork (.fork (.leaf 0x20cb061)
      (.leaf 0x1a14b6156da194f4e79d)) (.leaf 0x9b34d726a496f)) (.fork (.fork (.leaf 0x2906a91)
      (.leaf 0xa61d2f57ecad054329012e495e432a014f420a3)) (.leaf 0x56ed0d4752))) (.fork (.fork
      (.fork (.leaf 0x4454e7a729) (.leaf 0x38db6f7b775b695b68a543c1e9cf1a6db))
      (.leaf 0xd0668233f19f4b63)) (.fork (.fork (.leaf 0x51f649b239) (.leaf 0x15c6a592a54eac750))
      (.leaf
      (words [0x8793d19e74eae74d, 0x2e49664af257127c, 0xd895a29ac4d12661, 0x494d51a02bfc5dda,
      0xd2a6252c294f49ca, 0x16])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x154aaa3)
      (.leaf 0x15955b1a1d10d475d)) (.leaf 0x73c3991ca0e006db)) (.fork (.fork (.leaf 0x76053a29c7)
      (.leaf 0x2b973ae9c5cd6a504c0654a217cf4e750))
      (.leaf 0x572a9653699484a1a4facb7655afd973aad6568aa192c4742))) (.fork (.fork (.fork
      (.leaf 0x26ccf066e3) (.leaf 0x94845e97f8adb568a9dd2e40a3)) (.leaf 0x5fe2fdcc045fd2f15330880))
      (.fork (.fork (.leaf 0x4e362bb117) (.leaf 0x54aa2e50de6db)) (.leaf 0x48bd95aca1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x275f3ad)
      (.leaf 0x2749283939c941a14bf85fb2b6d2e49593d39d58e9a743)) (.leaf 0x7a03cb1c04dc46d8)) (.fork
      (.fork (.leaf 0x45ed806b8b) (.leaf 0x57729532785b1aaa152296842f1d84e92701))
      (.leaf 0x15cbaddd30e95f16a890b3e96c486f))) (.fork (.fork (.fork (.leaf 0x26f514a7fb)
      (.leaf 0x4039decdde5b120e90608263d39e74eb6747)) (.leaf 0x2496cab5c9aa890e475a)) (.fork
      (.leaf 0x52a6723355)
      (.leaf 0x36893a49454a124f92758b533f97f8b6156829c147c96c4b225892bc73c))))))

/-- A part of `db6_13`. -/
def db6_13_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeaa753)
      (.leaf 0x36a96e9aeaab6d546a9f54aaa2d4ee96943721acf34756)) (.leaf 0x56568fb473)) (.fork (.fork
      (.leaf 0x26f688d) (.leaf 0x5fe21e4f4e757)) (.leaf 0x8b545812bc72e))) (.fork (.fork (.fork
      (.leaf 0x324f923) (.leaf 0xd9fa274f0a6d9)) (.leaf 0x8b9457a2951408964489da8dbc)) (.fork
      (.fork (.leaf 0x445d96eca3) (.leaf 0x719697b4a8)) (.leaf
      (words [0x8653ab9d30e70703, 0x53ca414b925790d6, 0x495a0ac025b0ab6d, 0x27492a48d23d8b54,
      0x44b71571294b3949, 0x3695b]))))) (.fork (.fork (.fork (.fork (.leaf 0x1b92dc5)
      (.leaf 0x1c66ade52b5a14bf645ca2bd0ea865)) (.leaf 0xaa454d2a4148091d)) (.fork (.fork
      (.leaf 0x4d3d51ea85) (.leaf 0x2b94b635682178ec2757)) (.leaf
      (words [0x8793d39d5ce5c728, 0x714ace54faa114e0, 0xa09a14cb76032e75, 0x69d77a98d36394b4,
      0xb])))) (.fork (.fork (.fork (.leaf 0x1e8e7a7) (.leaf 0x491a48916b56829012be7a7))
      (.leaf 0x38ccc05)) (.fork (.fork (.leaf 0x6d562fb15f) (.leaf 0x6d4f67acfc56bab311766e5))
      (.leaf 0xa592b450c874c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13a49d0)
      (.leaf 0x1c6de30ed536a14c7a5952ba952cfe44d217d00c797)) (.leaf 0x7606de36e7)) (.fork (.fork
      (.leaf 0x26ce973) (.leaf 0xe36dbbadc55c8ae14e6e6bebbb5d99e9cec2743))
      (.leaf 0x56564a0b955b1aa510f27a7))) (.fork (.fork (.fork (.leaf 0x32060df)
      (.leaf 0x273727f56dab454ee0a3)) (.leaf 0x249924291c32b17289ac4d126612e09694ae254929093e))
      (.fork (.fork (.leaf 0x4a0e0a6ff9) (.leaf 0x1b53aecd2b29514a0568aaa0f4278d))
      (.leaf 0x5bdadd8d0867f3355550878)))) (.fork (.fork (.fork (.fork (.leaf 0x26bb35b) (.leaf
      (words [0x95e4ae2568e9a702, 0x54aa955432a014e0, 0x19808bfa5c9ab6d, 0x27492226d12267f3,
      0x9a94349f24e52509, 0xb7a5bba75d3]))) (.leaf 0x16deb6a2eed0e875c)) (.fork (.fork
      (.leaf 0x3325762b61) (.leaf 0x570272116589cae9d522a84540a8f90bc748))
      (.leaf 0x127e93a2e4d6c4964))) (.fork (.fork (.fork (.leaf 0x575cf4e751)
      (.leaf 0x1b4db742d855a2a9e54025c12b891d43a2180f4e79c))
      (.leaf 0x2bbd5aead2531a91900e77b3bb180caa94cc25c12cc95c49f1e9ceb875a)) (.fork
      (.leaf 0x6d4e527275) (.leaf 0x2dc739a5b1ab6d0f2757)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x111a88b) (.leaf 0xe36d72a8faa8e45ca1a10bc746)) (.leaf 0x6cf6b8b5bb)) (.fork
      (.fork (.leaf 0x192294b) (.leaf
      (words [0x9643d39d84e70732, 0x992c065d3ab2d522, 0x90a47d23a91a45f9, 0x73d30696728e928c,
      0x38cb6f5b]))) (.leaf 0x2b2acc15b1aa690d4752))) (.fork (.fork (.fork (.leaf 0x1131)
      (.leaf 0x18045feaf195b6ad14d12228f38700)) (.leaf 0xcfc56626d1138784)) (.fork (.fork
      (.leaf 0x63e59e2ce7) (.leaf 0x36935cfae5ca1d97eb6356fab4155286f3d09d84ea2749))
      (.leaf 0x443573ab61)))) (.fork (.fork (.fork (.fork (.leaf 0x22e7171)
      (.leaf 0xcfb5fe2b6d0de79d)) (.leaf 0xbd85e72f116c0a3f)) (.fork (.fork (.leaf 0x571d5aea9b)
      (.leaf 0xb755b76dad28d6692ee96c4ad1554aa7d2e69664af25710e6761))
      (.leaf 0x68433f9934c9045c22b90087fa))) (.fork (.fork (.fork (.leaf 0x492ceb6733)
      (.leaf 0x1b4b9d2c5c5a00aa9545a57cf4e79d)) (.leaf 0x33cd9be703)) (.fork (.fork
      (.leaf 0x56fe4f3245) (.leaf 0x15df)) (.leaf 0x5b8e734adb54525a4eae74d))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1796bc7) (.leaf 0x760f8c3b536852b451728a5439201cf3a702))
      (.leaf 0x269d23688f32f974c865)) (.fork (.fork (.leaf 0x3fd54faa69)
      (.leaf 0x4d7e48ca8753b9e9cec272f)) (.leaf 0x2b83250923b3e972a96843c9ce0e64728))) (.fork
      (.fork (.fork (.leaf 0x3304e92703) (.leaf 0x9cd4a0a4fd22d685ab6d5a2973))
      (.leaf 0x38d1c5e685b3f9934c906432b513788a4)) (.fork (.fork (.leaf 0x56f62bb12b)
      (.leaf 0x2b8ed00551aa6cf466e2)) (.leaf 0xb692b41598a99)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2b835bf) (.leaf 0x32ad6c4ada4b42588e70732)) (.leaf 0x129094332ad4f4962)) (.fork
      (.fork (.leaf 0x51cd766ba9) (.leaf 0x946aa7d0bc761)) (.leaf 0x53b2578f4e79d))) (.fork (.fork
      (.fork (.leaf 0x1b8e829) (.leaf 0x57016c2ad154821e10dc7a7)) (.leaf 0xa54529a9494a0)) (.fork
      (.leaf 0x577e75b35d) (.leaf 0x25c92d895b))))))

/-- A part of `db6_13`. -/
def db6_13_111 : Bank ℕ :=
  .fork db6_13_109 db6_13_110

/-- A part of `db6_13`. -/
def db6_13_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a11d00e7c73c) (.leaf
      (words [0x9724b81e9cf3a75d, 0xa0cbf65b12b5d546, 0xe4249d24889b4471, 0xa56d12dd36d9a5dc,
      0x1b55d]))) (.leaf 0x6d5e75f391)) (.fork (.fork (.leaf 0x24e289d) (.leaf
      (words [0x8793d39d5ce700c1, 0x269120669b2b580c, 0x6aab4128291d45fa, 0x7bd772ba55c8ada5,
      0xb]))) (.leaf 0x1164899c4b224475b))) (.fork (.fork (.fork (.leaf 0x2fc57e0)
      (.leaf 0xa5952c295d4a456aaa510c8807)) (.leaf 0xdaa6d299faace)) (.fork (.fork
      (.leaf 0x388da16c89) (.leaf 0xaed34296c674d)) (.leaf 0x13a565baa2950c79d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19facfb) (.leaf
      (words [0x95e43ca17ce040c1, 0xdf8cfe6032b6d2cc, 0x6aa73717e8914051, 0x7bdb9ebb95c8ada5,
      0xb]))) (.leaf 0x13a894845e18008bb)) (.fork (.fork (.leaf 0x24baa81) (.leaf 0x54721910bc74d))
      (.leaf 0x16f75caad8d53ea9443ca180f4e74d))) (.fork (.fork (.fork (.leaf 0x1dda74d)
      (.leaf 0x137e7a03cb1e0ce026e2)) (.leaf 0x8b22e252b0728)) (.fork (.fork (.leaf 0x5bde2ff139)
      (.leaf 0x1d81aecb40153075a)) (.leaf 0xa5cb42d53ea9543c21d50d285e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x134a99f) (.leaf 0x5b8adb0c045fd2ef50f0760)) (.leaf 0x6d56deb6d9))
      (.fork (.fork (.leaf 0x249e969) (.leaf 0x38db6f142f1e9cec2742))
      (.leaf 0x56ea6d328289cad8d53ea95))) (.fork (.fork (.fork (.leaf 0x2b720c3)
      (.leaf 0x9d73018e7272f)) (.leaf 0xd0867f3269920c8645c22b90087fa)) (.fork (.fork
      (.leaf 0x5755e7eef7) (.leaf 0x16c66da)) (.leaf 0x1a10cfe45c22b90087fa)))) (.fork (.fork
      (.fork (.fork (.leaf 0x251b28b) (.leaf 0x301d5b68793d31e74eac701))
      (.leaf 0x13949c52e7d2d873c)) (.fork (.fork (.leaf 0x6d455d2acb)
      (.leaf 0x3b02b624dfa47914a804)) (.leaf 0xa5952a10c874c))) (.fork (.fork (.fork
      (.leaf 0x5234ede74d) (.leaf 0x16e85b12a79538861)) (.leaf 0x4a4a2f4c02)) (.fork (.fork
      (.leaf 0x648652f25d) (.leaf 0x1b3c)) (.leaf 0x9cd45919f4b935b1ab6d2be742)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10ea873) (.leaf
      (words [0x8643d39e70e5c72c, 0x2e49644b121ad0d0, 0xb4153ea8b53929c1, 0xb0b41da02bf65c9a,
      0x52f62ff16a8]))) (.leaf 0x760e9874b9)) (.fork (.fork (.leaf 0x2a152da91d) (.leaf 0x15a27a7))
      (.leaf 0x2dc716a6853349716b63552a1e4eba701))) (.fork (.fork (.fork (.leaf 0x1e96087)
      (.leaf 0x138a68533f96c4adb4b625a4e78734)) (.leaf 0xcc05d42a410c0748)) (.fork (.fork
      (.leaf 0x570da0ecc9) (.leaf 0xa6252c29394928053bc96c6ad14dfa5a12bc6e5))
      (.leaf 0x139a9c830117f4bdc5e92f212e4742)))) (.fork (.fork (.fork (.fork (.leaf 0x226f135)
      (.leaf 0x56dab450dc756)) (.leaf 0x16e2ae552c9a149bd)) (.fork (.fork (.leaf 0x564d546a99)
      (.leaf 0xad0554a1d50ca85e)) (.leaf 0xa632a510c879d))) (.fork (.fork (.fork
      (.leaf 0x459cf1e72b) (.leaf 0x12925b0257cf4e743)) (.leaf 0x3461a28d0f33c57b6897)) (.fork
      (.fork (.leaf 0x52e6513239) (.leaf 0x717eb8aa95)) (.leaf 0x110d5b0aa112d873c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x16c6b61)
      (.leaf 0xb7157199f8adb5672b295488784352190ea4702)) (.leaf 0x6e53701b6c827)) (.fork (.fork
      (.leaf 0x2ef554aa41) (.leaf 0x2216b63))
      (.leaf 0x2bbd4c69b4c941956c065ee2f49790aa254fa9e92c4879))) (.fork (.fork (.fork
      (.leaf 0x152a74b) (.leaf 0x56dab454ee0a3)) (.leaf 0x252528868433f995ac9a64832194f8964))
      (.fork (.fork (.leaf 0x52c62d3125) (.leaf
      (words [0x95c48e9e8ce9a6e3, 0x514a854dea6d52e0, 0x4159f8adb566aa61, 0xd24da250927a8ae3,
      0x6d2a9634a69]))) (.leaf 0x1a37)))) (.fork (.fork (.fork (.fork (.leaf 0x29774b9)
      (.leaf 0x24a0adb568a5c90f072f)) (.leaf 0x1e90f3e647a97128882c)) (.fork (.fork
      (.leaf 0x4a257f2b95) (.leaf 0x52a56c6aa94b4257d0bc761))
      (.leaf 0xe3652f64f116a8904471a0ac026002ff12be79d))) (.fork (.fork (.fork (.leaf 0x2b5514a805)
      (.leaf 0xb615682a2cf4e79d)) (.leaf 0x83341920c105e)) (.fork (.leaf 0x56ee717359)
      (.leaf 0x16e3b69d71695b4a9a3eb41d80cbf65682aa10f0875435217ceae749))))))

/-- A part of `db6_13`. -/
def db6_13_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf32797) (.leaf 0x14bc54fa1b90d0760))
      (.leaf 0x5ba697347d)) (.fork (.fork (.leaf 0x56f513a86b) (.leaf 0xd9ec5ada16cfa))
      (.leaf 0x16d8a5ed2be2ff12288e3005752b6156d2a7cf4872e))) (.fork (.fork (.fork
      (.leaf 0x1c64e3171838bdc5c) (.leaf
      (words [0xa41452a275060087, 0xdb0bf7570a9f54ce, 0xcf1e64f287743b89, 0xc8ca365030437a13,
      0x36973959]))) (.leaf 0x15dcae456d2b5535c9224051df80c1)) (.fork (.fork (.leaf 0x49359aacad)
      (.leaf 0x1b51da5db9eda7595a61d2be94116a67ead8d5aa9b244d21bd00875c)) (.leaf
      (words [0x9594329d30e78738, 0x53ca3e4b925b12bc, 0x349968bba5b0aa91, 0x2348f62d4cfc67d3,
      0xc4a524e2e6bd24a9, 0x6d2b6895]))))) (.fork (.fork (.fork (.fork (.leaf 0xf447a13d01e7cf3c)
      (.leaf 0x16d8ae23419a08ad754da194f1e702)) (.leaf 0x226912a890328971495f)) (.fork (.fork
      (.leaf 0x26fea8b) (.leaf 0x1b4db71d30e97b4af9d245d16c2ad04b92194eae747))
      (.leaf 0x2b7727e928c91248523e91d48da46917e67d301973ab954b72590e92743))) (.fork (.fork (.fork
      (.leaf 0x201e753) (.leaf 0x9d7cd5252b244921328d80cb63568a7452be86e4321e5ce726db))
      (.leaf 0x1b5067dab2936489a)) (.fork (.fork (.leaf 0x760e2f7171)
      (.leaf 0x2ddb4c4a5dd2c249f17489c2a552bc756)) (.leaf 0x1a0ed00))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x5452a2150ca84) (.leaf 0xc866409808bfa5e8a67910c76e))
      (.leaf 0x7f83b61b80737)) (.fork (.fork (.leaf 0x2b869bf)
      (.leaf 0xaefd72a73536860325cd0be7a7)) (.leaf 0xac9c8f16c6a954b4a1e4e9a746))) (.fork (.fork
      (.fork (.leaf 0x21cceb66d9) (.leaf 0x245ab6353925c92de72a))
      (.leaf 0x24f92726022fe97b8bd25e42e4d2c4732)) (.fork (.fork (.leaf 0x71be0cb051)
      (.leaf 0xad15542a650de6e3)) (.leaf 0x1b4b6022fdd7b8bd25e42b314829c83d31e60dca6d9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x271f38d) (.leaf 0x1286941c941726adb540256d0f074d))
      (.leaf 0x38c1b485fba721160798)) (.fork (.fork (.leaf 0x3cfd7eeb75)
      (.leaf 0x13a994645ed774ad7551a178ec20c3))
      (.leaf 0x6d2e7513a49d0ce7a52522d8bc45b22bebfc5b0a9f12e496c))) (.fork (.fork (.fork
      (.leaf 0x5f64ee2767) (.leaf 0x52ce5072755b0ab6d0dc733)) (.leaf 0x21d10d4860)) (.fork
      (.leaf 0x71a652327d) (.leaf 0x2db939a928459d6c4adb4b421e4eae74c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4a5252128c944)
      (.leaf 0x139a68533f180cbf8570ab3538e95f3d39e64e046e5)) (.leaf 0x6d56bbb5c1)) (.fork (.fork
      (.leaf 0x44552da959) (.leaf 0x577eba2cca6032fe1764a8a54025c90dc8694301e9ce5e6db))
      (.leaf 0x1593891c029de4b635482a38e90746))) (.fork (.fork (.fork (.leaf 0x24a60a5)
      (.leaf 0x24b8c065e8af195b6ad14b7a5a511a7a7)) (.leaf 0x7a63b01d58e840a4)) (.fork (.fork
      (.leaf 0x3b25b62da7) (.leaf 0x1c60683ab4123e89b4029e3cf06702))
      (.leaf 0xec0ed25800adf45c2014ff67a0)))) (.fork (.fork (.fork (.fork (.leaf 0x248b241)
      (.leaf 0x680301d5b696943c21b8f3a743)) (.leaf 0xad456528fd238804)) (.fork (.fork
      (.leaf 0x5b5559aaa5) (.leaf 0x5bb29874af5b12aa553e9724af25710bc757))
      (.leaf 0x16f6b7634219fccd564d3241550878))) (.fork (.fork (.fork (.leaf 0x4a4cf46735)
      (.leaf 0x36976d8946c9422e31616802a7d50295f)) (.leaf 0xbd45e82f393480e1)) (.fork (.fork
      (.leaf 0x576e527243) (.leaf 0x91c)) (.leaf 0x1d84eae74d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x17fabf7) (.leaf 0x1b53aedb419804bf94342190f46702))
      (.leaf 0x26c524a8993349774875)) (.fork (.fork (.leaf 0x2276a73) (.leaf 0x10ca7a7))
      (.leaf 0x12c6959))) (.fork (.fork (.fork (.leaf 0x1b82739) (.leaf 0x128256dab452e6958))
      (.leaf 0x494a274881)) (.fork (.fork (.leaf 0x574e2eb12d)
      (.leaf 0x1c5fd9edb76db33a49cacda15a2a844dea6d52e4970))
      (.leaf 0x15d4ae852f674923c8b845ae25ed0a4b4257d0f279d3ae9cf8e520c1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15deaee576abb15d6) (.leaf 0x16c6a7d53929c52de79d))
      (.leaf 0x14c2a5c3305520860)) (.fork (.fork (.leaf 0x5765802bb1)
      (.leaf 0x15c0a56ce9250924e92544b99aaba95b0ab515209644af2178e6872e))
      (.leaf 0x5746b972888b5b3e97f0bf65b125a10de751))) (.fork (.fork (.fork (.leaf 0x4165162839)
      (.leaf 0x5bdd7fab61540a1e50d67a7)) (.leaf 0x2e7d716b63)) (.fork (.leaf 0x5b9e73f363)
      (.leaf 0x54fa1d0f387603ae9d68e9a700))))))

/-- A part of `db6_13`. -/
def db6_13_114 : Bank ℕ :=
  .fork db6_13_112 db6_13_113

/-- A part of `db6_13`. -/
def db6_13_115 : Bank ℕ :=
  .fork db6_13_111 db6_13_114

/-- A part of `db6_13`. -/
def db6_13_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e72b) (.leaf 0xd004b99e9cf3a73e))
      (.leaf 0x6d2e747391)) (.fork (.fork (.leaf 0x248a86f) (.leaf 0xadb43ca1a8f4e757))
      (.leaf 0x2deecfa54fa1e10bc760))) (.fork (.fork (.fork (.leaf 0x2dd76e9) (.leaf
      (words [0x8784039d30e5e6db, 0x5a2a734ae256913a, 0x1dd0d066802d8d, 0xbd48ea2c312288e4,
      0xa99d64e6271f3849, 0x36954]))) (.leaf 0x1a3ad1833c5354892)) (.fork (.fork (.leaf 0x36aac07)
      (.leaf 0x861)) (.leaf 0x116056da578e5c728)))) (.fork (.fork (.fork (.fork (.leaf 0x1994cc8)
      (.leaf 0xb69ab6d0f0874)) (.leaf 0x13a094445c17f08af)) (.fork (.fork (.leaf 0x491d53ea81)
      (.leaf 0x36a5b4867da270ff66d9)) (.leaf 0xd0b5caad8d0f2860))) (.fork (.fork (.fork
      (.leaf 0x1dbe739) (.leaf 0x5202478dc86d8)) (.leaf 0xaed53098049d1)) (.fork (.fork
      (.leaf 0x5b8e2d7139) (.leaf 0x1b51a61d2c294f39093cc029de4ad14e8a5c92e0968))
      (.leaf 0x16c6a9f54aa57cf3a0a5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12e6971)
      (.leaf 0x6d4e970d07601aa410c0748)) (.leaf 0x6d16ddb6d3)) (.fork (.fork (.leaf 0x2476969)
      (.leaf 0xe36db85536a8a42f1e9cec2742)) (.leaf 0xc87))) (.fork (.fork (.fork (.leaf 0x14ab)
      (.leaf 0x4a31a0cb6256da5c92d095a4ac1e9cf3a732)) (.leaf 0xb755b5ad856b889b3c19bdc0a2)) (.fork
      (.fork (.leaf 0x4a0de76ee1) (.leaf 0x576d6c6ad0)) (.leaf 0x16f0b745b99a10cfe5b0a9050e8760))))
      (.fork (.fork (.fork (.fork (.leaf 0x128c9454a2250d284)
      (.leaf 0x301d5b68784371e98f3a7573a51cd8e58701)) (.leaf 0x127e93a2e4d2c8734)) (.fork (.fork
      (.leaf 0x343ead1) (.leaf 0x530695f3635dead89546a914b4a5790bc761))
      (.leaf 0x16edae81e58ec2749))) (.fork (.fork (.fork (.leaf 0x4ea4f4273d)
      (.leaf 0x71b36ab5deae0c5ee2c2cfb5feab454e295f43c21a90d07a7)) (.leaf 0xe34a6f514a7fd)) (.fork
      (.fork (.leaf 0x5bde52b24f) (.leaf 0xcfd))
      (.leaf 0x16f7b71db5696539f94b45ad6c6adb56821e50d0757)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x43721b10d4868) (.leaf 0x5bdedcd29793ec93195ab63565a5a50f2701))
      (.leaf 0x718e97b4b1)) (.fork (.fork (.leaf 0x760d1768b1) (.leaf 0x367b4ad93c2b450ca7a7))
      (.leaf 0xadd564d6c0aa554a21d10e4864))) (.fork (.fork (.fork (.leaf 0x3b6414a085) (.leaf
      (words [0x72f3819b68db2084, 0xf4879d3c29d00e66, 0x57123a8bb43620e8, 0x6d2b454faa77533a,
      0xe276c32dd7eeae15, 0x3905e8003fe9dd0e, 0xee2e31678afc49a2, 0x8ca3650327692745,
      0x4da8d73275f3959c, 0x71bf8bdb5]))) (.leaf 0xca25c529c92b472a)) (.fork (.fork
      (.leaf 0x52859facbf) (.leaf 0x22d4b63568a5a52bc0a5)) (.leaf 0x4e8150c96e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x225b129) (.leaf 0x2dd94a86802194f4e79d)) (.leaf 0x16d2add52899f49b3))
      (.fork (.fork (.leaf 0x52855a2a8f)
      (.leaf 0x2dd56d5ae5530e95f3668ba2d855a0aa8540a9dd4828784329d5ce8e742))
      (.leaf 0x15955b1a1d10d4752))) (.fork (.fork (.fork (.leaf 0x44bceae72f)
      (.leaf 0x4e8a73338e9bd4dc250727591b48d1dd0dd05fb2b6d0ca7a7)) (.leaf 0xd1c68d59e6bde)) (.fork
      (.fork (.leaf 0x52a64f323d) (.leaf 0x1a14a95)) (.leaf 0x5b8da14b624af9d6ceae74d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x56d2b615acad4) (.leaf 0x1c6db71cda154a8794391e74eba702))
      (.leaf 0x4b925a12bc7fd)) (.fork (.fork (.leaf 0x2e554faa41)
      (.leaf 0x2bab359923c4bd9fcbfc54c2a112d8868))
      (.leaf 0x1b54b7b52ce52128e923c8f180cc005caaa7d5288793b01ca8e500c0))) (.fork (.fork (.fork
      (.leaf 0x14ea72d) (.leaf 0x139056dab45502a77)) (.leaf 0x38d5b52601afe97b8bd25e427491747a2))
      (.fork (.fork (.leaf 0x529e2c3123) (.leaf 0xb78aa650de6db))
      (.leaf 0xd00540a5c92b49583991ca8e50700)))) (.fork (.fork (.fork (.fork (.leaf 0x29534a7)
      (.leaf 0x1286941c941a14adb5401e70eac74d)) (.leaf 0x6002fd96c6a3e)) (.fork (.fork
      (.leaf 0x490d766b95) (.leaf 0x14ae93caee90bc761)) (.leaf 0xc91))) (.fork (.fork (.fork
      (.leaf 0x2a3d0be805) (.leaf 0x24f2d005b120e90608263d39e74ec2747)) (.leaf 0x7113881c3ce1c))
      (.fork (.leaf 0x52f674b355) (.leaf 0x6d5295b39a9a94d416c69583b09d5ce720a5))))))

/-- A part of `db6_13`. -/
def db6_13_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xecc764) (.leaf
      (words [0x95f43c9e74ea2703, 0x7f8bb356daa552d0, 0xbc9a0cd0567e33e9, 0x5dd2c22551268053,
      0xda4d756b8b4c4a]))) (.leaf 0x5746973473)) (.fork (.fork (.leaf 0x52b514a85f)
      (.leaf 0x21e4f4e757)) (.leaf 0x5bc2dd317a8bc44e12be879))) (.fork (.fork (.fork
      (.leaf 0x3697b49) (.leaf 0x719651b2817a13cf9e78f3276c3b1db4ec99570ab5d4faa67520a54514a830))
      (.leaf 0x1b54c926032bb94c494a45f1e98e34)) (.fork (.fork (.leaf 0x22daca3)
      (.leaf 0x1b3db695766952b635662a5536a804)) (.leaf
      (words [0xa80520a5c90ca703, 0x9f8cfa6012d855b6, 0x91a47b16a892b415, 0xca4da24f9272928c,
      0x4ada26cf6dc55cb9, 0x1b]))))) (.fork (.fork (.fork (.fork (.leaf 0xee076f3b71db4ed8)
      (.leaf 0xe30ed2f67f5b868334117f8adb457a1d50dc86042f1e3ce046d9))
      (.leaf 0x226912a8903289714959)) (.fork (.fork (.leaf 0x4da5552a8b)
      (.leaf 0x1c695669e8cf1a6d9)) (.leaf 0x172ab6343ca180f4e75d))) (.fork (.fork (.fork
      (.leaf 0x1ff673d) (.leaf
      (words [0x89b4379e9cf2e6db, 0x7ecb94568a58d2be, 0x9ca4852366563019, 0xc84d5a6a929593ac,
      0xdaad28275f39f9]))) (.leaf 0xa6032fd51c85e)) (.fork (.fork (.leaf 0x718e2db16b)
      (.leaf 0x57064f3136568a5a12bc756))
      (.leaf 0x15dcae95722b7d47d80a3bf1bc8ba85b0aa7d52086e43621a50c0748))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x14eea71) (.leaf 0x25052786022fe92d0738)) (.leaf 0x71a76a3b3d)) (.fork
      (.fork (.leaf 0x29269a3) (.leaf 0x9cd4e5671736856da1c8eb4742))
      (.leaf 0x147d9b4c8e59aac025caad8d53ea954b4a1d0f3a74c))) (.fork (.fork (.fork (.leaf 0x1c5d)
      (.leaf 0x2db93949b42aa12d87523a41cd0e54702))
      (.leaf 0x2dd95d4a5e2ff138e9ac4d126612e09664ae254929093e)) (.fork (.fork (.leaf 0x4e7e0baffb)
      (.leaf 0xad7568aaa4eb46d8)) (.leaf 0x1e0cdc66d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26e7371) (.leaf 0x2d8138e91e)) (.leaf 0x32199025e8a67910c76e)) (.fork (.fork
      (.leaf 0x36bd6feb6b) (.leaf 0xaecd6fa7191748b54591990bb05b12a7d502a3e4b9a178eae0c3))
      (.leaf 0x2dc16ccb61571eb833668ba458627112c8944499804ad14af2570ec272a))) (.fork (.fork (.fork
      (.leaf 0x5ba4f3275d) (.leaf 0x369b4ae9cfc9122fb17265a2ff5738b61568aa2d4ee96f4ac9e9cf3272f))
      (.leaf 0x2270a9f54aa564e9a72e)) (.fork (.leaf 0x718651327f)
      (.leaf 0x2d854f696c4b21cf0e680a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x113a89b) (.leaf 0xae7b4296c6aca54821910c0807)) (.leaf 0x6d2eba75c1)) (.fork (.fork
      (.leaf 0x3b852d294b) (.leaf 0x15dfa60d2ce75d3a69ab4d4a504cc95d3aa452e67a73ce1d4ce8e739))
      (.leaf 0x2ba94c65dd2d8553e8744321e70ec0756))) (.fork (.fork (.fork (.leaf 0x1177)
      (.leaf 0x128992e339d80cbd15e32d855b6ad14b7a5a511a7a7)) (.leaf 0xc0257527491747a2)) (.fork
      (.fork (.leaf 0x36aecff) (.leaf 0x1b3fa57d29e2cf124)) (.leaf 0x88bb2dd73eb61)))) (.fork
      (.fork (.fork (.fork (.leaf 0x245d22c) (.leaf 0x33ed5b6973)) (.leaf 0x1a2ec8b5ff95c2796))
      (.fork (.fork (.leaf 0x2d7aaa5)
      (.leaf 0x16ecae056eab714739ae4d5a518cc15b0aa292dc85e3a89cc8e5e700))
      (.leaf 0x129694634219fccab64d3241500968))) (.fork (.fork (.fork (.leaf 0x49fcf1e735)
      (.leaf 0x8b53429516a81)) (.leaf 0x14b5)) (.fork (.fork (.leaf 0x573e50f241) (.leaf 0x15bb))
      (.leaf 0x1c6ee336d2abbd5daaeb5716b755b8685b32d6c6a9f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x17aabd3) (.leaf 0x760f6a9b3fa50342d6c6ad7568a19100e7a7)) (.leaf 0x9ae491225886b))
      (.fork (.fork (.leaf 0x449552aa77)
      (.leaf 0xaee576a98f3ac9d34d7a6b53529a8491e2fd12a6032ec56c686f)) (.leaf 0x125092348f12d0966)))
      (.fork (.fork (.fork (.leaf 0x33ccef6703) (.leaf 0x1d8348e22c500a797))
      (.leaf 0xf4a71930095d47a7)) (.fork (.fork (.leaf 0x572e2cf127) (.leaf 0xe32ce955a2972))
      (.leaf 0x52f62eb12e554a5792b879d)))) (.fork (.fork (.fork (.fork (.leaf 0x2b975c9)
      (.leaf 0xe314e962e2a7252025bcf4e79d)) (.leaf 0x13ae9d232d5514972)) (.fork (.fork
      (.leaf 0x564d776bb1) (.leaf 0x15dd6642ec1752a9f51f25790bc0c3))
      (.leaf 0x71b6b9739b9ad30055b6a99520a5c90de7a7))) (.fork (.fork (.fork (.leaf 0x3cd514a82d)
      (.leaf 0x5b0ab450f07a7)) (.leaf 0xbf85fbafd97e8)) (.fork (.leaf 0x5b66723369)
      (.leaf 0xda56d12b754bd5522a7d0e875c))))))

/-- A part of `db6_13`. -/
def db6_13_118 : Bank ℕ :=
  .fork db6_13_116 db6_13_117

/-- A part of `db6_13`. -/
def db6_13_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe9a747)
      (.leaf 0xa6352f15b4aa254fa1b90d0760)) (.leaf 0x71b675b399)) (.fork (.fork (.leaf 0x26ae86f)
      (.leaf 0x22551205b1a9c92b28793ce1d30e5c0a2)) (.leaf 0x25b92c895a))) (.fork (.fork (.fork
      (.leaf 0x31f58f8) (.leaf 0x25252788b0ab695a2969)) (.leaf 0x38d1c5e683ab513788a4)) (.fork
      (.fork (.leaf 0x3fa5942c97) (.leaf 0x3b07c65ae0d2c22d8cca5b1ab45552a954b49d84ea674d))
      (.leaf 0x10de865)))) (.fork (.fork (.fork (.fork (.leaf 0x1a12d05) (.leaf
      (words [0x7993ab9d34e046e5, 0xe8872432218100e, 0xba55c2acd4e3a2e5, 0x8533f99f8c035fc2,
      0x38db5ce6]))) (.leaf 0x3b01d58e986e5)) (.fork (.fork (.leaf 0x49e55a2a81)
      (.leaf 0x16f1b6ac5ea2e115e80f3c19a0cad1554a5a12bc72e))
      (.leaf 0x116a6852fd95a0a9453b1e9ce5c0c0))) (.fork (.fork (.fork (.leaf 0x1e02761)
      (.leaf 0x275b3a29c74dea6e1297944c8da468ee86e83019806bf656da8fd0ca7a7)) (.leaf 0x2fd0bc9))
      (.fork (.fork (.leaf 0x6cfe2cf15d) (.leaf 0xaa3)) (.leaf 0xda5db62b814bb))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x135e9ab) (.leaf 0x68333f16c2702)) (.leaf 0x71b6de36db)) (.fork
      (.fork (.leaf 0x4a453a2963) (.leaf 0x577eb9f283603217cf4e743))
      (.leaf 0x15dcae44e926d328293ec9422d516680a3bf153ea804ac2190f4e0c1))) (.fork (.fork (.fork
      (.leaf 0x16df) (.leaf 0x12788b34581a16cfa))
      (.leaf 0x26c524a899334977489444522010ea86c43120e9060826)) (.fork (.fork (.leaf 0x45a60a2fef)
      (.leaf 0xa3f)) (.leaf 0x648b230d0867f33a5340888)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26a734f) (.leaf 0x16f4b774e6a4a316b89c44d9a02c065c9ab6d54aa7c4b925a0f4e701))
      (.leaf 0x14b2a542ea50c874c)) (.fork (.fork (.leaf 0x3285712b61)
      (.leaf 0x2dbb36293fc5a99a4bba551aa112d285e)) (.leaf 0x24f0d004b42578e7c72e))) (.fork (.fork
      (.fork (.leaf 0x531cf4e74d) (.leaf 0x94145a95a0a8b)) (.leaf 0x21d50dc868)) (.fork
      (.leaf 0x6d26513275) (.leaf 0x5b8e73516b5b1ab6d0f2757)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x110687d) (.leaf 0xda56d1297ab6256daa7d0e88684322180f3a760))
      (.leaf 0x5bb6b9b593)) (.fork (.fork (.leaf 0x2ba53a291d) (.leaf 0x71962d67a7))
      (.leaf 0x44aa240ca25c529c92b275d))) (.fork (.fork (.fork (.leaf 0x1041)
      (.leaf 0xd1468797eebd45e82f196c4796)) (.leaf 0x2aa10f0760)) (.fork (.fork
      (.leaf 0x5b6da0ecd3) (.leaf 0xec0db9e9814bc6852a54ea4750)) (.leaf 0x26fd36a7fd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x22c315f) (.leaf 0x1b4bb6cd756b7b12c8932ff10f07613a89d0ce72700))
      (.leaf 0x16e8ae852e17f09c9)) (.fork (.fork (.leaf 0x2b5ea99) (.leaf 0x2a550c885e))
      (.leaf 0x172ab6354aa1e4eac74d))) (.fork (.fork (.fork (.leaf 0x48bce7e735)
      (.leaf 0x9cd2d812be7a7)) (.leaf 0x760d5c29c9)) (.fork (.fork (.leaf 0x530e527239)
      (.leaf 0x74c)) (.leaf 0x24a2bfc3ab9d34e8672f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x173cb9c) (.leaf 0x16ec6852ff15b6ad154f9e9ceae702)) (.leaf 0x1ffcff47f5326170083d))
      (.fork (.fork (.leaf 0x387d5aea55) (.leaf 0x572e6d12828bf2a6d500a763d39d84e54728))
      (.leaf 0x38cdc62aefd31a4fb2505caad8d528a804b4a1e4f34756))) (.fork (.fork (.fork
      (.leaf 0x180e7a5) (.leaf 0x56dab454ee972)) (.leaf 0x2bb15ce68433f9992c9a6483219530868))
      (.fork (.fork (.leaf 0x52f62eb125)
      (.leaf 0x369b6e3b69d7569754b1a5344b225112668533e959aa9b54aa6cd2be74d))
      (.leaf 0x8b4c455a0ccb45ce2a112be732)))) (.fork (.fork (.fork (.fork (.leaf 0x298f4c3)
      (.leaf 0x916ad8d50e96c4ad1cfce7872b)) (.leaf 0x417a0a8c9b)) (.fork (.fork
      (.leaf 0x4d6d766b9f) (.leaf 0xa5425a10bc761)) (.leaf
      (words [0xa8e4afa1e10d479d, 0xa0ac075b12b4159c, 0x5ae25d12c8934471, 0xa25bb2bb138b93c4,
      0x1b4ad])))) (.fork (.fork (.fork (.leaf 0x17aa88b)
      (.leaf 0xda5ce86722bfc568aaa553ea8551f25cd2cc95c)) (.leaf 0x9aa4d4a6a134e)) (.fork
      (.leaf 0x572e73335d) (.leaf 0x15acacc520a014ff87a3))))))

/-- A part of `db6_13`. -/
def db6_13_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a5)
      (.leaf 0x5bdedcf29767f29e92c4879)) (.leaf 0x6d2e97b4a1)) (.fork (.fork (.leaf 0x5b5513a875)
      (.leaf 0x1c6fb705b5ed996c2aefd2a64f312480f3c1980cad154caa450be7a7))
      (.leaf 0x16f7ac9d2f62fed005b1aa7d47e8644301d80e5c701))) (.fork (.fork (.fork
      (.leaf 0x38dfc69) (.leaf
      (words [0x8624181e8cf1e733, 0x14a89d44522010d8, 0xa154faa66520a5a5, 0x2fdd5d0ae15652,
      0xc77153891a16c896, 0x94f367743b99dc4e, 0xc60b50007fd3fc1e, 0xace4652328d941c5,
      0x1da5ecf675f3a19c, 0x38dfb5]))) (.leaf 0x2470ff46e2)) (.fork (.fork (.leaf 0x251ecab)
      (.leaf 0x14c4a5845ee2d51286652ec96c0ad1554aa552d08753b09d4ce9a6da)) (.leaf
      (words [0x9644af2194e700c0, 0x24ad056012d8547c, 0x94648d2368b5449a, 0xe5ce2e6bd35693ac,
      0x2dc56daa]))))) (.fork (.fork (.fork (.fork (.leaf 0x102080f4072035018)
      (.leaf 0x3699b44d9fb42d7faad63ce1e64e046d9)) (.leaf 0x92448fa468967)) (.fork (.fork
      (.leaf 0x4e7d5bea85) (.leaf 0x9d2ad8d59aa3f)) (.leaf 0x2506b955b1a5a10f2860))) (.fork (.fork
      (.fork (.leaf 0x209678f) (.leaf 0x1b3f4539e80f2c701))
      (.leaf 0x135a9a832d973c9ac4d126612e69664ae254929093e)) (.fork (.fork (.leaf 0x4e7e50f22d)
      (.leaf 0xdabc9e55a2968)) (.leaf 0x5ba6bb55c9a5c33e97fabd25e42d8952a95c43a2190eac74d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x152aa91) (.leaf 0x3cd9e58c045fd2dd528c82e))
      (.leaf 0x105279d38895b478f)) (.fork (.fork (.leaf 0x6cf537a9b3)
      (.leaf 0x15dfae7ceba734c064b421bcf4e72f)) (.leaf 0x26d328289b44c9a14aa554faa554e8a70)))
      (.fork (.fork (.fork (.leaf 0x22e4f426d9) (.leaf 0x9cdb4295b6ad153ba1e50dc72f))
      (.leaf 0x295d4a46022fe97b8bd25e42e9d0c0748)) (.fork (.fork (.leaf 0x49c62c310d)
      (.leaf 0xaa254a21a900a7a3)) (.leaf 0x273529389b44b2244d0a5b025a12b87a63d21e74e7c6d9))))
      (.fork (.fork (.fork (.fork (.leaf 0x274739f) (.leaf 0x29673a29ccce3a6f537077437410f0746))
      (.leaf 0x38d1b50600a7411707a0)) (.fork (.fork (.leaf 0x4485752b8b)
      (.leaf 0x5726b7d4bd9af4a364f0efc6f22a7d0bc0c3))
      (.leaf 0xb74ca5a2e3138570aa8d508a7651f27252b879d))) (.fork (.fork (.fork (.leaf 0x6d44f42783)
      (.leaf 0x14b294bca0e4f12759262d855a0a9e545a5a52b28783d39e70e68733)) (.leaf 0xac9b34d752b63))
      (.fork (.leaf 0x760e527289) (.leaf 0x5b8e734cfa5b12b6d2d0757)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12be959) (.leaf
      (words [0x7a73cc9d34e046e5, 0x59a9c74d9a4750c2, 0x489a14cfc6032fe1, 0xa9d73eb975bb9cd4,
      0xd]))) (.leaf 0x718eba75cb)) (.fork (.fork (.leaf 0x224e95f)
      (.leaf 0xaef5772bb55d6a634eb274d3629acb0195147a7)) (.leaf 0x222ecb55b1a9c92b472a))) (.fork
      (.fork (.fork (.leaf 0x134d) (.leaf 0x648723337456dab452d288b)) (.leaf 0x2ff17a8bca)) (.fork
      (.fork (.leaf 0x4e55c3adcd) (.leaf 0x14a95b1aa5500a6e2)) (.leaf 0x826410929c836)))) (.fork
      (.fork (.fork (.fork (.leaf 0x249f24d) (.leaf 0x9524a424f90748304131e9cf3a701))
      (.leaf 0x68333f16c6702)) (.fork (.fork (.leaf 0x5bc55d2aa3) (.leaf 0x16f167f2aa5516973))
      (.leaf 0x5bc2dd16e668433f9934c905b0a9050e8760))) (.fork (.fork (.fork (.leaf 0x4d6cea673f)
      (.leaf 0x71b2db15dcaeb56ea6bf2478bf45f22f112b67daff56c287843921a0f4e75e))
      (.leaf 0x334d97eb61)) (.fork (.fork (.leaf 0x5b4e4e724b) (.leaf 0xadb)) (.leaf
      (words [0x8613d39d74eae74d, 0x5b6aa855125a12b8, 0x24a2d71388912ff5, 0x6e53129774b0a4e5,
      0xb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x180ec05)
      (.leaf 0xaedb3f17f8adb5672b2923a8724342190f40702)) (.leaf 0x9ba497228888b)) (.fork (.fork
      (.leaf 0x457559aa73) (.leaf 0xc03)) (.leaf 0x12506852e556c6879))) (.fork (.fork (.fork
      (.leaf 0x1bbe753) (.leaf 0xbfc5b02b6d5a286e)) (.leaf 0x94945e98048b9)) (.fork (.fork
      (.leaf 0x57762fb12d)
      (.leaf 0x760ebab5c1a61ce9272116c89644a224cd00665ab555169724539d34e846e3))
      (.leaf 0x2bb0b6054821a10c075d)))) (.fork (.fork (.fork (.fork (.leaf 0x16d8b6b5b52da56d0)
      (.leaf 0x49d645ad065b1a9f54eca74)) (.leaf 0x16f0b73334d544872)) (.fork (.fork
      (.leaf 0x60157fabcb) (.leaf 0x123d8b0aea553e85e))
      (.leaf 0xdaa57124f2d0b5b125a10e4868432217cf4c7a43ce9d68ea274c))) (.fork (.fork (.fork
      (.leaf 0x225a86f) (.leaf 0x16c2aa943921bcf4e79d))
      (.leaf 0x22d51386852e2d6c6a9f54aa1e50c075d)) (.fork (.leaf 0x5bd675b369)
      (.leaf 0xa9854821a10c07603ae9d68e980c3))))))

/-- A part of `db6_13`. -/
def db6_13_121 : Bank ℕ :=
  .fork db6_13_119 db6_13_120

/-- A part of `db6_13`. -/
def db6_13_122 : Bank ℕ :=
  .fork db6_13_118 db6_13_121

/-- A part of `db6_13`. -/
def db6_13_123 : Bank ℕ :=
  .fork db6_13_115 db6_13_122

/-- A part of `db6_13`. -/
def db6_13_124 : Bank ℕ :=
  .fork db6_13_108 db6_13_123

/-- A part of `db6_13`. -/
def db6_13_125 : Bank ℕ :=
  .fork db6_13_93 db6_13_124

/-- A part of `db6_13`. -/
def db6_13_126 : Bank ℕ :=
  .fork db6_13_62 db6_13_125

/-- The clauses of the refutation of the board 6_13. -/
def db6_13 : Bank ℕ :=
  db6_13_126

end RACatalog.S4N0.RA2997
