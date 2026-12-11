/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 63c1 of $2997_{3013}$

The board of the chart 3 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db63c1.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 63c1. -/
def board63c1 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x8220884208842084, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x20c6306d6b5ad0f7, 0xf7bdef7908b59083, 0x609ad6b5ad0f78c6,
        0xde423de422d6320c, 0xad6b5ad0f78c6f7b, 0x7bdeb22c8418c131, 0xb5ad031bdef7908f,
        0xe459164182631ad6, 0xd031bde423def7bd, 0x8c6404c6422d6b5a, 0x1908f7bde318c631,
        0xa10831ad6b5ad03, 0x6318c6f7bde318c6, 0xc8b23def7bc2420c, 0x8c6f78c6f18c131a,
        0x23def7bc2f7bdef7, 0xf78c63782631916b, 0xef7bc2f7bde31bde, 0xde307c631ac845bd,
        0xbc4f7bdef78c631b, 0x98de3191645bdef7, 0xf7bde31bde31bde0, 0x6f1bdef23def7bc4,
        0xfeffbffff8c1f78c, 0xbdef23def7bc4ffb, 0xfbffff826f78c6f1, 0x47bdef7bc2ffbfef,
        0xe307de31bdef1bde, 0xdef7bc4f7fdff7fd, 0xbff31bdef1bde47b, 0x7bc4ffbfeffbff09,
        0xf1bc637bc8f7bdef, 0x4ffbfeff8c1ffbff, 0xc637bc8f7bdef7bc, 0xbfeff826ffbfff1b,
        0x791ef7bdef7bc2ff, 0x307def7fde378de3, 0xef7bdef7bc4f7fdf, 0xffffbff378de3791,
        0xbdef7bc2ffbfe09b, 0x7fdef7bde323de31, 0xf7bc4f7cc1f7fdef, 0xff7bde323de31bde,
        0xc2ff826ffbffffbf, 0xbde418c6f7bdef7b, 0x7dff7fdef7fdef7, 0x418c6f7bdef7bc43,
        0xeffbffffbfff7bde, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x334000000000, 0x0, 0xcc4000000000000, 0x0, 0x8000000000000000, 0x305, 0x0, 0xc0a800, 0x0,
        0x30008c0000, 0x0, 0xc000700000000])⟩

/-- A part of `db63c1`. -/
def db63c1_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0x1e72828))
      (.leaf 0x3c8dc16da7)) (.fork (.fork (.leaf 0xeef) (.leaf 0xb6d)) (.leaf 0x45a2231064828)))
      (.fork (.fork (.fork (.leaf 0x71b38d1c64e30) (.leaf 0x32614d0720))
      (.leaf 0x27552927a538c98047a3)) (.fork (.leaf 0x3bf530a94b) (.leaf 0x6489e94aeb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14daa67) (.leaf 0x1de4ad1)) (.leaf 0x760de96f41)) (.fork
      (.leaf 0x56a4ee2753) (.leaf 0x19e2ca1))) (.fork (.fork (.fork (.leaf 0x22ff179)
      (.leaf 0xc82c5ce0c90337153889c40e0556822d1112798)) (.leaf 0x1a3ac9145e9e94aeb)) (.fork
      (.leaf 0x572d5b6a9f) (.leaf 0x2259118832))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11628af) (.leaf 0x3b071728afc1715209a1)) (.leaf 0x6d4dc66e15)) (.fork
      (.leaf 0x2a3ce8e6ed) (.leaf 0x64c2e014d0720))) (.fork (.fork (.fork (.leaf 0x81a40ca06102e)
      (.leaf 0x38c6adf)) (.leaf 0x2bb54c28bd41898048bf)) (.fork (.leaf 0x300d5d6a41)
      (.leaf 0x14bb)))) (.fork (.fork (.fork (.fork (.leaf 0x190ac83) (.leaf 0x15d2adf))
      (.leaf 0x6d2e2e715f)) (.fork (.leaf 0x22fa8bf) (.leaf 0x7a538c98047a1))) (.fork (.fork (.fork
      (.leaf 0x3247921) (.leaf 0x7a7)) (.leaf 0x1c6ada9300d1747a2)) (.fork (.leaf 0x3202bd5)
      (.leaf 0x324099e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d31e90f447a0)
      (.leaf 0x822b8155a0a6940da014ee2701)) (.leaf 0x52cdc42ddb)) (.fork (.leaf 0x148f)
      (.leaf 0x38c5910a584141e70e20))) (.fork (.fork (.fork (.leaf 0x1e62f2f)
      (.leaf 0xa5cd2bd7f2ae1)) (.leaf 0x2b5c895)) (.fork (.leaf 0x526d356979)
      (.leaf 0xda833f55949b2)))) (.fork (.fork (.fork (.fork (.leaf 0x16d8b6a) (.leaf 0x1c08e02))
      (.leaf 0x687e09303d)) (.fork (.leaf 0x381511a829) (.leaf 0x320af2d))) (.fork (.fork (.fork
      (.leaf 0x2b575a7) (.leaf 0x1c40adb)) (.leaf 0x104e82232616fe720)) (.fork (.leaf 0x3fa5712b7f)
      (.leaf 0x17b0b74))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x134299f) (.leaf 0x3b06832))
      (.leaf 0x529de5eef5)) (.fork (.leaf 0x2002725) (.leaf 0x1008))) (.fork (.fork (.fork
      (.leaf 0x20cb063) (.leaf 0x19248323d311747a7)) (.leaf 0x2b655a88953be9994a9b)) (.fork
      (.leaf 0x1e72adb) (.leaf 0x38cbb48)))) (.fork (.fork (.fork (.fork (.leaf 0x1b60dae)
      (.leaf 0x3cd9e5882e)) (.leaf 0x6d56bbb5c1)) (.fork (.leaf 0x2e9d2ee927)
      (.leaf 0xa6141898048b9))) (.fork (.fork (.fork (.leaf 0x36abb53) (.leaf 0x1063))
      (.leaf 0x106282c3265700a68)) (.fork (.leaf 0x3fad946c99) (.leaf 0xbb2))))))

/-- A part of `db63c1`. -/
def db63c1_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ab1d50ea4750) (.leaf 0xc91c165e88a6c))
      (.leaf 0x418dc66db1)) (.fork (.fork (.leaf 0x112b) (.leaf 0xf48)) (.leaf 0x7153859c04dda)))
      (.fork (.fork (.fork (.leaf 0x1da4ed0) (.leaf 0x17eeadf)) (.leaf 0xcc865f328192c81b)) (.fork
      (.leaf 0x208e9b9) (.leaf 0xda930051747a2)))) (.fork (.fork (.fork (.fork (.leaf 0x159aacb)
      (.leaf 0x10517a638d14b2833)) (.leaf 0x641608b031)) (.fork (.leaf 0x17aa88b)
      (.leaf 0x208ae15))) (.fork (.fork (.fork (.leaf 0x29674ad) (.leaf 0x45cdc68e20))
      (.leaf 0xe1c70932096da822)) (.fork (.leaf 0x38257b2b6b) (.leaf 0xecb))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1250926) (.leaf 0x15dc7a63d15c54ad0548a9a1340729))
      (.leaf 0x4175e8aecd)) (.fork (.leaf 0x1c6a7a7) (.leaf 0x15a09b8))) (.fork (.fork (.fork
      (.leaf 0x20a704f) (.leaf 0x54c2a394cca3e)) (.leaf 0xbd85e72e216e8a41)) (.fork
      (.leaf 0x387d5aea55) (.leaf 0x5d42a412f0748)))) (.fork (.fork (.fork (.fork (.leaf 0x198acc3)
      (.leaf 0x20a6f3b)) (.leaf 0x76062f316f)) (.fork (.leaf 0x648d176889)
      (.leaf 0xad3451979c88d))) (.fork (.fork (.fork (.leaf 0x3457a29) (.leaf 0xf2e))
      (.leaf 0xe3071332156d4a52)) (.fork (.leaf 0x36c5932c85) (.leaf 0xca2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x106682d) (.leaf 0x760f246f44)) (.leaf 0x6425c32e05))
      (.fork (.leaf 0x1903) (.leaf 0x106482840f2000ff6))) (.fork (.fork (.fork (.leaf 0x1e96f49)
      (.leaf 0x2972adf)) (.leaf 0x29688b3)) (.fork (.leaf 0x760d3a69c9) (.leaf 0x1907)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17aabcf) (.leaf 0x56dab695ae)) (.leaf 0x718e0b7053)) (.fork
      (.leaf 0x3d2d17682f) (.leaf 0x2973059))) (.fork (.fork (.fork (.leaf 0x31f58f8)
      (.leaf 0x9b8)) (.leaf 0x1a28d0f2f6d12877c)) (.fork (.leaf 0x45c57f2b8b)
      (.leaf 0xec1b8cd806b76))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a3e)
      (.leaf 0x190e710b80d37c99f)) (.leaf 0x63ede46f19)) (.fork (.leaf 0x44a4ea2729)
      (.leaf 0x1342947))) (.fork (.fork (.fork (.leaf 0x22bf15d) (.leaf 0x648e0b4f4c71a296517e828))
      (.leaf 0x1a2ac8945a9e74ad7)) (.fork (.leaf 0x418d5d6a69) (.leaf 0x28e6ba9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x70c3859c28e12) (.leaf 0x45e22dc958)) (.leaf 0x7607473a2f)) (.fork
      (.leaf 0x1bca987) (.leaf 0xa4c447997ca91))) (.fork (.fork (.fork (.leaf 0x3b07d81)
      (.leaf 0xe04)) (.leaf 0x1922c8c339d7a09a0)) (.fork (.leaf 0x56bd9e6cc9) (.leaf 0x1a37))))))

/-- A part of `db63c1`. -/
def db63c1_2 : Bank ℕ :=
  .fork db63c1_0 db63c1_1

/-- A part of `db63c1`. -/
def db63c1_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a721) (.leaf 0xce9))
      (.leaf 0x404dbc6db1)) (.fork (.fork (.leaf 0x1007) (.leaf 0x1e90b77))
      (.leaf 0x5682a514d8a58))) (.fork (.fork (.fork (.leaf 0x1c6ae33) (.leaf 0x41495a2724))
      (.leaf 0x54f2a514d8805)) (.fork (.leaf 0x3cc537294b) (.leaf 0x82632596fe71e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x152aa91) (.leaf 0x22e705c7a63d01e74e3471138093727a3))
      (.leaf 0x51ce027009)) (.fork (.leaf 0x648cf46771) (.leaf 0x1e82e29))) (.fork (.fork (.fork
      (.leaf 0x294f4a5) (.leaf 0x71a38815a0a59)) (.leaf 0xad456529050086ec)) (.fork
      (.leaf 0x76055d2adf) (.leaf 0x3889c30828))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11768b9) (.leaf 0x3bf4ea4750)) (.leaf 0x4125e62ecd)) (.fork (.leaf 0x1bca757)
      (.leaf 0xcc05d42a412f0748))) (.fork (.fork (.fork (.leaf 0x829414209d04c) (.leaf 0xf39))
      (.leaf 0x180ab794189c649d3)) (.fork (.leaf 0x379553aa59) (.leaf 0xc8d524a064e02)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1932c97) (.leaf 0x2ba2bf9)) (.leaf 0x717e2df165)) (.fork
      (.leaf 0x2ba68b5) (.leaf 0x6f036e16d4823))) (.fork (.fork (.fork (.leaf 0x324f925)
      (.leaf 0xf4f)) (.leaf 0x8b8457206d0087fa)) (.fork (.leaf 0x368abf7)
      (.leaf 0x760f6a7923c8eb8cdc2c8b5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1034818) (.leaf 0x1b53c91c18e08d035)) (.leaf 0x56adc0ade5)) (.fork (.leaf 0x15c7)
      (.leaf 0x36a9924a624191e98e34))) (.fork (.fork (.fork (.leaf 0x7a23d09e80f3e)
      (.leaf 0x14b9827b7697ec9be)) (.leaf 0x2b9d4b68b741597ec8af)) (.fork (.leaf 0x530d3a6979)
      (.leaf 0xbd1)))) (.fork (.fork (.fork (.fork (.leaf 0x1700b7e) (.leaf 0x40d2065030))
      (.leaf 0x6d360b7047)) (.fork (.leaf 0x1de6833) (.leaf 0x2242feb))) (.fork (.fork (.fork
      (.leaf 0x2ba75cf) (.leaf 0x9c1)) (.leaf 0x14aea52330174e748)) (.fork (.leaf 0x404d766b81)
      (.leaf 0x20c4e32))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e1270137c9bc)
      (.leaf 0x82e252916a833)) (.leaf 0x56fde5eeff)) (.fork (.leaf 0x4174f3a725) (.leaf 0xea2729)))
      (.fork (.fork (.fork (.leaf 0x2255128) (.leaf 0x1c40a91)) (.leaf 0x1a20c844581e60acb)) (.fork
      (.leaf 0x411559aa69) (.leaf 0xec1b0057eeae9)))) (.fork (.fork (.fork (.fork (.leaf 0x1bcade1)
      (.leaf 0x2958746)) (.leaf 0x718723390f)) (.fork (.leaf 0x300d3a6929) (.leaf 0x4189c649d1)))
      (.fork (.fork (.fork (.leaf 0x38cbc5f) (.leaf 0xe03)) (.leaf 0x8bf45d194695e)) (.fork
      (.leaf 0x296acc5) (.leaf 0xcf1))))))

/-- A part of `db63c1`. -/
def db63c1_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0x106282c38b1806a58))
      (.leaf 0x524dc0addb)) (.fork (.leaf 0x127f) (.leaf 0x45d22c0dbe))) (.fork (.fork (.fork
      (.leaf 0x1e30f16) (.leaf 0x14b98afafdd1688b0)) (.leaf 0x2b4d48e8a340b979c889)) (.fork
      (.leaf 0x458537295f) (.leaf 0x7a432356e8944)))) (.fork (.fork (.fork (.fork (.leaf 0x15b6ad5)
      (.leaf 0x25f12f0976)) (.leaf 0x64760b7033)) (.fork (.leaf 0x33f513a81b) (.leaf 0x1df2ed1)))
      (.fork (.fork (.fork (.leaf 0x297b4b9) (.leaf 0x79d38d5c32a59)) (.leaf 0x79d3cc16ea832))
      (.fork (.leaf 0x3bed766b77) (.leaf 0xb89))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12be959) (.leaf 0x3b0715f)) (.leaf 0x44a5df2ed1)) (.fork (.leaf 0x1e8679d)
      (.leaf 0x117c7a6))) (.fork (.fork (.fork (.leaf 0x20bb059) (.leaf 0xe026ed2a454cca52))
      (.leaf 0x293148e88f3bb997ca91)) (.fork (.leaf 0x1de6a95) (.leaf 0x117c8b4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19f8cfa) (.leaf 0x38d3c5f)) (.leaf 0x760e9874b9)) (.fork
      (.leaf 0x2b8539291f) (.leaf 0x52ba09c8a7))) (.fork (.fork (.fork (.leaf 0x1b4cda56d2368db44)
      (.leaf 0xa6d)) (.leaf 0x7a73d1191a94a)) (.fork (.leaf 0x3be5992c8d)
      (.leaf 0x831bd019307a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44b2251124890) (.leaf 0x3b07923)) (.leaf 0x6475c5ae05)) (.fork (.leaf 0x1c6b)
      (.leaf 0x6422db14a8824))) (.fork (.fork (.fork (.leaf 0x1e9ef4d) (.leaf 0x56fab6d372832))
      (.leaf 0x15dca6245f20c88bb)) (.fork (.leaf 0x2ecd536a41) (.leaf 0xcc1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17f2bf7) (.leaf 0x13a29c7)) (.leaf 0x56c62a3129)) (.fork
      (.leaf 0x207a897) (.leaf 0x31f3147))) (.fork (.fork (.fork (.leaf 0x191cc8d646322d914)
      (.leaf 0x832)) (.leaf 0x1c60da42fe5160798)) (.fork (.leaf 0x52657b2ba7)
      (.leaf 0x79a2dd928c833))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14b2a53)
      (.leaf 0x3cd94b2833)) (.leaf 0x648de96f19)) (.fork (.leaf 0x45d4f3a72f) (.leaf 0x1752b81)))
      (.fork (.fork (.fork (.leaf 0x22eb16f) (.leaf 0x7a638d1c40a59)) (.leaf 0x1a2ec8b45b9e7cae1))
      (.fork (.leaf 0x52cd5b6a95) (.leaf 0x295d04e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c42e1f) (.leaf 0x416a08d032)) (.leaf 0x773)) (.fork (.leaf 0x1c429c1)
      (.leaf 0xd0d45699f4acb))) (.fork (.fork (.fork (.leaf 0xdff) (.leaf 0x829))
      (.leaf 0x1b52da433f55989b4)) (.fork (.leaf 0x322ace7) (.leaf 0x418a08ca6d))))))

/-- A part of `db63c1`. -/
def db63c1_5 : Bank ℕ :=
  .fork db63c1_3 db63c1_4

/-- A part of `db63c1`. -/
def db63c1_6 : Bank ℕ :=
  .fork db63c1_2 db63c1_5

/-- A part of `db63c1`. -/
def db63c1_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c90e4071e) (.leaf 0x15d4a5e45d20b88b4))
      (.leaf 0x3d2dc66da7)) (.fork (.fork (.leaf 0xf2b) (.leaf 0x1909))
      (.leaf 0xade5652a394cca52))) (.fork (.fork (.fork (.leaf 0x1c6ae31) (.leaf 0x2a412f0748))
      (.leaf 0x27552927a538c98047a7)) (.fork (.leaf 0x1e2294b) (.leaf 0x70e32096da822)))) (.fork
      (.fork (.fork (.fork (.leaf 0x54a2a49520a8e) (.leaf 0x1c64828c0cde74e22))
      (.leaf 0x44a6022fe9)) (.fork (.leaf 0x6474f3a775) (.leaf 0xe01))) (.fork (.fork (.fork
      (.leaf 0x1494a49524291d48c) (.leaf 0x1a20c844581e60ad0)) (.leaf 0x2709370929)) (.fork
      (.leaf 0x57655d2a99) (.leaf 0xa5eb7754b08bf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x116a8b1) (.leaf 0x760e2e515f82daa45342959)) (.leaf 0x760dc66e29)) (.fork
      (.leaf 0x1b7a72f) (.leaf 0x6502e212b0728))) (.fork (.fork (.fork (.leaf 0x824411a089042)
      (.leaf 0xae0)) (.leaf 0x9a3)) (.fork (.leaf 0x36c54d2a55) (.leaf 0x8b3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x191ec8d) (.leaf 0x2932bd9)) (.leaf 0x6d562fb15f)) (.fork
      (.leaf 0x2b5e897) (.leaf 0x7a538c98047a5))) (.fork (.fork (.fork (.leaf 0x324f921)
      (.leaf 0x8be)) (.leaf 0x1e98f38703)) (.fork (.leaf 0x3222bd5) (.leaf 0x52bd5209bf))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a3) (.leaf 0xec1e48e0b4f44))
      (.leaf 0x531dc6addb)) (.fork (.leaf 0x14b7) (.leaf 0x369591aa5d4169e84e2a))) (.fork (.fork
      (.fork (.leaf 0x1e72f37) (.leaf 0x209ead7)) (.leaf 0x15c6a57459a09c8a5)) (.fork
      (.leaf 0x52bd37e979) (.leaf 0xe30341d5ac9be)))) (.fork (.fork (.fork (.fork (.leaf 0x16ecb74)
      (.leaf 0x3bd1de4ef0)) (.leaf 0x6d2e0b7047)) (.fork (.leaf 0x38cd176825) (.leaf 0x3232f41)))
      (.fork (.fork (.fork (.leaf 0x2b7f5bb) (.leaf 0xe1f)) (.leaf 0x11648ad3281716728)) (.fork
      (.leaf 0x4025752b81) (.leaf 0x70fafe55aea68))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13729b3) (.leaf 0x1d80)) (.leaf 0x52e5e82ef1)) (.fork (.leaf 0x404cea6721)
      (.leaf 0x1150))) (.fork (.fork (.fork (.leaf 0x20cf065) (.leaf 0x2984e356edaa394b2929))
      (.leaf 0x34359028ad3ca99f4acb)) (.fork (.leaf 0x2066a6d) (.leaf 0x71815ac9be)))) (.fork
      (.fork (.fork (.fork (.leaf 0x6ee3769bb0dd6) (.leaf 0x8274111930720)) (.leaf 0x6d3723b909))
      (.fork (.leaf 0x2fe5392929) (.leaf 0xa6141898048bd))) (.fork (.fork (.fork (.leaf 0x38c3c5f)
      (.leaf 0xe32)) (.leaf 0x8bf45d194295e)) (.fork (.leaf 0x45259d2ca3) (.leaf 0x71a36aa8bf))))))

/-- A part of `db63c1`. -/
def db63c1_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea771)
      (.leaf 0x760f24991d8afc199e98e34716380d4d87a2)) (.leaf 0x45fdc6edbf)) (.fork (.fork
      (.leaf 0x1167) (.leaf 0x105a)) (.leaf 0x82d411a064eca))) (.fork (.fork (.fork
      (.leaf 0x77f3bf1df4ef8) (.leaf 0x2972bf756822d1160829)) (.leaf 0x1df0eee7683b196e8833))
      (.fork (.leaf 0x20a29c3) (.leaf 0x718320d6d4a52)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15a2acd) (.leaf 0x297917382e2fd91688af)) (.leaf 0x644e0a3033)) (.fork
      (.leaf 0x33cd12681b) (.leaf 0x20b2e29))) (.fork (.fork (.fork (.leaf 0x29674af)
      (.leaf 0x1c68e20)) (.leaf 0xf3479532316ea82c)) (.fork (.leaf 0x38cd806b6d)
      (.leaf 0x3ce9e60832))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1296945)
      (.leaf 0xec1c5ca2bf05c)) (.leaf 0x419de9eecd)) (.fork (.leaf 0x1dfa755) (.leaf 0x116879c)))
      (.fork (.fork (.fork (.leaf 0x82e416a0b1056) (.leaf 0x1c40a9152ca9052f28bf))
      (.leaf 0x7073811b7ca53)) (.fork (.leaf 0x38c55d2a53) (.leaf 0x15b4ad0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19d0ce6) (.leaf 0x20caf4d)) (.leaf 0x6d5698f4a7)) (.fork
      (.leaf 0x68d516a897) (.leaf 0x56ea2b489d))) (.fork (.fork (.fork (.leaf 0x346ba2f)
      (.leaf 0xe35)) (.leaf 0xf4879f32356e8944)) (.fork (.leaf 0x3b45942c8d) (.leaf 0x2b4d146))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4462229110886) (.leaf 0x526223ca90))
      (.leaf 0x646dc5ae03)) (.fork (.leaf 0x1a3b) (.leaf 0x1480928))) (.fork (.fork (.fork
      (.leaf 0x1e9af4b) (.leaf 0x104670fab5916a796)) (.leaf 0x2bb54c28bd41898048b9)) (.fork
      (.leaf 0x2dfd4cea3f) (.leaf 0xacf)))) (.fork (.fork (.fork (.fork (.leaf 0x17aabd3)
      (.leaf 0x68fb479a38)) (.leaf 0x51c625311f)) (.fork (.leaf 0x206688d) (.leaf 0x28e311f)))
      (.fork (.fork (.fork (.leaf 0x3213905) (.leaf 0xe17)) (.leaf 0x1c60da42fdd160798)) (.fork
      (.leaf 0x51cd766ba9) (.leaf 0xe31387d37e725))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29614a8a52) (.leaf 0x296103379c3cddc68e0456b2a414b099f)) (.leaf 0x643de6ef19))
      (.fork (.leaf 0x4544ef2729) (.leaf 0x1522a69))) (.fork (.fork (.fork (.leaf 0x8ba45ca2e116e)
      (.leaf 0x82d3d31e96a594c322f9050756)) (.leaf 0x1a30c8c45c1e80adf)) (.fork (.leaf 0x2926a95)
      (.leaf 0xba6)))) (.fork (.fork (.fork (.fork (.leaf 0x1c3ee1d) (.leaf 0x2fe16ecb6c))
      (.leaf 0x76078d3c5f)) (.fork (.leaf 0x1c069a5) (.leaf 0xad43be9994a99))) (.fork (.fork (.fork
      (.leaf 0xdaf) (.leaf 0xb6a)) (.leaf 0x1a3ad1833cd7b49aa)) (.fork (.leaf 0x63e59e2ce7)
      (.leaf 0x717915c796))))))

/-- A part of `db63c1`. -/
def db63c1_9 : Bank ℕ :=
  .fork db63c1_7 db63c1_8

/-- A part of `db63c1`. -/
def db63c1_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a61d28e90746) (.leaf 0x1915))
      (.leaf 0x413dc3edb1)) (.fork (.fork (.leaf 0x1043) (.leaf 0x14bc)) (.leaf 0xbd4))) (.fork
      (.fork (.fork (.leaf 0x1c6ee35) (.leaf 0x1b4a82d4161c0679d)) (.leaf 0x54f2a514d8807)) (.fork
      (.leaf 0x3ced38694b) (.leaf 0xe2f2fdd15c796)))) (.fork (.fork (.fork (.fork (.leaf 0x153ea99)
      (.leaf 0x68a323115f8284125e98f4071a2948f46725)) (.leaf 0x52e60b3009)) (.fork
      (.leaf 0x2b2d136805) (.leaf 0xdd9))) (.fork (.fork (.fork (.leaf 0x295f4ad)
      (.leaf 0x8b9b8d14b0a41)) (.leaf 0xe1c70932096d6822)) (.fork (.leaf 0x369d6eeb6d)
      (.leaf 0x29634a4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x117e8bb) (.leaf 0x2926e03))
      (.leaf 0x414de76ecd)) (.fork (.leaf 0x1c5679d) (.leaf 0xce85e82681110770))) (.fork (.fork
      (.fork (.leaf 0x20a304d) (.leaf 0xde5601addd522979)) (.leaf 0x44b2231064807)) (.fork
      (.leaf 0x1c1aa59) (.leaf 0x1b4ac8d4169e84e2a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x198acbf) (.leaf 0x208ef2f)) (.leaf 0x718e2e716b)) (.fork (.leaf 0x641513a889)
      (.leaf 0xad3451979c887))) (.fork (.fork (.fork (.leaf 0x343fa1d) (.leaf 0xf43))
      (.leaf 0xe30713320d6d4a52)) (.fork (.leaf 0x7605802bf7) (.leaf 0x1942c8f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1052823) (.leaf 0x1923c8c418e0b7046))
      (.leaf 0x5755c56de5)) (.fork (.leaf 0x16f3) (.leaf 0xe347103831bc8dbc))) (.fork (.fork (.fork
      (.leaf 0x1e8af41) (.leaf 0xa5cc13dbb4bf6)) (.leaf 0x2b9d4b68b741597ec8b1)) (.fork
      (.leaf 0x643537a99f) (.leaf 0x88b)))) (.fork (.fork (.fork (.fork (.leaf 0x1750ba6)
      (.leaf 0x29794b8)) (.leaf 0x71860b304f)) (.fork (.leaf 0x3c6511282f) (.leaf 0x28e7013)))
      (.fork (.fork (.fork (.leaf 0x2bab5d3) (.leaf 0xf36)) (.leaf 0x1912c842f55118774)) (.fork
      (.leaf 0x4485752b8b) (.leaf 0xb81))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13909c6)
      (.leaf 0x105c79c2961294833)) (.leaf 0x5755e86efd)) (.fork (.leaf 0x419cf4e725)
      (.leaf 0x105e825))) (.fork (.fork (.fork (.leaf 0x22a5150)
      (.leaf 0x1918832418e062f4c71a326117479d)) (.leaf 0x3200acf)) (.fork (.leaf 0x413d5aea69)
      (.leaf 0x45fa2e895e)))) (.fork (.fork (.fork (.fork (.leaf 0x7073831c14e08)
      (.leaf 0x3d216e8944)) (.leaf 0x760f247919)) (.fork (.leaf 0x1bb697d)
      (.leaf 0x70436e1904a53))) (.fork (.fork (.fork (.leaf 0x38cbc61) (.leaf 0xe31))
      (.leaf 0x15dcae9332d538984)) (.fork (.leaf 0x298acc5) (.leaf 0xc8f))))))

/-- A part of `db63c1`. -/
def db63c1_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a797) (.leaf 0x15c0adf333953e8b5))
      (.leaf 0x5255c0addd)) (.fork (.leaf 0x1397) (.leaf 0x15d2adf56a9df8de4))) (.fork (.fork
      (.fork (.leaf 0x7983cb9e58f2a) (.leaf 0x320b4b95fca5f128e8bf))
      (.leaf 0x2b4d48e8a340b979c88d)) (.fork (.leaf 0x45bd38e959) (.leaf 0xc9033a579c99e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15c0ade) (.leaf 0x2b41598aca)) (.leaf 0x648e0c7031)) (.fork
      (.leaf 0x1bb6829) (.leaf 0x1e42ed1))) (.fork (.fork (.fork (.leaf 0x298f4c1)
      (.leaf 0x79d38d55b6a59)) (.leaf 0x79d3cc16ee832)) (.fork (.leaf 0x3d25802b75)
      (.leaf 0x3d29c64c02))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c32611304980)
      (.leaf 0x760de5ec99)) (.leaf 0x4545e42ed1)) (.fork (.leaf 0x3fa4e5271f) (.leaf 0xdb0)))
      (.fork (.fork (.fork (.leaf 0x20c7061) (.leaf 0x2a79528a6c)) (.leaf 0x293148e88f3bb997ca95))
      (.fork (.leaf 0x1dfaa9f) (.leaf 0x719769079d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a0cd04) (.leaf 0x526223ca91)) (.leaf 0x68febbf5b7)) (.fork (.leaf 0x2bad3a691f)
      (.leaf 0xae745b97ec8b1))) (.fork (.fork (.fork (.leaf 0x36a7b51) (.leaf 0x1066))
      (.leaf 0x106282c325d700a68)) (.fork (.leaf 0x3c859e2c8d) (.leaf 0x79b3cb191c82e)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x114c8a4)
      (.leaf 0x15dc7a63d15c54ad054829a128c729)) (.leaf 0x68f5c6ee0d)) (.fork (.leaf 0x2744f426e3)
      (.leaf 0x6472dd928c82e))) (.fork (.fork (.fork (.leaf 0x2011006) (.leaf 0x15beadb))
      (.leaf 0x2bb54c28bd41898048bd)) (.fork (.leaf 0x2fe55c2a41) (.leaf 0xa93)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1806c01) (.leaf 0x151ea3f)) (.leaf 0x64662e3149)) (.fork
      (.leaf 0x20ca8bf) (.leaf 0x3cd9c3c78d))) (.fork (.fork (.fork (.leaf 0x323b919)
      (.leaf 0xef3)) (.leaf 0x1c6ada930051747a2)) (.fork (.leaf 0x56bd7b2bb3)
      (.leaf 0x79badd9372946))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b14d0a66)
      (.leaf 0x320b0467a638d1c44e054a522d50667a2)) (.leaf 0x6d4de96f2d)) (.fork
      (.leaf 0x5304f42747) (.leaf 0x1932c85))) (.fork (.fork (.fork (.leaf 0x22eb173)
      (.leaf 0xad540c9e94f487152965174828)) (.leaf 0x1a34c8e45d1e88ae1)) (.fork
      (.leaf 0x530d5d6a91) (.leaf 0x827ae015ae725)))) (.fork (.fork (.fork (.fork (.leaf 0x1c46e21)
      (.leaf 0x71a3881c18de4)) (.leaf 0x139693f3cd9c3c78f)) (.fork (.leaf 0x3b452b2945)
      (.leaf 0x68ba2dcae1))) (.fork (.fork (.fork (.leaf 0xe27) (.leaf 0x14b1))
      (.leaf 0x1c6ae30341d5ac9be)) (.fork (.leaf 0x3b25b62da7) (.leaf 0x41994d879d))))))

/-- A part of `db63c1`. -/
def db63c1_12 : Bank ℕ :=
  .fork db63c1_10 db63c1_11

/-- A part of `db63c1`. -/
def db63c1_13 : Bank ℕ :=
  .fork db63c1_9 db63c1_12

/-- A part of `db63c1`. -/
def db63c1_14 : Bank ℕ :=
  .fork db63c1_6 db63c1_13

/-- A part of `db63c1`. -/
def db63c1_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe04700)
      (.leaf 0xe1f6eeb2116ecb6c53426f917e824)) (.leaf 0x3d05c52da7)) (.fork (.fork (.leaf 0xf17)
      (.leaf 0xe18)) (.leaf 0x9c64d926792ec944))) (.fork (.fork (.fork (.leaf 0x1c66e31)
      (.leaf 0x12b0728)) (.leaf 0x27552927a538c98047a5)) (.fork (.leaf 0x1e0e94b)
      (.leaf 0x70e32096d6822)))) (.fork (.fork (.fork (.fork (.leaf 0x14daa69)
      (.leaf 0x68c29630645682a41120725)) (.leaf 0x4486012feb)) (.fork (.leaf 0x6414f0a771)
      (.leaf 0xec9))) (.fork (.fork (.fork (.leaf 0x28e5470) (.leaf 0x22bef4d7a0bcddc68ad6))
      (.leaf 0x2709370927)) (.fork (.leaf 0x573d5bea99) (.leaf 0x345d16e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x116a8af) (.leaf 0x3b0717271b38d5c2ca914d0a5651687a2))
      (.leaf 0x7185c52e1f)) (.fork (.leaf 0x33ecf06701) (.leaf 0x14d8724))) (.fork (.fork (.fork
      (.leaf 0x207b03b) (.leaf 0xadf)) (.leaf 0x97b)) (.fork (.leaf 0x198aa93) (.leaf 0x14c5))))
      (.fork (.fork (.fork (.fork (.leaf 0x191cc8c) (.leaf 0x1da6b77)) (.leaf 0x6d362e715f)) (.fork
      (.leaf 0x292688d) (.leaf 0x7a538c98047a3))) (.fork (.fork (.fork (.leaf 0x324b921)
      (.leaf 0xad1)) (.leaf 0x1e98f38701)) (.fork (.leaf 0x320ebd5) (.leaf 0x3244f4a)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0xf467a1) (.leaf 0x1d83c91c169e88a6c))
      (.leaf 0x52f5c5addd)) (.fork (.leaf 0x14a3) (.leaf 0x38c9912a594149e74e22))) (.fork (.fork
      (.fork (.leaf 0x1e6ef35) (.leaf 0x14b9a57afe56ec8b4)) (.leaf 0x15baa51456a08489d)) (.fork
      (.leaf 0x52b537a977) (.leaf 0xe3034155ac9be)))) (.fork (.fork (.fork (.fork (.leaf 0x16dab6b)
      (.leaf 0x38b1c54e28)) (.leaf 0x68f60cf03d)) (.fork (.leaf 0x38b516a829) (.leaf 0x321ef37)))
      (.fork (.fork (.fork (.leaf 0x15b6ada56cab615ae) (.leaf 0xe20)) (.leaf 0x82941216fe724))
      (.fork (.leaf 0x3fad716b81) (.leaf 0x19e2c8d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13569a9) (.leaf 0x1d83)) (.leaf 0x52bde6eef1)) (.fork (.leaf 0x4024e92721)
      (.leaf 0x1128))) (.fork (.fork (.fork (.leaf 0x20cf063) (.leaf 0x71a388153ca91))
      (.leaf 0x2b5ca9d)) (.fork (.leaf 0x4025522a69) (.leaf 0xdbd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b7edb9) (.leaf 0x413192c71e)) (.leaf 0x6d27233905)) (.fork (.leaf 0x2fdd38e927)
      (.leaf 0xa6141898048bb))) (.fork (.fork (.fork (.leaf 0x36afb53) (.leaf 0xa58))
      (.leaf 0x8334171932a6c)) (.fork (.leaf 0x451d9ceca1) (.leaf 0x3cdd6ec9bf))))))

/-- A part of `db63c1`. -/
def db63c1_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba1dc8ee076e) (.leaf 0x6475c5a8b5))
      (.leaf 0x45e5c62db9)) (.fork (.fork (.leaf 0x1153) (.leaf 0xf4d)) (.leaf 0x7a13cb9de4eca)))
      (.fork (.fork (.fork (.leaf 0x77a3bc9de0eee) (.leaf 0x2972bf7568249d1688b0))
      (.leaf 0x1bc0dd66dc36b96d4823)) (.fork (.leaf 0x20a29c1) (.leaf 0xda9300d1747a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15a2acb) (.leaf 0x38d9c58a58)) (.leaf 0x6426093035)) (.fork
      (.leaf 0x339d10e819) (.leaf 0x209ee1f))) (.fork (.fork (.fork (.leaf 0x29634af)
      (.leaf 0x52e5c68e20)) (.leaf 0x71138616da828)) (.fork (.leaf 0x38a57f2b6d) (.leaf 0xecc)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x252928c944)
      (.leaf 0x32331728afc172064f4c7a2a67d168728)) (.leaf 0x4195e9aecd)) (.fork (.leaf 0x1d96725)
      (.leaf 0x15b49c2))) (.fork (.fork (.fork (.leaf 0x20a7051)
      (.leaf 0x15dc8333325538a8e51f2619308756)) (.leaf 0x1c10dfe6dc3691904a53)) (.fork
      (.leaf 0x388d5b6a59) (.leaf 0x6742681110770)))) (.fork (.fork (.fork (.fork (.leaf 0x199ecc9)
      (.leaf 0x20baf45)) (.leaf 0x648e987491)) (.fork (.leaf 0x68bd15e891)
      (.leaf 0xa4d40e97b4893))) (.fork (.fork (.fork (.leaf 0x3463a2f) (.leaf 0xf31))
      (.leaf 0x71b38b190aa58)) (.fork (.leaf 0x3785992c83) (.leaf 0x1990c96)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x106682f) (.leaf 0xec1e48dc66b76)) (.leaf 0x644dc42e03))
      (.fork (.leaf 0x1917) (.leaf 0x147c926))) (.fork (.fork (.fork (.leaf 0x1e9af49)
      (.leaf 0x2b7d5b679c)) (.leaf 0x2b9d4b68b741597ec8b5)) (.fork (.leaf 0x2db54aaa41)
      (.leaf 0x1911)))) (.fork (.fork (.fork (.fork (.leaf 0x17aabd1) (.leaf 0x3211904))
      (.leaf 0x760e0c7059)) (.fork (.leaf 0x3d3d17e833) (.leaf 0x2987063))) (.fork (.fork (.fork
      (.leaf 0x1908c836413205900) (.leaf 0xf3b)) (.leaf 0x1c5eda32fdd15c796)) (.fork
      (.leaf 0x51c5762ba7) (.leaf 0x38c16d4a52))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1482a3f) (.leaf 0xc8752c2066f38701ab5937c99f)) (.leaf 0x6415e5af19)) (.fork
      (.leaf 0x451cede729) (.leaf 0x14d2a55))) (.fork (.fork (.fork (.leaf 0x22c315f)
      (.leaf 0x19237a638d1c40a59)) (.leaf 0x1a2ec8b45b9e7cadf)) (.fork (.leaf 0x22bead1)
      (.leaf 0xba9)))) (.fork (.fork (.fork (.fork (.leaf 0x1c32e17) (.leaf 0x648b2309a0))
      (.leaf 0x760f6a7b49)) (.fork (.leaf 0x1bce985) (.leaf 0xa4c447997ca95))) (.fork (.fork (.fork
      (.leaf 0xda5) (.leaf 0xdda)) (.leaf 0x1920c8b33a579c99e)) (.fork (.leaf 0x2bbaccf)
      (.leaf 0x456937a728))))))

/-- A part of `db63c1`. -/
def db63c1_17 : Bank ℕ :=
  .fork db63c1_15 db63c1_16

/-- A part of `db63c1`. -/
def db63c1_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e729) (.leaf 0xce6))
      (.leaf 0x4115c2adb1)) (.fork (.fork (.leaf 0x102f) (.leaf 0x14b9))
      (.leaf 0x17f0bd05d42e016ecb6c))) (.fork (.fork (.fork (.leaf 0x1c6ee33) (.leaf 0x413d5ae725))
      (.leaf 0xa98547299947c807)) (.fork (.leaf 0x3cdd37e947) (.leaf 0xa5632f974e746)))) (.fork
      (.fork (.fork (.fork (.leaf 0x54f2a71534a98) (.leaf 0x1a288afc1720a10337a638d117e796))
      (.leaf 0x529608b009)) (.fork (.leaf 0x267d10e7fb) (.leaf 0x1e96e33))) (.fork (.fork (.fork
      (.leaf 0xa5952c295d4ac) (.leaf 0x38d1c40a59)) (.leaf 0x2b695a0a41)) (.fork
      (.leaf 0x760d5d6ae1) (.leaf 0x369505a82c3b35c0679d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x117e8b9) (.leaf 0x7a63ce1df894b)) (.leaf 0x4145e72ecd)) (.fork (.leaf 0x1c06775)
      (.leaf 0x6672a7930c756))) (.fork (.fork (.fork (.leaf 0x209f04d) (.leaf 0x71aafe151ca59))
      (.leaf 0x44b2231064805)) (.fork (.leaf 0x1c06a59) (.leaf 0x1c62a584141e70e20)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1944ca0) (.leaf 0x1802bf7)) (.leaf 0x718e2e7169)) (.fork
      (.leaf 0x2bba8bf) (.leaf 0x77c3b416e8833))) (.fork (.fork (.fork (.leaf 0x343fa1b)
      (.leaf 0xe2b)) (.leaf 0x22f916881b)) (.fork (.leaf 0x368abf9)
      (.leaf 0x1906bf75b6aa454b0a55)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20a1048822) (.leaf 0xec1e48e2e6f44)) (.leaf 0x574dc56de5)) (.fork (.leaf 0x15db)
      (.leaf 0x36ad926a634199e9ce36))) (.fork (.fork (.fork (.leaf 0x1e86f41)
      (.leaf 0x79c2b6d0667a7)) (.leaf 0x15d4a5e45d20b88af)) (.fork (.leaf 0x569d33e981)
      (.leaf 0xbd3)))) (.fork (.fork (.fork (.fork (.leaf 0x1714b88) (.leaf 0x41720b5058))
      (.leaf 0x6d4e0c7045)) (.fork (.leaf 0x1dfa833) (.leaf 0x2022fe9))) (.fork (.fork (.fork
      (.leaf 0x2bab5cf) (.leaf 0x9c3)) (.leaf 0x15caae03339766756)) (.fork (.leaf 0x447d74eb89)
      (.leaf 0x7a53d016ec946))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13869bf)
      (.leaf 0xa5e4171e8af2f77e37916ee8b4)) (.leaf 0x574de8aefd)) (.fork (.leaf 0x418cf46721)
      (.leaf 0xef2729))) (.fork (.fork (.fork (.leaf 0x2291146) (.leaf 0x105b7a638d14b2833))
      (.leaf 0x1a20c844581e60acd)) (.fork (.leaf 0x41255a2a6d) (.leaf 0x31f2cf1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7023809c00dfe) (.leaf 0xc896421118774)) (.leaf 0x718f237913)) (.fork
      (.leaf 0x1b7a95f) (.leaf 0x4189c649d3))) (.fork (.fork (.fork (.leaf 0x38c7c61)
      (.leaf 0xe0d)) (.leaf 0x15dcae93325538984)) (.fork (.leaf 0x2976cc5) (.leaf 0xcf2))))))

/-- A part of `db63c1`. -/
def db63c1_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf32797)
      (.leaf 0x648e2bf06682c3d31c68e2c702a9b14b07a2)) (.leaf 0x524dc06ddd)) (.fork (.leaf 0x1293)
      (.leaf 0x14baa535249de4dda))) (.fork (.fork (.fork (.leaf 0x1e44f20)
      (.leaf 0x320b4b95fca5e528e8bf)) (.leaf 0x15aaa4940c97a4889)) (.fork (.leaf 0x459537a959)
      (.leaf 0xc90339d79c99e)))) (.fork (.fork (.fork (.fork (.leaf 0x15b6ad7)
      (.leaf 0x2a51520a8e)) (.leaf 0x646e0b7035)) (.fork (.leaf 0x369d05e825) (.leaf 0x2292ed3)))
      (.fork (.fork (.fork (.leaf 0xa6353129854c0) (.leaf 0x52f5c40adb))
      (.leaf 0xf3679632396ee82e)) (.fork (.leaf 0x3d057f2b77) (.leaf 0xb8a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4be25e92f0976) (.leaf 0x760f6a6f31)) (.leaf 0x4525e32ed3))
      (.fork (.leaf 0x1e9a7a7) (.leaf 0xda6))) (.fork (.fork (.fork (.leaf 0x20bb05b)
      (.leaf 0x7102a454828bf)) (.leaf 0x149ca493bc9984a91)) (.fork (.leaf 0x1dfaa9d)
      (.leaf 0xe32ed217ee79d)))) (.fork (.fork (.fork (.fork (.leaf 0x19facfb)
      (.leaf 0xad5524a064889)) (.leaf 0x68bebab5af)) (.fork (.leaf 0x2ba53a291d)
      (.leaf 0xae745b97ec8af))) (.fork (.fork (.fork (.leaf 0x3697b49) (.leaf 0x724))
      (.leaf 0xf4a7a0323d6ec946)) (.fork (.leaf 0x3c659d2c8f) (.leaf 0x2bb95a87a63d15e7094b))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x113889a) (.leaf 0x111f71529a1372729))
      (.leaf 0x6885c32e0f)) (.fork (.leaf 0x2684ee26e5) (.leaf 0x14b0828))) (.fork (.fork (.fork
      (.leaf 0x1fd4fe8) (.leaf 0x2b7d5b69b9)) (.leaf 0x15dea6345fa0cc8bb)) (.fork
      (.leaf 0x2fdd5bea3f) (.leaf 0xcc3)))) (.fork (.fork (.fork (.fork (.leaf 0x1804c00)
      (.leaf 0x14cea3f)) (.leaf 0x63e62a3147)) (.fork (.leaf 0x20b68b5) (.leaf 0x3473179))) (.fork
      (.fork (.fork (.leaf 0x3237919) (.leaf 0x82f)) (.leaf 0x1c68da830051707a0)) (.fork
      (.leaf 0x5305802ba7) (.leaf 0x13849b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14b2a55) (.leaf 0x3d31c68a594a520cd0527a2)) (.leaf 0x6d35e8af31)) (.fork
      (.leaf 0x45fcf4e72f) (.leaf 0x1762b89))) (.fork (.fork (.fork (.leaf 0x22e7171)
      (.leaf 0x2064f4a7a438095a2828)) (.leaf 0x1a30c8c45c1e80ae1)) (.fork (.leaf 0x52e55c2a91)
      (.leaf 0x8292dfd5a2724)))) (.fork (.fork (.fork (.fork (.leaf 0x1c46e1f) (.leaf 0x22e515e))
      (.leaf 0x139693f3cd9c3c78d)) (.fork (.leaf 0x1c429c3) (.leaf 0x68ba2dcadf))) (.fork (.fork
      (.fork (.leaf 0xe13) (.leaf 0x97d)) (.leaf 0x1c6ae3034155ac9be)) (.fork (.leaf 0x346ecf3)
      (.leaf 0x831bd00f46725))))))

/-- A part of `db63c1`. -/
def db63c1_20 : Bank ℕ :=
  .fork db63c1_18 db63c1_19

/-- A part of `db63c1`. -/
def db63c1_21 : Bank ℕ :=
  .fork db63c1_17 db63c1_20

/-- A part of `db63c1`. -/
def db63c1_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a71f) (.leaf 0x64622e6f40))
      (.leaf 0x4025bb2db1)) (.fork (.fork (.leaf 0xf3f) (.leaf 0x1904))
      (.leaf 0xae05662a414d0a54))) (.fork (.fork (.fork (.leaf 0x1c6ee31) (.leaf 0x2681110770))
      (.leaf 0xa98547299947c805)) (.fork (.leaf 0x3c65342947) (.leaf 0x79a32316ea82c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1522a8f) (.leaf 0xe306d21160798)) (.leaf 0x459609afe9)) (.fork
      (.leaf 0x6484f4276f) (.leaf 0x1e46e0b))) (.fork (.fork (.fork (.leaf 0x293b499)
      (.leaf 0x115f71a38815a0a59)) (.leaf 0x2b695a0a3f)) (.fork (.leaf 0x3452adb)
      (.leaf 0x1b45))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45f22f11748b8)
      (.leaf 0x1d838b9457e0b89a1)) (.leaf 0x411de5eecd)) (.fork (.leaf 0x1bb674d)
      (.leaf 0x12bc72e))) (.fork (.fork (.fork (.leaf 0x2093047) (.leaf 0x1e72a90))
      (.leaf 0x180ab794189c649d1)) (.fork (.leaf 0x3785532a53) (.leaf 0xa535249de4dda)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1930c96) (.leaf 0x2982c01)) (.leaf 0x6d562ff15f)) (.fork
      (.leaf 0x2b6a897) (.leaf 0x7a538c98047a7))) (.fork (.fork (.fork (.leaf 0x324b923)
      (.leaf 0x79c)) (.leaf 0x22f9168819)) (.fork (.leaf 0x68bd7eebd9) (.leaf 0x5309e94c02))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x100c804) (.leaf 0x3b07923831c16d6ecad1))
      (.leaf 0x531dc6eddd)) (.fork (.leaf 0x15b3) (.leaf 0x76036a1920a604181e90e30))) (.fork (.fork
      (.fork (.leaf 0x1e76f37) (.leaf 0x1c5ea5e41497ecad1)) (.leaf 0x15c6a57459a09c8a7)) (.fork
      (.leaf 0x52e5392979) (.leaf 0xbcf)))) (.fork (.fork (.fork (.fork (.leaf 0x16eeb75)
      (.leaf 0x3d11e84f40)) (.leaf 0x6d2e0bb047)) (.fork (.leaf 0x38dd17e829) (.leaf 0x3246f4b)))
      (.fork (.fork (.fork (.leaf 0xaea574aba15ce) (.leaf 0xe23)) (.leaf 0x14aca5132f974e746))
      (.fork (.leaf 0x4045762b7f) (.leaf 0x419a0b8a6c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13729b5) (.leaf 0x52e60b8f3a79c3bc9bb49be)) (.leaf 0x52f5e8aef5)) (.fork
      (.leaf 0x40f4efa725) (.leaf 0xe92721))) (.fork (.fork (.fork (.leaf 0x224111e)
      (.leaf 0x20b6f4c71a2965294833)) (.leaf 0x34399048ae3cb19f8acb)) (.fork (.leaf 0x207aa6d)
      (.leaf 0x6d491747a2)))) (.fork (.fork (.fork (.fork (.leaf 0x6f33791bc4de0)
      (.leaf 0x414a090724)) (.leaf 0x6d4f247905)) (.fork (.leaf 0x30053a2927)
      (.leaf 0xa6141898048bf))) (.fork (.fork (.fork (.leaf 0x38c7c5f) (.leaf 0xa53))
      (.leaf 0x11788b7328d710958)) (.fork (.leaf 0x45459e2ca1) (.leaf 0xd1864622e0f40))))))

/-- A part of `db63c1`. -/
def db63c1_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782)
      (.leaf 0xc92529e2bf0668323d31c688bb)) (.leaf 0x524dc06ddb)) (.fork (.fork (.leaf 0x117b)
      (.leaf 0x0)) (.leaf 0x45ca2bcdbc))) (.fork (.fork (.fork (.leaf 0x1dfaefb)
      (.leaf 0x3839c18b77)) (.leaf 0x2b4d48e8a340b979c887)) (.fork (.leaf 0x451d33e959)
      (.leaf 0x71832156d4a52)))) (.fork (.fork (.fork (.fork (.leaf 0x15aead5)
      (.leaf 0x22d11608ae)) (.leaf 0x646e0bb033)) (.fork (.leaf 0x33ed136819) (.leaf 0x20c6e33)))
      (.fork (.fork (.fork (.leaf 0x14bca5d52e296d4b4) (.leaf 0x4139c44e207012db15aca54))
      (.leaf 0xf3679632396ea82e)) (.fork (.leaf 0x3b4d716b77) (.leaf 0xd1a64722e8f44))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1296947) (.leaf 0x760e2bf05c)) (.leaf 0x4485de2ed3))
      (.fork (.leaf 0x1dfa757) (.leaf 0xc0057427411707a0))) (.fork (.fork (.fork (.leaf 0x20b7059)
      (.leaf 0x52f54b08bf)) (.leaf 0x293148e88f3bb997ca8f)) (.fork (.leaf 0x1d96a6d)
      (.leaf 0xf4c79c)))) (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0) (.leaf 0x3473a2f))
      (.leaf 0x71869734af)) (.fork (.leaf 0x2b7d38e91d) (.leaf 0x52ba09c8a5))) (.fork (.fork (.fork
      (.leaf 0x1a3ed1e68eb471a36) (.leaf 0x20b8a58)) (.leaf 0xf4a7a032356ec946)) (.fork
      (.leaf 0x3b4d946c8f) (.leaf 0xe346d411707a0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x111a889) (.leaf 0x760f246e33)) (.leaf 0x6475c56e03)) (.fork (.leaf 0x1b47)
      (.leaf 0x1030700))) (.fork (.fork (.fork (.leaf 0x1e9ef4b) (.leaf 0x14bd7153859bb48bf))
      (.leaf 0x2bb54c28bd41898048bb)) (.fork (.leaf 0x2e9d51ea3f) (.leaf 0xcbf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17f0bf6) (.leaf 0x12ee927)) (.leaf 0x52b62cb11f)) (.fork
      (.leaf 0x207a895) (.leaf 0x15b1))) (.fork (.fork (.fork (.leaf 0xc89644321d90c)
      (.leaf 0x1047)) (.leaf 0x1c5eda32fe515c796)) (.fork (.leaf 0x52357aaba7)
      (.leaf 0x3ce9372832))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14aaa53)
      (.leaf 0xf4c79c2961294833)) (.leaf 0x6465e82f19)) (.fork (.leaf 0x45bcf2e729)
      (.leaf 0x16eeb6d))) (.fork (.fork (.fork (.leaf 0x22e716f)
      (.leaf 0xaee418de9cf4854e29b13088ba)) (.leaf 0x1a34c8e45d1e88adf)) (.fork
      (.leaf 0x52bd5aea91) (.leaf 0x148d)))) (.fork (.fork (.fork (.fork (.leaf 0x1c42e1d)
      (.leaf 0x3d09e5cef2)) (.leaf 0x74b)) (.fork (.leaf 0x1c2e9b9) (.leaf 0xad43be9994a9b)))
      (.fork (.fork (.fork (.leaf 0xdd7) (.leaf 0x1922)) (.leaf 0x1b50da333f55949b2)) (.fork
      (.leaf 0x63ed9e6ce9) (.leaf 0x20c906382e3d00f46725))))))

/-- A part of `db63c1`. -/
def db63c1_24 : Bank ℕ :=
  .fork db63c1_22 db63c1_23

/-- A part of `db63c1`. -/
def db63c1_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe92747) (.leaf 0x64722e6f44))
      (.leaf 0x4165c52db1)) (.fork (.fork (.leaf 0x1057) (.leaf 0xb76)) (.leaf 0xcc4))) (.fork
      (.fork (.fork (.leaf 0x7663b29d90ec6) (.leaf 0x297305c79bb7696ecad0))
      (.leaf 0xcc865f328192c819)) (.fork (.leaf 0x3d2d3a6947) (.leaf 0xe2f2fe515c796)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5682b39598aca) (.leaf 0x416e0a0f4c71a2965294833))
      (.leaf 0x530e0c7009)) (.fork (.leaf 0x2b7d15e805) (.leaf 0x2026de3))) (.fork (.fork (.fork
      (.leaf 0x29634ad) (.leaf 0xa5cd2bd5aca90)) (.leaf 0x71138616d6828)) (.fork
      (.leaf 0x378d766b6d) (.leaf 0x38c1b48a5e45ce0b8bf6))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x123c91c) (.leaf 0x524dc54e16)) (.leaf 0x416de86ecd)) (.fork (.leaf 0x1c6a7a5)
      (.leaf 0xcf05ec26a1120778))) (.fork (.fork (.fork (.leaf 0x20a304f)
      (.leaf 0x648e0c6c035472949174721)) (.leaf 0xbd85e72e216e8a3f)) (.fork (.leaf 0x38655a2a59)
      (.leaf 0x1b54c924191e98e34)))) (.fork (.fork (.fork (.fork (.leaf 0x198acc1)
      (.leaf 0x2092f31)) (.leaf 0x71a62f3165)) (.fork (.leaf 0x6465162889)
      (.leaf 0xad3451979c889))) (.fork (.fork (.fork (.leaf 0x3443a1f) (.leaf 0x1493))
      (.leaf 0x71b38b1906a58)) (.fork (.leaf 0x760d806bf9) (.leaf 0xca1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1052825) (.leaf 0x64922f915f83238d16ee944))
      (.leaf 0x5755c5ade7)) (.fork (.leaf 0x180b) (.leaf 0xf4c79c3c41e0cefc))) (.fork (.fork (.fork
      (.leaf 0x1e8af43) (.leaf 0x52e695f0668233d31e90f3870b37697f279d))
      (.leaf 0x15d4a5e45d20b88b1)) (.fork (.leaf 0x76053a29c7) (.leaf 0x1901)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1764bb0) (.leaf 0x531a9854c0)) (.leaf 0x718e0bb051)) (.fork
      (.leaf 0x3d1516a833) (.leaf 0x294b045))) (.fork (.fork (.fork (.leaf 0x2bbf5dd)
      (.leaf 0xada)) (.leaf 0x1a28d0f2f6512877c)) (.fork (.leaf 0x44a5762b89) (.leaf 0xb7e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13a49d0) (.leaf 0x71869654b0827bce9e70e03))
      (.leaf 0x5755e8aeff)) (.fork (.leaf 0x447ce8e729) (.leaf 0x111282f))) (.fork (.fork (.fork
      (.leaf 0x22bf15b) (.leaf 0x416de98e3452ca619050756)) (.leaf 0x1a28c8845a1e70ad7)) (.fork
      (.leaf 0x414d5b6a6d) (.leaf 0x1e6ce1e)))) (.fork (.fork (.fork (.fork (.leaf 0x1c1ee0d)
      (.leaf 0x3d39e8894a)) (.leaf 0x6d5747fa1f)) (.fork (.leaf 0x1bca985)
      (.leaf 0xa4c447997ca8f))) (.fork (.fork (.fork (.leaf 0x3b05d80) (.leaf 0xf4b))
      (.leaf 0x1920c8b339d79c99e)) (.fork (.leaf 0x569d9cecc9) (.leaf 0xc8c))))))

/-- A part of `db63c1`. -/
def db63c1_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799)
      (.leaf 0x648e0cd0647a638d1c44e0553622d51187a2)) (.leaf 0x52c5c42ddb)) (.fork (.leaf 0x13ab)
      (.leaf 0x191ac83524a064e02))) (.fork (.fork (.fork (.leaf 0x1e5ef2d) (.leaf 0x15be9c7))
      (.leaf 0x2b6549a8a940e97b4893)) (.fork (.leaf 0x51cd306979) (.leaf 0xd1833cd7b49aa)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15d4ae8) (.leaf 0x1bb8dda)) (.leaf 0x64960cf033)) (.fork
      (.leaf 0x1bca829) (.leaf 0x31f6f23))) (.fork (.fork (.fork (.leaf 0x2b535a7)
      (.leaf 0x4141c6a725)) (.leaf 0x104c82132596fe71e)) (.fork (.leaf 0x3d2d806b77)
      (.leaf 0xa613d298048bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4d2268934099e)
      (.leaf 0x3b06c99)) (.leaf 0x45e5e92ed1)) (.fork (.leaf 0x1fee725) (.leaf 0xf18))) (.fork
      (.fork (.fork (.leaf 0x20cf061) (.leaf 0x15288be)) (.leaf 0x2b655a88953be9994a99)) (.fork
      (.leaf 0x1e5ead1) (.leaf 0x7197690bf9)))) (.fork (.fork (.fork (.fork (.leaf 0x1b4cda4)
      (.leaf 0xd1445a1e70ad7)) (.leaf 0x6d56bbb5bf)) (.fork (.leaf 0x2dd528a927)
      (.leaf 0xae745b97ec8b5))) (.fork (.fork (.fork (.leaf 0x36abb51) (.leaf 0x105d))
      (.leaf 0x833417192ea6c)) (.fork (.leaf 0x3c8d9e6c8f) (.leaf 0xbb1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x45a22c91608ae) (.leaf 0x459623d05254826f1372946))
      (.leaf 0x6d2dc56e19)) (.fork (.leaf 0x299ce3e6ed) (.leaf 0x1294832))) (.fork (.fork (.fork
      (.leaf 0x2025010) (.leaf 0x2962adf)) (.leaf 0x2bb14c08bc41818008bf)) (.fork
      (.leaf 0x30055d2a3f) (.leaf 0x14b5)))) (.fork (.fork (.fork (.fork (.leaf 0x1908c82)
      (.leaf 0x1536a41)) (.leaf 0x68e62f3151)) (.fork (.leaf 0x22e68b5) (.leaf 0x3cd9c3c78f)))
      (.fork (.fork (.fork (.leaf 0x323b91b) (.leaf 0xefd)) (.leaf 0x1c68da8300d1707a0)) (.fork
      (.leaf 0x57457f2bb3) (.leaf 0x418a0b0a68))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14d2a67) (.leaf 0x3d31c68e2252ca5290667a2)) (.leaf 0x7185e82f37)) (.fork
      (.leaf 0x530cf46749) (.leaf 0x19d2c8f))) (.fork (.fork (.fork (.leaf 0x8bf45f22f5178)
      (.leaf 0x68bf23390583240cdc44e2056822d1112798)) (.leaf 0x1a3ac9145e9e94ae9)) (.fork
      (.leaf 0x2b56a9f) (.leaf 0xa5eb2154b08bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x71638a9c50e26) (.leaf 0x2dd928c82e)) (.leaf 0x27552927a538c98047a1)) (.fork
      (.leaf 0x3bc52f2947) (.leaf 0x6489e94ae9))) (.fork (.fork (.fork (.leaf 0xec7)
      (.leaf 0x14b3)) (.leaf 0x8b044e222105c824)) (.fork (.leaf 0x3c65c02da7)
      (.leaf 0x2bb8f4c7a2bce199294b))))))

/-- A part of `db63c1`. -/
def db63c1_27 : Bank ℕ :=
  .fork db63c1_25 db63c1_26

/-- A part of `db63c1`. -/
def db63c1_28 : Bank ℕ :=
  .fork db63c1_24 db63c1_27

/-- A part of `db63c1`. -/
def db63c1_29 : Bank ℕ :=
  .fork db63c1_21 db63c1_28

/-- A part of `db63c1`. -/
def db63c1_30 : Bank ℕ :=
  .fork db63c1_14 db63c1_29

/-- The clauses of the refutation of the board 63c1. -/
def db63c1 : Bank ℕ :=
  db63c1_30

end RACatalog.S4N0.RA2997
