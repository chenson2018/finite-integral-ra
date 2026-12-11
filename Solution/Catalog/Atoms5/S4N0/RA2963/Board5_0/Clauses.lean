/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 5_0 of $2963_{3013}$

The board of the chart 0 of the far graphs on 5 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db5_0.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 5_0. -/
def board5_0 : Board :=
  ⟨30,
    (words [0x6342108410842101, 0xc6318c6318c6318c, 0xad6110820a0c6318, 0x7bdef7bdef7bd6b5,
        0x10448f7bdef7bdef, 0xef7bdef5ad6b5884, 0xdef7bdef7bdef7bd, 0xbd6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdef5ad6, 0x84123def7bdef7bd,
        0xbdef7bd6b5ad6088, 0x7bdef7bdef7bdef7, 0x44912906d6b5ad0f, 0x417bdef7bdef2108,
        0x32b5ad6b43def088, 0xbc84211ef7bc8908, 0x5ad01109ef7bdef7, 0xf7bdef224114ad6b,
        0x417bdef210847bde, 0x520ca48b5ad6b408, 0x11ef7bdef7bc2210, 0x4ad6b5ad0f7bc842,
        0x1088417bdef06484, 0xef190847bdef0884, 0xe42083e17bc8f7bd, 0xffffffffffffffff,
        0x789ef23def7bc6ff, 0xfffffffffff90411, 0x8f7bdef1bfffffff, 0xfffffe20889e27bc,
        0xbc6fffffffffffff, 0x84442785ef23def7, 0xffffffffffffffff, 0x2f791ef7bdef1bff,
        0xfffffe42083ffffe, 0xbdef7bc6ffffffff, 0x904117ffff93de47, 0xf1bfffffffffffff,
        0xffffe4f791ef7bde, 0xffffffffffe20889, 0xbde47bdef7bc6fff, 0xfffff844427ffff8,
        0xf7bdef1bffffffff, 0xfffffffffe2f23de, 0xc6ffffffffe42083, 0xffff93c8f7bdef7b,
        0xfffff904117fffff, 0xf23def7bdef1bfff, 0x20889fffffffffe4, 0xdef7bc6ffffffffe,
        0xfffffffff8bc8f7b, 0x1bffffffff844427, 0xffffe47bc2f7bdef, 0x42083fffffffffff,
        0x1ef13def7bc6fffe, 0xfffffffffffffff9, 0x7bdef1bfff904117, 0xfffffffffe47bc4f,
        0x6fffe20889ffffff, 0xffff91ef0bdef7bc, 0x44427fffffffffff, 0x89ef7bdef1bfff8,
        0xfffffffffffffe8f, 0xef7bc62083ffffff, 0xffffffffa3c427bd, 0x84117fffffffffff,
        0xffe8f105ef7bdef1, 0xffffffffffffffff, 0x889f]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1e8000000000, 0x0, 0x4000000000000000, 0x78, 0x0, 0x1e0100000, 0x0, 0x780004000000000,
        0x0, 0x6000000000000000, 0xe0000])⟩

/-- A part of `db5_0`. -/
def db5_0_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4070) (.leaf 0x91)) (.leaf 0x194aa4f))
      (.fork (.fork (.leaf 0x11e085) (.leaf 0xcb8)) (.leaf 0x3cb7d35))) (.fork (.fork (.fork
      (.leaf 0x5a42d19688b42) (.leaf 0x7e3594cca453629a14a4111)) (.leaf 0x29cecb5)) (.fork
      (.leaf 0x24a11b) (.leaf 0x2c3d614b05580168a7be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x112c890) (.leaf 0x92d)) (.leaf 0x1972af9)) (.fork (.leaf 0x61d420e0cd)
      (.leaf 0x3ce3e5b))) (.fork (.fork (.fork (.leaf 0x1d4aea4751ba89d42) (.leaf 0xf2e750d740af3))
      (.leaf 0x3a5ecad)) (.fork (.leaf 0x1242897) (.leaf 0x3a95d40e9b32b54b092c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x224110) (.leaf 0xe1)) (.leaf 0x3a5ea57)) (.fork (.fork
      (.leaf 0x534c1d20af) (.leaf 0xbb6)) (.leaf 0x3f3bd43))) (.fork (.fork (.fork
      (.leaf 0x195ecad) (.leaf 0x4629c0cba25cf2078ede11a)) (.leaf 0x332ecb5)) (.fork
      (.leaf 0x197e76f) (.leaf 0x1f86f2d74bb804ba1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13869bd) (.leaf 0x1acf)) (.leaf 0x3a92bb7)) (.fork (.leaf 0x74bc2220f5)
      (.leaf 0xb6e5b22d696a09bd))) (.fork (.fork (.fork (.leaf 0x125a0f5)
      (.leaf 0xf37f969988cc0534a929268926)) (.leaf 0x3577861)) (.fork (.leaf 0x3a5e927)
      (.leaf 0x15e476e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0)
      (.leaf 0xb9)) (.leaf 0x30e6a61)) (.fork (.fork (.leaf 0x49f41d2099) (.leaf 0x819))
      (.leaf 0x3cebd43))) (.fork (.fork (.fork (.leaf 0x176ebb3) (.leaf 0x104e11d))
      (.leaf 0x2e56ca7)) (.fork (.leaf 0x1066761) (.leaf 0x19a0ccb6633304b65)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1266931) (.leaf 0x106)) (.leaf 0x20bebb1)) (.fork (.leaf 0x1e60e9)
      (.leaf 0x3f3bf93))) (.fork (.fork (.fork (.leaf 0x1f8efc67e2bf11f86) (.leaf 0x1980cb5))
      (.leaf 0x3f42cc5)) (.fork (.leaf 0x195e92b) (.leaf 0x3f41f96fc632fd4d493e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x40f2071034818) (.leaf 0x14d3)) (.leaf 0x3cb6a61)) (.fork
      (.leaf 0x1c20c3) (.leaf 0x3f17e5b))) (.fork (.fork (.fork (.leaf 0x198acc3)
      (.leaf 0x3f46cb9)) (.leaf 0x196eca3)) (.fork (.leaf 0x3cc681f) (.leaf 0x418209903876f))))
      (.fork (.fork (.fork (.fork (.leaf 0x14c2a5f) (.leaf 0x173f)) (.leaf 0x24f6ca7)) (.fork
      (.leaf 0x797c2260ff) (.leaf 0xcc065b32b1944af3))) (.fork (.fork (.fork (.leaf 0xf6071)
      (.leaf 0x15e492a)) (.leaf 0x3cb7c09)) (.fork (.leaf 0x3f2a93d) (.leaf 0x2e8903c111))))))

/-- A part of `db5_0`. -/
def db5_0_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x9b)) (.leaf 0x1986a6d))
      (.fork (.fork (.leaf 0x462c24e08f) (.leaf 0x76f)) (.leaf 0x3cdfd43))) (.fork (.fork (.fork
      (.leaf 0x1746b9f) (.leaf 0xfd1a9554a49c3)) (.leaf 0x2c2acb5)) (.fork (.leaf 0x105a751)
      (.leaf 0x2e95740b9b5cb169e7c8)))) (.fork (.fork (.fork (.fork (.leaf 0x49624a9250926)
      (.leaf 0x1609)) (.leaf 0x1e52ba7)) (.fork (.leaf 0x6ac41d20df) (.leaf 0x3f37f89))) (.fork
      (.fork (.fork (.leaf 0x3cdbe6b) (.leaf 0xcaf)) (.leaf 0x3f1acc5)) (.fork (.leaf 0x175a897)
      (.leaf 0x3ce5e68f2f32dd4bc932))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xeae751)
      (.leaf 0xeb)) (.leaf 0x3a8ea55)) (.fork (.fork (.leaf 0x584c1fe0b7) (.leaf 0x760))
      (.leaf 0x3f47d4b))) (.fork (.fork (.fork (.leaf 0x1972cb7) (.leaf 0x3f4676f))
      (.leaf 0x358acb5)) (.fork (.leaf 0x3a72823) (.leaf 0x3f39e70ea2706176682c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14aea55) (.leaf 0xa63)) (.leaf 0x3f46bb5)) (.fork (.leaf 0x750c24a0f5)
      (.leaf 0x1acccd061d2e90a6b))) (.fork (.fork (.fork (.leaf 0x1746113) (.leaf 0xa61))
      (.leaf 0x3a87c1d)) (.fork (.leaf 0x3cca931) (.leaf 0x655294924c0f5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1d40e8) (.leaf 0xc3)) (.leaf 0x14baa53)) (.fork (.fork
      (.leaf 0x1720a5) (.leaf 0x127)) (.leaf 0x3f1fd2f))) (.fork (.fork (.fork (.leaf 0x194eca5)
      (.leaf 0x7e41756a57)) (.leaf 0x2e92cc5)) (.fork (.leaf 0xf7e76f)
      (.leaf 0x359dac4d5d6ac16e27e6)))) (.fork (.fork (.fork (.fork (.leaf 0x127e93d)
      (.leaf 0x161f)) (.leaf 0x3a5eb9f)) (.fork (.leaf 0x70142220e9) (.leaf 0x15fea694e9a4f4921)))
      (.fork (.fork (.fork (.leaf 0x1fa2fd07e7bf39f9a) (.leaf 0xf2e32ad740a5449f24d1240111))
      (.leaf 0x2c2b3bb)) (.fork (.leaf 0x127a91f) (.leaf 0x1db8eb4750))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x104e823) (.leaf 0x1983)) (.leaf 0x3f2aa69)) (.fork
      (.leaf 0x5d2c20e0c1) (.leaf 0x3f37e6f))) (.fork (.fork (.fork (.leaf 0x1d36e9a74cba61d2e)
      (.leaf 0x1d4366032d595eba0)) (.leaf 0x3806ca7)) (.fork (.leaf 0x1046819)
      (.leaf 0x3a91d3ee9a32ad4ac92a)))) (.fork (.fork (.fork (.fork (.leaf 0x14daa6b)
      (.leaf 0x79d3cd5e6065c32d14a8930)) (.leaf 0x2532cc5)) (.fork (.leaf 0x7e4423a107)
      (.leaf 0x253529094349f164e7a0))) (.fork (.fork (.fork (.leaf 0x37f423a071) (.leaf 0x92b))
      (.leaf 0x3f47c1f)) (.fork (.leaf 0x14d69c3) (.leaf 0x73))))))

/-- A part of `db5_0`. -/
def db5_0_2 : Bank ℕ :=
  .fork db5_0_0 db5_0_1

/-- A part of `db5_0`. -/
def db5_0_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c084) (.leaf 0x85)) (.leaf 0x195ea57))
      (.fork (.fork (.leaf 0x45dc22608f) (.leaf 0x774)) (.leaf 0x3cc3d2f))) (.fork (.fork (.fork
      (.leaf 0x5b82db96d8b6a) (.leaf 0x1fa3fcbf4b9958ba052e26f127c920)) (.leaf 0x2bfeca7)) (.fork
      (.leaf 0x103e757) (.leaf 0x2c3d614b0558016927be)))) (.fork (.fork (.fork (.fork
      (.leaf 0x491248123c91c) (.leaf 0xcb1)) (.leaf 0x1c0ebb3)) (.fork (.leaf 0x660c1d20d7)
      (.leaf 0x3f3bf87))) (.fork (.fork (.fork (.leaf 0x3cc3e5d) (.leaf 0x330995e930))
      (.leaf 0x3f0ecc1)) (.fork (.leaf 0x126a897) (.leaf 0x3ce9e6af3032d54c0934))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x24c124) (.leaf 0xd5)) (.leaf 0x3a72a57)) (.fork (.fork
      (.leaf 0x58041d20b7) (.leaf 0x9c3)) (.leaf 0x3f43d43))) (.fork (.fork (.fork
      (.leaf 0x196ecb5) (.leaf 0xcb457929a94bea5652624f9254920)) (.leaf 0x355eca7)) (.fork
      (.leaf 0x1062775) (.leaf 0x1f90f3274e3818bab)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52c29594a8a52) (.leaf 0xfe)) (.leaf 0x3f2ebab)) (.fork (.leaf 0x74e42360f5)
      (.leaf 0x1ab8cc66182e68a57))) (.fork (.fork (.fork (.leaf 0x14b20f5) (.leaf 0x3cdea5c))
      (.leaf 0x3a87c17)) (.fork (.leaf 0x1276931) (.leaf 0x651292923c0e9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1ac0d4) (.leaf 0xad)) (.leaf 0x14bea4b)) (.fork (.fork
      (.leaf 0x4a3c1fe099) (.leaf 0x112)) (.leaf 0x3f13d2f))) (.fork (.fork (.fork
      (.leaf 0x1946ca1) (.leaf 0xfd1a9554a476f)) (.leaf 0x2e82cb5)) (.fork (.leaf 0x176e831)
      (.leaf 0x359dac4d5d6ac16da7e6)))) (.fork (.fork (.fork (.fork (.leaf 0x4a024f927893a)
      (.leaf 0x13c5)) (.leaf 0x3806ba3)) (.fork (.leaf 0x2120eb) (.leaf 0x118082a3ca1bf8827)))
      (.fork (.fork (.fork (.leaf 0x1f98fcb7e53f25f90) (.leaf 0x3f25f90662b30127893a))
      (.leaf 0x29cf291)) (.fork (.leaf 0x198a93f) (.leaf 0x3f41f96fc633054d493e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x103a81b) (.leaf 0x172d)) (.leaf 0x3cdea5d)) (.fork
      (.leaf 0x5cd41ea0c1) (.leaf 0x3f1fe5b))) (.fork (.fork (.fork (.leaf 0x1c0ae04701b809c02)
      (.leaf 0x3a5ecc5)) (.leaf 0x198aca7)) (.fork (.leaf 0x3cde833) (.leaf 0x5da2ea9740af3))))
      (.fork (.fork (.fork (.fork (.leaf 0x14daa67) (.leaf 0x1ac3)) (.leaf 0x2522cb5)) (.fork
      (.leaf 0x79bc24a0ff) (.leaf 0x1988cba65832995f2774))) (.fork (.fork (.fork (.leaf 0x122073)
      (.leaf 0x752995692a)) (.leaf 0x3ce7c1b)) (.fork (.leaf 0x14ae9c3) (.leaf 0x2e9904411d))))))

/-- A part of `db5_0`. -/
def db5_0_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0xa3)) (.leaf 0x2e92a69))
      (.fork (.fork (.leaf 0x15e09b) (.leaf 0x831)) (.leaf 0x3cdfd4b))) (.fork (.fork (.fork
      (.leaf 0x1756ba7) (.leaf 0x3f46bb25d0207024e11d)) (.leaf 0x2c3acc5)) (.fork (.leaf 0x14ce75b)
      (.leaf 0x2e95740b9b5cb16a67c8)))) (.fork (.fork (.fork (.fork (.leaf 0x1256929)
      (.leaf 0x1ab9)) (.leaf 0x2096b9d)) (.fork (.leaf 0x6b0c1fe0df) (.leaf 0x3f47f8f))) (.fork
      (.fork (.fork (.leaf 0x3cebe71) (.leaf 0xb0a582968c7be)) (.leaf 0x3f46cc3)) (.fork
      (.leaf 0x194a923) (.leaf 0xf377993cb4cb9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xec275b) (.leaf 0x127d)) (.leaf 0x3cbaa5d)) (.fork (.leaf 0x1960c1)
      (.leaf 0x3a87d31))) (.fork (.fork (.fork (.leaf 0x198acbf) (.leaf 0x7e8fce1d2f))
      (.leaf 0x359acc5)) (.fork (.leaf 0x3cb6819) (.leaf 0x3f39e70ea2706176e82c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14bea5d) (.leaf 0x128f)) (.leaf 0x1762ba7)) (.fork (.leaf 0x20e0fd)
      (.leaf 0xa6a53029594989bd))) (.fork (.fork (.fork (.leaf 0x19620f5) (.leaf 0x1e65))
      (.leaf 0x3cb7c03)) (.fork (.leaf 0x3f1693d) (.leaf 0x66029a1278107)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1fc0fc) (.leaf 0xcb)) (.leaf 0x3a62a53)) (.fork (.fork
      (.leaf 0x4f1420e0a5) (.leaf 0x124)) (.leaf 0x3f2fd39))) (.fork (.fork (.fork
      (.leaf 0x195acab) (.leaf 0xd626ae96dc7e6)) (.leaf 0x30d6cb5)) (.fork (.leaf 0xfce76f)
      (.leaf 0x3f11e5ce98701173e818)))) (.fork (.fork (.fork (.fork (.leaf 0x128293f)
      (.leaf 0x1875)) (.leaf 0x3a86bb3)) (.fork (.leaf 0x706424a0e9) (.leaf 0x1612a734eea51c935)))
      (.fork (.fork (.fork (.leaf 0x3f47f9f) (.leaf 0xfc779bfcb4ca352a24f9268926))
      (.leaf 0x331b737)) (.fork (.leaf 0x1262927) (.leaf 0x1384760))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x106682d) (.leaf 0xf3)) (.leaf 0x194aaf9)) (.fork (.leaf 0x615c1d20cd)
      (.leaf 0x3f43e6f))) (.fork (.fork (.fork (.leaf 0x3a6fd31) (.leaf 0x1d2e661330195e930))
      (.leaf 0x1982cad)) (.fork (.leaf 0x105a823) (.leaf 0x3a8dd3ce9932b54a8928)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15f2af3) (.leaf 0x1d3ce9932a94a893e49a2481122832)) (.leaf 0x2776cb5))
      (.fork (.leaf 0x236111) (.leaf 0x253529094349f16567a0))) (.fork (.fork (.fork
      (.leaf 0x12207d) (.leaf 0x1d4a)) (.leaf 0x3837c07)) (.fork (.leaf 0x175a9c3) (.leaf 0x7b))))))

/-- A part of `db5_0`. -/
def db5_0_5 : Bank ℕ :=
  .fork db5_0_3 db5_0_4

/-- A part of `db5_0`. -/
def db5_0_6 : Bank ℕ :=
  .fork db5_0_2 db5_0_5

/-- A part of `db5_0`. -/
def db5_0_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf807a) (.leaf 0x8e)) (.leaf 0x194ea4d))
      (.fork (.fork (.leaf 0x417c24a087) (.leaf 0x833)) (.leaf 0x3cb7d37))) (.fork (.fork (.fork
      (.leaf 0x5a92d4169cb4c) (.leaf 0x7e8d94cca45d029a14a49c3)) (.leaf 0x2bfeca3)) (.fork
      (.leaf 0x123a751) (.leaf 0x161cb095822bfcb47)))) (.fork (.fork (.fork (.fork
      (.leaf 0x112e891) (.leaf 0xa59)) (.leaf 0x1742af9)) (.fork (.leaf 0x1be0d5)
      (.leaf 0x3cdfe5d))) (.fork (.fork (.fork (.leaf 0x3a93d45) (.leaf 0xe97330995e930))
      (.leaf 0x197ecb5)) (.fork (.leaf 0x1256897) (.leaf 0xea174e3a5ccaf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x23811a) (.leaf 0xde)) (.leaf 0x3a72a53)) (.fork (.fork
      (.leaf 0x53c420e0af) (.leaf 0x751)) (.leaf 0x3f3fd47))) (.fork (.fork (.fork
      (.leaf 0x65d32e196ccb4) (.leaf 0x7e8d96a76f)) (.leaf 0x355eca3)) (.fork (.leaf 0x103a775)
      (.leaf 0x3f11e5ce987011746818)))) (.fork (.fork (.fork (.fork (.leaf 0x5272931494a48)
      (.leaf 0xfd)) (.leaf 0x3f1aba3)) (.fork (.leaf 0x74cc2260f5) (.leaf 0x1aaecc1615ae54a4d)))
      (.fork (.fork (.fork (.leaf 0x126e0ff) (.leaf 0x1980a5c)) (.leaf 0x358b86b)) (.fork
      (.leaf 0x3a8a927) (.leaf 0x15f0774)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1980ca) (.leaf 0xb6)) (.leaf 0x359aa69)) (.fork (.fork (.leaf 0x4a141ea099)
      (.leaf 0x81f)) (.leaf 0x3cefd43))) (.fork (.fork (.fork (.leaf 0x6533291944ca0)
      (.leaf 0x7e8d764ba04192070ede11d)) (.leaf 0x2e6ecab)) (.fork (.leaf 0x174681d)
      (.leaf 0x359dac4d5d6ac16d67e6)))) (.fork (.fork (.fork (.fork (.leaf 0x126a931)
      (.leaf 0x129b)) (.leaf 0x2316bb3)) (.fork (.leaf 0x1fe0eb) (.leaf 0x11768253c79be481d)))
      (.fork (.fork (.fork (.leaf 0x3f1bf8b) (.leaf 0x198076f)) (.leaf 0x29bb287)) (.fork
      (.leaf 0x1986941) (.leaf 0x3f3df94fc533054d093c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x103e819) (.leaf 0x1601)) (.leaf 0x3ccaa5d)) (.fork (.leaf 0x5cb41d20c1)
      (.leaf 0x3f1be5b))) (.fork (.fork (.fork (.leaf 0x1872c3861bb0d986a) (.leaf 0x1fa3))
      (.leaf 0x1982ca3)) (.fork (.leaf 0x3cca823) (.leaf 0x5d92ea173caf3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x53629a94d0a66) (.leaf 0x186f)) (.leaf 0x250ecab)) (.fork (.leaf 0x79a423a0ff)
      (.leaf 0xcc265c32b9948af3))) (.fork (.fork (.fork (.leaf 0x10e073) (.leaf 0x3cb7d49))
      (.leaf 0x3cb7c0b)) (.fork (.leaf 0x3f32941) (.leaf 0x2eb105011b))))))

/-- A part of `db5_0`. -/
def db5_0_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x98)) (.leaf 0x198aa6b))
      (.fork (.fork (.leaf 0x146099) (.leaf 0x81d)) (.leaf 0x3cdfd49))) (.fork (.fork (.fork
      (.leaf 0x1752ba7) (.leaf 0x3806ba2)) (.leaf 0x2c3acc1)) (.fork (.leaf 0x149275b)
      (.leaf 0x1748b9f5cd2e54b51)))) (.fork (.fork (.fork (.fork (.leaf 0x1256927) (.leaf 0x1735))
      (.leaf 0x1e66bb1)) (.fork (.leaf 0x6ae41ea0df) (.leaf 0x3f3ff8b))) (.fork (.fork (.fork
      (.leaf 0x1e76f3a79cbce1e6e) (.leaf 0x1d2f)) (.leaf 0x3f2ecc5)) (.fork (.leaf 0x1762891)
      (.leaf 0x3ce9e6af3032dd4c0934))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xec075a)
      (.leaf 0xe8)) (.leaf 0x14cea5d)) (.fork (.fork (.leaf 0x587c20e0b7) (.leaf 0x0))
      (.leaf 0x3a8bd2f))) (.fork (.fork (.fork (.leaf 0x6623309980cbe) (.leaf 0xfce79c3a5ebb3))
      (.leaf 0x359acc1)) (.fork (.leaf 0x3a96833) (.leaf 0x3f39e70ea2706176a82c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53129814bca5c) (.leaf 0xcbb)) (.leaf 0x1766b9f)) (.fork
      (.leaf 0x751c24e0f5) (.leaf 0x93e49a24a9240891))) (.fork (.fork (.fork (.leaf 0x176e127)
      (.leaf 0xa53)) (.leaf 0x3a87c1f)) (.fork (.leaf 0x3ce2931) (.leaf 0x65a29712600ff))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e80f2) (.leaf 0xc0)) (.leaf 0x14d2a55))
      (.fork (.fork (.leaf 0x4e9c1d20a5) (.leaf 0x82f)) (.leaf 0x3f1fd37))) (.fork (.fork (.fork
      (.leaf 0x65832b9958caa) (.leaf 0x1956a57)) (.leaf 0x30c2cab)) (.fork (.leaf 0xf9276f)
      (.leaf 0x3f11e5ce98701173a818)))) (.fork (.fork (.fork (.fork (.leaf 0x128293d)
      (.leaf 0x174b)) (.leaf 0x3a72ba7)) (.fork (.leaf 0x703423a0e9) (.leaf 0x1608a6e4ec250892b)))
      (.fork (.fork (.fork (.leaf 0x3f47f9d) (.leaf 0xf37f4c1744ba0)) (.leaf 0x30db741)) (.fork
      (.leaf 0x1282923) (.leaf 0x112c756))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x41920c105c82c) (.leaf 0x1ab1)) (.leaf 0x3f46a6d)) (.fork (.leaf 0x1c20cd)
      (.leaf 0x3f3fe6f))) (.fork (.fork (.fork (.leaf 0x3a6bd31) (.leaf 0x1d2e662b30195e930))
      (.leaf 0x196acab)) (.fork (.leaf 0x105e81b) (.leaf 0x3a95d40e9b32ad4b092c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15f0af2) (.leaf 0x3ce9e6af3032e14a8930)) (.leaf 0x2762cab)) (.fork
      (.leaf 0x7e7424a107) (.leaf 0x12989474a124f4b29))) (.fork (.fork (.fork (.leaf 0x381c24e071)
      (.leaf 0xaf2)) (.leaf 0x3833c03)) (.fork (.leaf 0x173a9bd) (.leaf 0x70))))))

/-- A part of `db5_0`. -/
def db5_0_9 : Bank ℕ :=
  .fork db5_0_7 db5_0_8

/-- A part of `db5_0`. -/
def db5_0_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x86)) (.leaf 0x1972a61))
      (.fork (.fork (.leaf 0x460423a08f) (.leaf 0x1e5a)) (.leaf 0x3cc7d2f))) (.fork (.fork (.fork
      (.leaf 0x5d12e8173cb9c) (.leaf 0x1fa3e0129554a49c3)) (.leaf 0x2c16cab)) (.fork
      (.leaf 0x1052757) (.leaf 0x2e95740b9b5cb169a7c8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x124291f) (.leaf 0x1285)) (.leaf 0x1e3eb9d)) (.fork (.leaf 0x668420e0d7)
      (.leaf 0x3f47f87))) (.fork (.fork (.fork (.leaf 0x3cc7e5d) (.leaf 0xcc3)) (.leaf 0x3f0ecc5))
      (.fork (.leaf 0x1746897) (.leaf 0x3cede6cf3132d54c4936))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xeac750) (.leaf 0xd6)) (.leaf 0x3a86a53)) (.fork (.fork (.leaf 0x58241ea0b7)
      (.leaf 0x75a)) (.leaf 0x3f47d43))) (.fork (.fork (.fork (.leaf 0x1972cb5) (.leaf 0x3f46a52))
      (.leaf 0x3576cab)) (.fork (.leaf 0x380681f) (.leaf 0x3f39e70ea2706176282c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14aaa53) (.leaf 0x937)) (.leaf 0x3f42bb7)) (.fork (.leaf 0x74f423a0f5)
      (.leaf 0x1ac2ccb61aae7ca61))) (.fork (.fork (.fork (.leaf 0x14c60ff) (.leaf 0xa5c))
      (.leaf 0x3a87c1b)) (.fork (.leaf 0x3cb6931) (.leaf 0x65329392440e9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf 0xae)) (.leaf 0x14daa4f)) (.fork (.fork
      (.leaf 0x4a6c20e099) (.leaf 0x81a)) (.leaf 0x3f17d33))) (.fork (.fork (.fork
      (.leaf 0x194eca3) (.leaf 0x7e8d4aaa52)) (.leaf 0x2e92cc1)) (.fork (.leaf 0xf4276f)
      (.leaf 0x1accd616ae355cb6f)))) (.fork (.fork (.fork (.fork (.leaf 0x127a93b) (.leaf 0x14f1))
      (.leaf 0x383abb7)) (.fork (.leaf 0x700c2260e9) (.leaf 0x118a82f3cc9c0c831))) (.fork (.fork
      (.fork (.leaf 0x3f2ff93) (.leaf 0x1f92fc87e23f0dd4a662b30149493a)) (.leaf 0x2c173b1)) (.fork
      (.leaf 0x126691f) (.leaf 0x3f39f92fc433154cc93a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x103e81d) (.leaf 0x1857)) (.leaf 0x3f12a67)) (.fork (.leaf 0x5cfc1fe0c1)
      (.leaf 0x3f2be65))) (.fork (.fork (.fork (.leaf 0x1c1ee0e706b831c16) (.leaf 0x1d39))
      (.leaf 0x3806ca3)) (.fork (.leaf 0x3f26823) (.leaf 0xe0b7033804ca5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14daa69) (.leaf 0x1e74f35798332ccb5)) (.leaf 0x2532cc1)) (.fork
      (.leaf 0x7e24222107) (.leaf 0x253529094349f164a7a0))) (.fork (.fork (.fork
      (.leaf 0x37cc226071) (.leaf 0x3a9492a)) (.leaf 0x3f47c17)) (.fork (.leaf 0x14c29c3)
      (.leaf 0x2ed9064125))))))

/-- A part of `db5_0`. -/
def db5_0_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0xa4)) (.leaf 0x30e2a61))
      (.fork (.fork (.leaf 0x17209b) (.leaf 0x111)) (.leaf 0x3ce7d43))) (.fork (.fork (.fork
      (.leaf 0x5db2ed1764bb0) (.leaf 0x79cbcd1e5e65bb2d14d8a6a53429594989bd)) (.leaf 0x2e56ca3))
      (.fork (.leaf 0x1052761) (.leaf 0x1874c3561830acb5b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49b24d1264930) (.leaf 0x109)) (.leaf 0x20aaba7)) (.fork (.leaf 0x6b3c20e0df)
      (.leaf 0x3f47f91))) (.fork (.fork (.fork (.leaf 0x3cefe71) (.leaf 0x9484a196507a0))
      (.leaf 0x3f36cc5)) (.fork (.leaf 0x194e921) (.leaf 0x3f39f92fc432fd4cc93a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xeea76f) (.leaf 0x13a7)) (.leaf 0x3cb6a5f)) (.fork
      (.leaf 0x1ae0c3) (.leaf 0x3f0fe5b))) (.fork (.fork (.fork (.leaf 0x198acc1) (.leaf 0xca5))
      (.leaf 0x1956ca1)) (.fork (.leaf 0x3cb681f) (.leaf 0x490234110)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14c2a5d) (.leaf 0x1613)) (.leaf 0x24f6ca3)) (.fork (.leaf 0x796c2220ff)
      (.leaf 0x197ccb465532815e676e))) (.fork (.fork (.fork (.leaf 0x19760ff) (.leaf 0x1e6f))
      (.leaf 0x3cb7c05)) (.fork (.leaf 0x3f1e941) (.leaf 0x66229b1280107)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x210106) (.leaf 0xcc)) (.leaf 0x3a5ea55)) (.fork (.fork
      (.leaf 0x16e0ad) (.leaf 0x82c)) (.leaf 0x3f33d41))) (.fork (.fork (.fork (.leaf 0x195ecab)
      (.leaf 0x3f46a57)) (.leaf 0x331acab)) (.fork (.leaf 0x194276f)
      (.leaf 0x3f15e5ee99701973e81a)))) (.fork (.fork (.fork (.fork (.leaf 0x13849bc)
      (.leaf 0x19a1)) (.leaf 0x3a92bb5)) (.fork (.leaf 0x2120f5) (.leaf 0x161ca784f1253093f)))
      (.fork (.fork (.fork (.leaf 0x3f47fa1) (.leaf 0x7e3bf11f86e9e32a9746a5449f24d1240832))
      (.leaf 0x332f741)) (.fork (.leaf 0x127a929) (.leaf 0x2bc9378890))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1066831) (.leaf 0xf4)) (.leaf 0x195eaf9)) (.fork (.leaf 0x61bc1fe0cd)
      (.leaf 0x3f47e6f))) (.fork (.fork (.fork (.leaf 0x3a83d3f) (.leaf 0x7973a86b9f))
      (.leaf 0x3a5ecab)) (.fork (.leaf 0x137a891) (.leaf 0x3a91d3ee9a32b54ac92a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5952ca164cb24) (.leaf 0x3f47e5b)) (.leaf 0x29bacab)) (.fork
      (.leaf 0x24e113) (.leaf 0x2c3d614b0558016867be))) (.fork (.fork (.fork (.leaf 0x3ccc24a07d)
      (.leaf 0xaf9)) (.leaf 0x3cb7d33)) (.fork (.leaf 0x176e9c3) (.leaf 0x7c))))))

/-- A part of `db5_0`. -/
def db5_0_12 : Bank ℕ :=
  .fork db5_0_10 db5_0_11

/-- A part of `db5_0`. -/
def db5_0_13 : Bank ℕ :=
  .fork db5_0_9 db5_0_12

/-- A part of `db5_0`. -/
def db5_0_14 : Bank ℕ :=
  .fork db5_0_6 db5_0_13

/-- The clauses of the refutation of the board 5_0. -/
def db5_0 : Bank ℕ :=
  db5_0_14

end RACatalog.S4N0.RA2963
