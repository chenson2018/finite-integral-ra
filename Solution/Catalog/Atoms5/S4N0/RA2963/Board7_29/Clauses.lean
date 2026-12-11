/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 7_29 of $2963_{3013}$

The board of the chart 29 of the far graphs on 7 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db7_29.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 7_29. -/
def board7_29 : Board :=
  ⟨34,
    (words [0x842108410842101, 0xc6318c6318c6318d, 0x820a0c6318c6318, 0x7bdef5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bd6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bd6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef5ad6b, 0xf7bdef7bdef7bde,
        0x292112106d6b5ad, 0x82213def7bde421, 0x5ad6b43def7bde11, 0x423def490890822b,
        0x22108417bdef7bc8, 0x4114ad6b5ad0f7bc, 0x90847bdef7bc8448, 0x404421082f7bdef7,
        0x2224208a48b5ad6b, 0xef2108f7bdef7844, 0xd6b5ad02105ef7bd, 0x8842105210452422,
        0x7bde4211ef7bdef0, 0x92112b5ad6b43def, 0xe1108420bdef0822, 0xd0f7bc8423def7bd,
        0xbc11490890ad6b5a, 0x7bc42088417bdef7, 0xf7bdef190847bdef, 0xfffc820fbc227bc8,
        0xffffffffffffffff, 0x9ef23def7bc6fff, 0xfffffffff1045ef1, 0xf1bfffffffffffff,
        0x227bc417bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc6ffffffff, 0x9041ffffe113de47,
        0xffffffffffffffff, 0x4f791ef7bdef1bff, 0xfffffe208bffff88, 0xbc6fffffffffffff,
        0xfffe20bde47bdef7, 0xfffffffffff8444f, 0xef7bdef1bfffffff, 0x3fffffff889ef23d,
        0xfffffffffffff208, 0x7bc8f7bdef7bc6ff, 0xffc4117ffffffe42, 0xef1bffffffffffff,
        0xfff905ef23def7bd, 0xffffffff0889ffff, 0x13def7bc6fffffff, 0xffffffffe2f791ef,
        0xfffffffffe4107ff, 0xde47bc4f7bdef1bf, 0x822fffffffffff93, 0x7bc6fffffffffff8,
        0xfffe4f791ef0bdef, 0xffffe1113fffffff, 0x44f7bdef1bffffff, 0xffffffffffbc8f78,
        0xffffffc820ffffff, 0xf23de213def7bc6f, 0xfffffffffffffffe, 0xdef1bfffffff1045,
        0xfffffbc8f7882f7b, 0xfc2227ffffffffff, 0x27bdef7bc6ffffff, 0xffffffffffe47bc2,
        0xfff9041fffffffff, 0x91ef109ef7bdef1b, 0xffffffffffffffff, 0xf7bc6fffe208bfff,
        0xfffffe47bc417bde, 0x44ffffffffffffff, 0x3def7bdef1bfff84, 0xffffffffffa3de11,
        0x2083ffffffffffff, 0x8f7884f7bdef7bc6, 0xfffffffffffffffe, 0xbdef184117ffffff,
        0xfffffa3de20bdef7, 0xffffffffffffffff, 0x889f]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3980000000000, 0x0, 0x0, 0x70c00000, 0x0, 0x0, 0xe06, 0x0, 0x1c0104000000000,
        0x0, 0x0, 0x3800030000, 0x0, 0x1800000000000000, 0x70000, 0x0, 0xe00000c000000000])⟩

/-- A part of `db7_29`. -/
def db7_29_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x267f))
      (.leaf 0x3cc4c6b)) (.fork (.fork (.leaf 0x20fb046c0f3) (.leaf 0x121a41e8e642464085))
      (.leaf 0x1fa7541d4d5))) (.fork (.fork (.fork (.leaf 0x493524b) (.leaf 0x160d))
      (.leaf 0x3cd4f2b)) (.fork (.fork (.leaf 0x289c9cd) (.leaf 0x107b))
      (.leaf 0x7a29e8079d8b84)))) (.fork (.fork (.fork (.fork (.leaf 0x341cd05) (.leaf 0x63ecd07))
      (.leaf 0x3864dc9)) (.fork (.fork (.leaf 0x233c8bb) (.leaf 0x84060ee53fd4e5422009b))
      (.leaf 0x64117b05970e64))) (.fork (.fork (.fork (.leaf 0x266e99b266a99a2666)
      (.leaf 0x21248468b94)) (.leaf 0x190944350ad)) (.fork (.leaf 0x2e84b0d) (.leaf 0x8ba)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x27309c6) (.leaf 0x151d)) (.leaf 0x16613444c9d))
      (.fork (.fork (.leaf 0x22fc86f) (.leaf 0x14e448e0084)) (.leaf 0x267b84ce0ff))) (.fork (.fork
      (.fork (.leaf 0x153454c953054b952c) (.leaf 0x1f8678c8cf5)) (.leaf 0x83fcf95)) (.fork (.fork
      (.leaf 0x7ea4a37) (.leaf 0xe65)) (.leaf 0x9cc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fb8fec3fa8fe8) (.leaf 0x13d3)) (.leaf 0x1bcb3a0ce15)) (.fork (.fork
      (.leaf 0x93fc91f) (.leaf 0xe28)) (.leaf 0x3410cfa33c09a8))) (.fork (.fork (.fork
      (.leaf 0x13c904c4091) (.leaf 0x1b99)) (.leaf 0x1e4d496d227)) (.fork (.leaf 0x52fcb3b)
      (.leaf 0xa9f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0xbb5))
      (.leaf 0x49acd1b)) (.fork (.fork (.leaf 0x2344851) (.leaf 0x20fb)) (.leaf 0x54e5523))) (.fork
      (.fork (.fork (.leaf 0x4ebd3a9) (.leaf 0x14e44e4123c)) (.leaf 0x542cf3b)) (.fork (.fork
      (.leaf 0x123929049d3) (.leaf 0x24fc)) (.leaf 0x10983270b4822800a3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x399ce65) (.leaf 0xe23)) (.leaf 0x485ce1f)) (.fork (.fork (.leaf 0x79a4929)
      (.leaf 0x1391)) (.leaf 0x4e413864df1084))) (.fork (.fork (.fork (.leaf 0x12050304085)
      (.leaf 0xcb)) (.leaf 0x5385239)) (.fork (.leaf 0x12332e2cb2b) (.leaf 0x2509))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2cd0b322cc0b2e) (.leaf 0xd13)) (.leaf 0x33eccf1)) (.fork
      (.fork (.leaf 0x1235) (.leaf 0x14e1)) (.leaf 0x539139048f0e40))) (.fork (.fork (.fork
      (.leaf 0x1fa27e81f9e7e71f9a) (.leaf 0x127449a89d2)) (.leaf 0x13ab440d081)) (.fork (.fork
      (.leaf 0x99fca9b) (.leaf 0x10f2)) (.leaf 0xf25)))) (.fork (.fork (.fork (.fork
      (.leaf 0x443510b) (.leaf 0x48bcf87)) (.leaf 0x26733a2ce63)) (.fork (.fork (.leaf 0x32bc9af)
      (.leaf 0xbb0)) (.leaf 0x6ef9bb46ea8a16))) (.fork (.fork (.fork (.leaf 0x1a57046c0c1)
      (.leaf 0x4814085)) (.leaf 0x21014ee538d)) (.fork (.leaf 0x2eccb9f) (.leaf 0xa9d))))))

/-- A part of `db7_29`. -/
def db7_29_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0xb49))
      (.leaf 0x344cc6b)) (.fork (.fork (.leaf 0xa3f) (.leaf 0x7ea54da4ee5265))
      (.leaf 0x2267547d4ed))) (.fork (.fork (.fork (.leaf 0x4de5377) (.leaf 0x1f9f))
      (.leaf 0x13e53fa4f2b)) (.fork (.fork (.leaf 0x2a4c9cd) (.leaf 0xfae)) (.leaf
      (words [0x5a4d413464cf0091, 0x13824de136e4d913, 0xed13aa4e813964e3, 0x64f713d24f213be4,
      0x13e]))))) (.fork (.fork (.fork (.fork (.leaf 0x38a4e27) (.leaf 0x2675))
      (.leaf 0x110f399cdc9)) (.fork (.fork (.leaf 0x1bb524748c3) (.leaf 0xf5))
      (.leaf 0x74a1bd46a00fe0))) (.fork (.fork (.fork (.leaf 0x2edc113) (.leaf 0x107a2ca8085))
      (.leaf 0x43dd0ed)) (.fork (.leaf 0x41e4b2b) (.leaf 0x698c91f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x28dca35) (.leaf 0xca7)) (.leaf 0x79acd29)) (.fork (.fork (.leaf 0x24ac86f)
      (.leaf 0x12383e140f3)) (.leaf 0x528134c47e08b3))) (.fork (.fork (.fork (.leaf 0x7415cff)
      (.leaf 0xd0433e8cf0)) (.leaf 0x488d075)) (.fork (.fork (.leaf 0x224d) (.leaf 0x8b1))
      (.leaf 0xb8f)))) (.fork (.fork (.fork (.fork (.leaf 0x422d089) (.leaf 0x99ace65))
      (.leaf 0x7e8ce35)) (.fork (.fork (.leaf 0x2c949d1) (.leaf 0x9e5)) (.leaf 0x83ba0e48368e3f)))
      (.fork (.fork (.fork (.leaf 0x151b04bc099) (.leaf 0x1fb3)) (.leaf 0x21014995239)) (.fork
      (.leaf 0x5474b3b) (.leaf 0xa45)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x23488d023388cc) (.leaf 0x14bf)) (.leaf 0x13e7)) (.fork (.fork (.leaf 0x2504851)
      (.leaf 0x24ff)) (.leaf 0x24fd7ea5fa3))) (.fork (.fork (.fork (.leaf 0x536d4d7)
      (.leaf 0x47e09d5)) (.leaf 0x3e44f7d)) (.fork (.fork (.leaf 0x18f7) (.leaf 0x1fa9))
      (.leaf 0x10f23e78cf62e880fd)))) (.fork (.fork (.fork (.fork (.leaf 0x3cecf35)
      (.leaf 0x4434e69)) (.leaf 0x4f4ce83)) (.fork (.fork (.leaf 0x20e5) (.leaf 0x9eb))
      (.leaf 0x83f1fa8795110c3444914))) (.fork (.fork (.fork (.leaf 0x12550444085) (.leaf 0x177f))
      (.leaf 0x47e51e7)) (.fork (.leaf 0x138b2e4cb2f) (.leaf 0xa2f))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3270c9a3260c96) (.leaf 0x1351)) (.leaf 0xe1d)) (.fork (.fork (.leaf 0x14e7)
      (.leaf 0x4e44f35)) (.leaf 0x54713c849d0e783490929))) (.fork (.fork (.fork
      (.leaf 0x210a84221068412102) (.leaf 0x1fb27ea0f872e28a36)) (.leaf 0x58ad095)) (.fork
      (.leaf 0xd0f) (.leaf 0xf8b)))) (.fork (.fork (.fork (.fork (.leaf 0x122848992244889220)
      (.leaf 0x792cfaf)) (.leaf 0x3cdcf23)) (.fork (.fork (.leaf 0x2a549af) (.leaf 0x18fb))
      (.leaf 0x89822568930f9d))) (.fork (.fork (.fork (.leaf 0x1e6704bc0df)
      (.leaf 0x539139148e0084)) (.leaf 0x1d0b545d4c7)) (.fork (.leaf 0x27bf) (.leaf 0x7a2ca31))))))

/-- A part of `db7_29`. -/
def db7_29_2 : Bank ℕ :=
  .fork db7_29_0 db7_29_1

/-- A part of `db7_29`. -/
def db7_29_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0xb0c))
      (.leaf 0x3dfcc6b)) (.fork (.fork (.leaf 0x84b) (.leaf 0x4e412383cec919))
      (.leaf 0x210154254e5))) (.fork (.fork (.fork (.leaf 0x12644989260497925c) (.leaf 0x1653))
      (.leaf 0x138b3e3cf2b)) (.fork (.fork (.leaf 0x441c9cd) (.leaf 0x1f87))
      (.leaf 0x84ca1288478b98)))) (.fork (.fork (.fork (.fork (.leaf 0x3720dc2) (.leaf 0x1fa5))
      (.leaf 0x43c4dc9)) (.fork (.fork (.leaf 0x1a8124f48bb) (.leaf 0xf84))
      (.leaf 0x73f9baa695910a))) (.fork (.fork (.fork (.leaf 0x246411d)
      (.leaf 0x13c84ef93aa4e813964e313824de13644d68091)) (.leaf 0x1ccf)) (.fork (.leaf 0x39f4b0d)
      (.leaf 0x59d48a1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27a89e827989e4)
      (.leaf 0x225b)) (.leaf 0x18fb341ccad)) (.fork (.fork (.leaf 0x3e7c86f) (.leaf 0x5391238))
      (.leaf 0x980238084))) (.fork (.fork (.fork (.leaf 0x5ed57b1) (.leaf 0x1fa8795110c))
      (.leaf 0x41fd075)) (.fork (.fork (.leaf 0x83f4a41) (.leaf 0x252d)) (.leaf 0x8bd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x41ed077) (.leaf 0x74a4e8d)) (.leaf 0x78f4e29)) (.fork (.fork
      (.leaf 0x266924c4913) (.leaf 0x1e33)) (.leaf 0x496925049189d6))) (.fork (.fork (.fork
      (.leaf 0x14df03cc099) (.leaf 0x126)) (.leaf 0x1fa94995233)) (.fork (.leaf 0x14eb2e7cb3b)
      (.leaf 0x10ab)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21b8868)
      (.leaf 0xe91)) (.leaf 0x4eacd07)) (.fork (.fork (.leaf 0x2eb4851) (.leaf 0x150f))
      (.leaf 0x8455e6d))) (.fork (.fork (.fork (.leaf 0x14c653114c253014be)
      (.leaf 0x54813cc49e0d28)) (.leaf 0x1761)) (.fork (.fork (.leaf 0x14e529049eb) (.leaf 0x1e4c))
      (.leaf 0xf8038b0b8428c00df)))) (.fork (.fork (.fork (.fork (.leaf 0x3a68e983a58e94)
      (.leaf 0x10f1)) (.leaf 0x1347)) (.fork (.fork (.leaf 0x7eb4919) (.leaf 0x14e4))
      (.leaf 0x8369f8678c8cf5))) (.fork (.fork (.fork (.leaf 0x122f03ac087) (.leaf 0xe2c28c00df))
      (.leaf 0x545d26f)) (.fork (.leaf 0x497cb25) (.leaf 0x9e1))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e88ba02e78b9c) (.leaf 0xfe5)) (.leaf 0x99d4d11)) (.fork (.fork
      (.leaf 0x4ec4913) (.leaf 0x14cd3cec0df)) (.leaf 0x53f13a84950d04))) (.fork (.fork (.fork
      (.leaf 0x7f6dfd9) (.leaf 0x1d187439d04)) (.leaf 0x54f508d)) (.fork (.leaf 0x2a6ca87)
      (.leaf 0x8b5)))) (.fork (.fork (.fork (.fork (.leaf 0x120047f91fc47e91f8) (.leaf 0x4de4f2d))
      (.leaf 0x4224f35)) (.fork (.fork (.leaf 0x34049af) (.leaf 0xd06))
      (.leaf 0x79a1e5e7950f7d2e00a2c))) (.fork (.fork (.fork (.leaf 0x1cff046c0d5)
      (.leaf 0x4e30f2a2cb89da)) (.leaf 0x22694f35397)) (.fork (.leaf 0x94a4bb1)
      (.leaf 0x53949eb))))))

/-- A part of `db7_29`. -/
def db7_29_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0xe21))
      (.leaf 0x3fbcc6b)) (.fork (.fork (.leaf 0x2ccc851) (.leaf 0x919)) (.leaf 0x548550d))) (.fork
      (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x108841f9074)) (.leaf 0x14df3e3cf35)) (.fork (.fork
      (.leaf 0x47b49d5) (.leaf 0x24fb)) (.leaf 0x107a3c98b2a2758085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3900e3e38f0e3a) (.leaf 0x108f)) (.leaf 0x11e5)) (.fork (.fork (.leaf 0x1d1924a48d3)
      (.leaf 0xf3b)) (.leaf 0x48e122e4891076))) (.fork (.fork (.fork (.leaf 0x3a6c14f)
      (.leaf 0xf3a27a8099)) (.leaf 0x99bd10f)) (.fork (.leaf 0x4824b2b) (.leaf 0x1e69))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a78a9c2a68a98) (.leaf 0xf7f)) (.leaf 0x83e4d11)) (.fork
      (.fork (.leaf 0x442c913) (.leaf 0x1237)) (.leaf 0x535938248b8e32))) (.fork (.fork (.fork
      (.leaf 0x1e4e7931e4a7921e46) (.leaf 0x18fe63d18ea)) (.leaf 0x125b440d07b)) (.fork (.fork
      (.leaf 0x24f9) (.leaf 0x139a)) (.leaf 0x92d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x43c90f043b90ec) (.leaf 0xf37)) (.leaf 0x211139e4e3d)) (.fork (.fork
      (.leaf 0x275c9af) (.leaf 0x4968bb7)) (.leaf 0x49d126a4980f232c989d2))) (.fork (.fork (.fork
      (.leaf 0x177f03ac0af) (.leaf 0x1bd5)) (.leaf 0x532d377)) (.fork (.leaf 0x1e4f2edcb81)
      (.leaf 0x1111)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24d893424c8930)
      (.leaf 0x14eb)) (.leaf 0x152d)) (.fork (.fork (.leaf 0x3cbc86f) (.leaf 0xfeb3e1c946))
      (.leaf 0x24f584060f5))) (.fork (.fork (.fork (.leaf 0x150254014fe53f14fa)
      (.leaf 0xe3a38c0e26)) (.leaf 0x3e3cf85)) (.fork (.fork (.leaf 0x793ca31) (.leaf 0x1228))
      (.leaf 0x111a39c8d1e2488125)))) (.fork (.fork (.fork (.fork (.leaf 0x3e50f923e40f8e)
      (.leaf 0xe8f)) (.leaf 0x5424e65)) (.fork (.fork (.leaf 0x8434929) (.leaf 0x99))
      (.leaf 0x84b1fd87a10944))) (.fork (.fork (.fork (.leaf 0x138303ac091) (.leaf 0x107))
      (.leaf 0x1a59499520b)) (.fork (.leaf 0x13af2edcb31) (.leaf 0xd0b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x33dccf1) (.leaf 0x5984c9d)) (.leaf 0x4214dc9)) (.fork (.fork
      (.leaf 0x5464929) (.leaf 0x54813aa4e312783cd4131)) (.leaf 0x54b13d84a1093f))) (.fork (.fork
      (.fork (.leaf 0x213284c212e84b212a) (.leaf 0x99e8fed)) (.leaf 0x165d4435095)) (.fork
      (.leaf 0x2d4cb0d) (.leaf 0x921)))) (.fork (.fork (.fork (.fork (.leaf 0x123c48e923848d9234)
      (.leaf 0x496d07b)) (.leaf 0x122f3e1cf23)) (.fork (.fork (.leaf 0x425c9cd) (.leaf 0x125a))
      (.leaf 0x14c0508138))) (.fork (.fork (.fork (.leaf 0x1fb3049c0eb) (.leaf 0x539138c48e0f87))
      (.leaf 0x1e5554254cd)) (.fork (.leaf 0xcab) (.leaf 0x2107))))))

/-- A part of `db7_29`. -/
def db7_29_5 : Bank ℕ :=
  .fork db7_29_3 db7_29_4

/-- A part of `db7_29`. -/
def db7_29_6 : Bank ℕ :=
  .fork db7_29_2 db7_29_5

/-- A part of `db7_29`. -/
def db7_29_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x2923))
      (.leaf 0x32c4c6b)) (.fork (.fork (.leaf 0x212505140f5) (.leaf 0x4e4138a4de507e))
      (.leaf 0x20f554054e5))) (.fork (.fork (.fork (.leaf 0x494524d) (.leaf 0x1635))
      (.leaf 0x13793df4f2d)) (.fork (.fork (.leaf 0x29149cd) (.leaf 0x20f7))
      (.leaf 0x84b21228460b92)))) (.fork (.fork (.fork (.fork (.leaf 0x3478d1c3468d18)
      (.leaf 0x643cd1b)) (.leaf 0x38dcdc9)) (.fork (.fork (.leaf 0x1a5d24648bb) (.leaf 0x3e1cf35))
      (.leaf 0x64397ba5998e6e))) (.fork (.fork (.fork (.leaf 0x26829a0267e99f267a)
      (.leaf 0x2ed8b982d70b2a)) (.leaf 0x1b85)) (.fork (.leaf 0x2ed4b0d) (.leaf 0x1271))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27809de27709da) (.leaf 0x1537)) (.leaf 0x18eb33dccad))
      (.fork (.fork (.leaf 0x3e0486f) (.leaf 0x152153940f3)) (.leaf 0x267b94b64fd))) (.fork (.fork
      (.fork (.leaf 0x163858d963458c9630) (.leaf 0x83d9fa27938d07)) (.leaf 0x844cf95)) (.fork
      (.fork (.leaf 0x1fdb2a6ca37) (.leaf 0x110e)) (.leaf 0xb33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x41dd075) (.leaf 0xe0b)) (.leaf 0x38f4e29)) (.fork (.fork (.leaf 0x2474913)
      (.leaf 0x14f5)) (.leaf 0x495124a49009d0))) (.fork (.fork (.fork (.leaf 0x14cd038409b)
      (.leaf 0xe68246011b)) (.leaf 0x48dd22d)) (.fork (.leaf 0x14d72e2cb3b) (.leaf 0x1097))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0xe7d)) (.leaf 0x4d44cad))
      (.fork (.fork (.leaf 0x2e3c851) (.leaf 0x91d)) (.leaf 0x1fa363fd8d3))) (.fork (.fork (.fork
      (.leaf 0x13b84ed93b44ec93b0) (.leaf 0x150a4ed92623998913)) (.leaf 0x547cf3b)) (.fork (.fork
      (.leaf 0x27949db) (.leaf 0x1e4f)) (.leaf 0xe183310a1c23200cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a18e843a08e80) (.leaf 0xe37)) (.leaf 0x4a44e95)) (.fork (.fork (.leaf 0x1f95)
      (.leaf 0xe3a)) (.leaf 0x53814d6533108a))) (.fork (.fork (.fork (.leaf 0x12190354085)
      (.leaf 0x1365)) (.leaf 0x540d25b)) (.fork (.leaf 0x12512ea4b2b) (.leaf 0x9ae))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2e60b962e50b92) (.leaf 0xd1d)) (.leaf 0x24f53444d05))
      (.fork (.fork (.leaf 0x49c4929) (.leaf 0x14fe4ea8d083418b2b)) (.leaf 0x53c939e4928cfa)))
      (.fork (.fork (.fork (.leaf 0x1fc07ef9fbc7ee9fb8) (.leaf 0x13c84ef8f2d2cc09dc))
      (.leaf 0x14ff440d08b)) (.fork (.fork (.leaf 0xa48ca9b) (.leaf 0x1081)) (.leaf 0xf39))))
      (.fork (.fork (.fork (.fork (.leaf 0x449511f) (.leaf 0x496cfb3)) (.leaf 0x3a5ce83)) (.fork
      (.fork (.leaf 0x28e49af) (.leaf 0xba7)) (.leaf 0x7449d0873f8a20))) (.fork (.fork (.fork
      (.leaf 0x1bb7049c0cd) (.leaf 0x7411a5c2880919)) (.leaf 0x21114f2538d)) (.fork
      (.leaf 0x2ec4ba7) (.leaf 0x48e49d3))))))

/-- A part of `db7_29`. -/
def db7_29_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0xe0d))
      (.leaf 0x349cc6b)) (.fork (.fork (.leaf 0x2a14931) (.leaf 0x48e4919)) (.leaf 0x53f54f3)))
      (.fork (.fork (.fork (.leaf 0x4e1d381) (.leaf 0x2527)) (.leaf 0x14d53e14f35)) (.fork (.fork
      (.leaf 0x279c9d3) (.leaf 0x1223)) (.leaf
      (words [0x2a535938248b80eb, 0x9b7a68998d25df96, 0xea1f9e7e51f8a733, 0xa7f41fc67ef1fb27,
      0x1fd]))))) (.fork (.fork (.fork (.fork (.leaf 0x38d8e3438c8e30) (.leaf 0xf22))
      (.leaf 0x3a3cdc9)) (.fork (.fork (.leaf 0x1d0124648d3) (.leaf 0xf2))
      (.leaf 0x38e8e303898dc2))) (.fork (.fork (.fork (.leaf 0x383c0c3) (.leaf 0x90))
      (.leaf 0x949d103)) (.fork (.leaf 0x2cecb27) (.leaf 0x6f048c5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a28a882a18a84) (.leaf 0xcac)) (.leaf 0x7efcd29)) (.fork (.fork (.leaf 0x8b9)
      (.leaf 0x5395238)) (.leaf 0x534137c48a0e2c))) (.fork (.fork (.fork (.leaf 0x743dd09)
      (.leaf 0x125a4941246)) (.leaf 0x124343cd07b)) (.fork (.fork (.leaf 0x2263) (.leaf 0x124d))
      (.leaf 0xbad)))) (.fork (.fork (.fork (.fork (.leaf 0x42890a0427909c) (.leaf 0x1094))
      (.leaf 0x83bce3b)) (.fork (.fork (.leaf 0xb9d) (.leaf 0x1079)) (.leaf 0x39d8e6c3988b06)))
      (.fork (.fork (.fork (.leaf 0x163303cc0a3) (.leaf 0x143)) (.leaf 0x21314a5523b)) (.fork
      (.leaf 0x54dcb3b) (.leaf 0x10fd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2488920247891c) (.leaf 0x535cb8b)) (.leaf 0x53f4d05)) (.fork (.fork (.leaf 0x869)
      (.leaf 0x1521541d2844988f3b39a0e64)) (.leaf 0x267b7f6dfab))) (.fork (.fork (.fork
      (.leaf 0x53954e1) (.leaf 0x17b05970e64)) (.leaf 0x7994f7d)) (.fork (.fork (.leaf 0x28d4a2b)
      (.leaf 0xe32)) (.leaf 0x11063ec8d0a2ed8111)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3e28f883e18f84) (.leaf 0xe85)) (.leaf 0x52e4e15)) (.fork (.fork (.leaf 0x83ec913)
      (.leaf 0xd09)) (.leaf 0x8469fc679c8932))) (.fork (.fork (.fork (.leaf 0x12910534085)
      (.leaf 0xf942e600f3)) (.leaf 0x18fd496d1ff)) (.fork (.leaf 0x13972e7cb31) (.leaf 0xa43)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x32c0cae32b0caa) (.leaf 0x14a1))
      (.leaf 0x3e3ce3b)) (.fork (.fork (.leaf 0x542c919) (.leaf 0x3cd4e3a38c00f3))
      (.leaf 0x15284f512803a10931))) (.fork (.fork (.fork (.leaf 0x211e847211a8462116)
      (.leaf 0x24fe93d0fb1)) (.leaf 0x164943e5095)) (.fork (.leaf 0x2cfcb0d) (.leaf 0xfa9))))
      (.fork (.fork (.fork (.fork (.leaf 0x48bd22d) (.leaf 0x7a1cfeb)) (.leaf 0x4844f23)) (.fork
      (.fork (.leaf 0x3cec9e9) (.leaf 0x1251)) (.leaf 0x291e9f2a6763f84a92))) (.fork (.fork (.fork
      (.leaf 0x1f8703f40eb) (.leaf 0x21003e5411b)) (.leaf 0x1e4953f54cb)) (.fork (.leaf 0x27cf)
      (.leaf 0x20f3))))))

/-- A part of `db7_29`. -/
def db7_29_9 : Bank ℕ :=
  .fork db7_29_7 db7_29_8

/-- A part of `db7_29`. -/
def db7_29_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0xb3f))
      (.leaf 0x3e4cc6b)) (.fork (.fork (.leaf 0x285c8c3) (.leaf 0x139048e0919))
      (.leaf 0x211d54a54e5))) (.fork (.fork (.fork (.leaf 0x127849d927449c9270) (.leaf 0x599d117))
      (.leaf 0x13973e6cf2d)) (.fork (.fork (.leaf 0x446c9cd) (.leaf 0x1074))
      (.leaf 0x2ed8bac2e88b982e38b842d70b522d20b3e2cd0b2a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3860e163850e12) (.leaf 0x93d4d05)) (.leaf 0x4414dc9)) (.fork (.fork
      (.leaf 0x6e3c8c5) (.leaf 0xf8f)) (.leaf 0x7411bb06971110))) (.fork (.fork (.fork
      (.leaf 0x2cac087) (.leaf 0x1fda7f41fc67ec9fa8634977e535938248b80eb)) (.leaf 0x799d11f))
      (.fork (.leaf 0x3a44b0d) (.leaf 0x1a27))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28c0a2e28b0a2a) (.leaf 0xf27)) (.leaf 0x190f346ccad)) (.fork (.fork
      (.leaf 0x245c86f) (.leaf 0x5480f3b)) (.leaf 0x9e627709d2))) (.fork (.fork (.fork
      (.leaf 0x6ec5bab) (.leaf 0x211e7f29e76)) (.leaf 0x11e94255077)) (.fork (.fork
      (.leaf 0x211f2a2ca41) (.leaf 0x1fdb)) (.leaf 0x8d1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x420507f) (.leaf 0x7f1ce33)) (.leaf 0x1e553994e29)) (.fork (.fork (.leaf 0x251c933)
      (.leaf 0x108a)) (.leaf 0x53f94f453a89e6))) (.fork (.fork (.fork (.leaf 0x14ff044c09b)
      (.leaf 0x17bb)) (.leaf 0x20ef496d239)) (.fork (.leaf 0x5414b3b) (.leaf 0xa27)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x22f88bc22e88b8) (.leaf 0x491cb2b))
      (.leaf 0x13cf)) (.fork (.fork (.leaf 0x24b4851) (.leaf 0x1e5f)) (.leaf 0x843dfbb))) (.fork
      (.fork (.fork (.leaf 0x53454cd) (.leaf 0x5488935)) (.leaf 0x634cf87)) (.fork (.fork
      (.leaf 0x546c9e5) (.leaf 0x122f)) (.leaf 0xf8438c0b8828d00eb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3cc0f2e3cb0f2a) (.leaf 0x1105)) (.leaf 0x4dbce1f)) (.fork (.fork (.leaf 0x7f1c933)
      (.leaf 0x1379)) (.leaf 0x20f67e89e4e4418d07))) (.fork (.fork (.fork (.leaf 0x123903d4087)
      (.leaf 0xea)) (.leaf 0x548d27d)) (.fork (.leaf 0x4a14b25) (.leaf 0xca5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ed8bb42ec8bb0) (.leaf 0x11fd)) (.leaf 0xdc3)) (.fork (.fork
      (.leaf 0x4edc919) (.leaf 0xf8f3e1cf2b)) (.leaf 0x54093ae4968d0a))) (.fork (.fork (.fork
      (.leaf 0x20f683d20f283c20ee) (.leaf 0x79b1e627960a30)) (.leaf 0x42a5095)) (.fork
      (.leaf 0xb39) (.leaf 0x8c9)))) (.fork (.fork (.fork (.fork (.leaf 0x12144849210483920c)
      (.leaf 0x1b71)) (.leaf 0xf7b)) (.fork (.fork (.leaf 0x34549af) (.leaf 0xfb3))
      (.leaf 0x7ef1fb27ea0f852e28a36))) (.fork (.fork (.fork (.leaf 0x1e4904440df)
      (.leaf 0x1fa9499523c41e89d3)) (.leaf 0x26734f653b7)) (.fork (.leaf 0x2671)
      (.leaf 0x6f7ca19))))))

/-- A part of `db7_29`. -/
def db7_29_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0xb9e))
      (.leaf 0x4934cfd)) (.fork (.fork (.leaf 0x22f4851) (.leaf 0x110b)) (.leaf 0x27cb54cd517)))
      (.fork (.fork (.fork (.leaf 0x4e4538d) (.leaf 0x14cc4de0e28)) (.leaf 0x14e93e64f35)) (.fork
      (.fork (.leaf 0x122928c49d3) (.leaf 0x1e4b)) (.leaf 0x107e3ca8b2e2768091)))) (.fork (.fork
      (.fork (.fork (.leaf 0x39a0e663990e62) (.leaf 0x10a3)) (.leaf 0x11fb)) (.fork (.fork
      (.leaf 0x7964919) (.leaf 0x1089)) (.leaf 0x4e293804dd907e))) (.fork (.fork (.fork
      (.leaf 0x3e540f5) (.leaf 0xad)) (.leaf 0x99e510f)) (.fork (.leaf 0x4874b2b)
      (.leaf 0x210d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ca8b282c98b24) (.leaf 0xf93))
      (.leaf 0x2117)) (.fork (.fork (.leaf 0x1221) (.leaf 0x9d3)) (.leaf 0x537938a48d8e3a))) (.fork
      (.fork (.fork (.leaf 0x798de5f) (.leaf 0xe7639b0e62)) (.leaf 0x4e35081)) (.fork (.fork
      (.leaf 0x94aca9b) (.leaf 0xcf7)) (.leaf 0x941)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44191044409100) (.leaf 0x1211)) (.leaf 0x21333a6ce3d)) (.fork (.fork
      (.leaf 0x326c9af) (.leaf 0x7e8cbb7)) (.leaf 0x4f213be4ed0f2d2cc09dc))) (.fork (.fork (.fork
      (.leaf 0x17a7044c0af) (.leaf 0x4a44085)) (.leaf 0x4e4537d)) (.fork (.leaf 0x1fa32edcb8b)
      (.leaf 0xa89)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c945)
      (.leaf 0x1505)) (.leaf 0x32b4c99)) (.fork (.fork (.leaf 0x22ac86f) (.leaf 0x123803d4084))
      (.leaf 0x8456101))) (.fork (.fork (.fork (.leaf 0x15165451512544150e) (.leaf 0x13904e1937c))
      (.leaf 0x7ee4f87)) (.fork (.fork (.leaf 0x1e812a44a31) (.leaf 0xb81))
      (.leaf 0xfe43a40a942500143)))) (.fork (.fork (.fork (.fork (.leaf 0x3e94fa3) (.leaf 0x1217))
      (.leaf 0x387ce0b)) (.fork (.fork (.leaf 0x8994929) (.leaf 0x9a)) (.leaf 0x84c9fde7a2894a)))
      (.fork (.fork (.fork (.leaf 0x13a10424091) (.leaf 0x13a1)) (.leaf 0x1bad4995215)) (.fork
      (.leaf 0x4f24b31) (.leaf 0xd1f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33f4cfb)
      (.leaf 0x63accf7)) (.leaf 0x4264dc9)) (.fork (.fork (.leaf 0x634c8b1)
      (.leaf 0x4ea907e3e1cf352cac9e4)) (.leaf 0x63c179c5920fa4))) (.fork (.fork (.fork
      (.leaf 0x24fc93ea4f893da4f4) (.leaf 0x548908d)) (.leaf 0x429d09d)) (.fork (.leaf 0x385cb0d)
      (.leaf 0x928)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5237) (.leaf 0x53fd08b))
      (.leaf 0x125b3eccf23)) (.fork (.fork (.leaf 0x42ac9cd) (.leaf 0xfc))
      (.leaf 0x12944a2928041dcb28))) (.fork (.fork (.fork (.leaf 0x1fdb053c0eb) (.leaf 0x5391390))
      (.leaf 0x1e77548d4cd)) (.fork (.leaf 0xe81) (.leaf 0x212f))))))

/-- A part of `db7_29`. -/
def db7_29_12 : Bank ℕ :=
  .fork db7_29_10 db7_29_11

/-- A part of `db7_29`. -/
def db7_29_13 : Bank ℕ :=
  .fork db7_29_9 db7_29_12

/-- A part of `db7_29`. -/
def db7_29_14 : Bank ℕ :=
  .fork db7_29_6 db7_29_13

/-- A part of `db7_29`. -/
def db7_29_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x27d3))
      (.leaf 0x329cc6b)) (.fork (.fork (.leaf 0x210f04bc0f3) (.leaf 0x4434e64))
      (.leaf 0x1fc154854d7))) (.fork (.fork (.fork (.leaf 0x494524b) (.leaf 0x162b))
      (.leaf 0x4d6cf2d)) (.fork (.fork (.leaf 0x28ec9cd) (.leaf 0x1503))
      (.leaf 0x7f69fd07f18b8a)))) (.fork (.fork (.fork (.fork (.leaf 0x3450d123440d0e)
      (.leaf 0x1905)) (.leaf 0x388cdc9)) (.fork (.fork (.leaf 0x689c8bb) (.leaf 0xf873cd4b2b))
      (.leaf 0x64217b45980e68))) (.fork (.fork (.fork (.leaf 0x267899da67499ca670)
      (.leaf 0x99e910f)) (.leaf 0x1b7b)) (.fork (.leaf 0x2eacb0d) (.leaf 0x1203))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27589d427489d0) (.leaf 0x1531)) (.leaf 0x17b13444ca3)) (.fork
      (.fork (.leaf 0x232486f) (.leaf 0x48e0084)) (.leaf 0x843e105))) (.fork (.fork (.fork
      (.leaf 0x153e54f153a54e1536) (.leaf 0x1f9078f0cff)) (.leaf 0x8424f95)) (.fork (.fork
      (.leaf 0x7eeca35) (.leaf 0x110d)) (.leaf 0xb29)))) (.fork (.fork (.fork (.fork
      (.leaf 0x41e907841d9074) (.leaf 0x14c3)) (.leaf 0x1d293a34e1f)) (.fork (.fork
      (.leaf 0x9424929) (.leaf 0x14d7)) (.leaf 0x3eb0fa23e60868))) (.fork (.fork (.fork
      (.leaf 0x14c10354099) (.leaf 0xfb22ed8111)) (.leaf 0x1e554995229)) (.fork
      (.leaf 0x14cd2e04b3b) (.leaf 0x420c9df)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x510142) (.leaf 0xe73)) (.leaf 0x127b)) (.fork (.fork (.leaf 0x2e14851)
      (.leaf 0x24f7)) (.leaf 0x210b599d639))) (.fork (.fork (.fork (.leaf 0x4ebd3ab)
      (.leaf 0x15024eb925a)) (.leaf 0x5454f3b)) (.fork (.fork (.leaf 0x49cc9d1) (.leaf 0x1e49))
      (.leaf 0x10a23298b5222a80ad)))) (.fork (.fork (.fork (.fork (.leaf 0x39bce6d) (.leaf 0xe1e))
      (.leaf 0x48b4e31)) (.fork (.fork (.leaf 0x1f8b) (.leaf 0x14d5)) (.leaf 0x53794d45329088)))
      (.fork (.fork (.fork (.leaf 0x120d0334085) (.leaf 0xcc)) (.leaf 0x539523d)) (.fork
      (.leaf 0x12472e7cb2b) (.leaf 0x915))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf8b3c2ce8b38) (.leaf 0xd10)) (.leaf 0x341ccf3)) (.fork (.fork (.leaf 0x498c919)
      (.leaf 0x548d4cd28c409b)) (.leaf 0x53b939a4918cf6))) (.fork (.fork (.fork
      (.leaf 0x1fac7ea9fa87e99fa4) (.leaf 0x49e126e4990b2a)) (.leaf 0x14ef43cd08b)) (.fork (.fork
      (.leaf 0x9f4ca9b) (.leaf 0x138d)) (.leaf 0xf2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x445d115) (.leaf 0x48f4f95)) (.leaf 0x26833a6ce65)) (.fork (.fork (.leaf 0x28bc9af)
      (.leaf 0xd05)) (.leaf 0x6f01bb66eb0a18))) (.fork (.fork (.fork (.leaf 0x1b9904240cd)
      (.leaf 0x7404919)) (.leaf 0x21014edd38f)) (.fork (.leaf 0x896cb9f) (.leaf 0xa9a))))))

/-- A part of `db7_29`. -/
def db7_29_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0xb53))
      (.leaf 0x3474c6b)) (.fork (.fork (.leaf 0x927) (.leaf 0x150748e4919)) (.leaf 0x2267547d4ef)))
      (.fork (.fork (.fork (.leaf 0x4df5379) (.leaf 0x10ef)) (.leaf 0x14d13df4f3b)) (.fork (.fork
      (.leaf 0x2a749cd) (.leaf 0xcf5)) (.leaf
      (words [0xc52e136448400cd, 0x1b7a6dc18b45d816, 0xeb1ba26e61b8e6e1, 0xe6f51bca6f01bb66,
      0x1bd]))))) (.fork (.fork (.fork (.fork (.leaf 0x38b4e27) (.leaf 0xdc8)) (.leaf 0x3a14dc9))
      (.fork (.fork (.leaf 0x1bc124a48c5) (.leaf 0x20ff)) (.leaf 0xf203a00de))) (.fork (.fork
      (.fork (.leaf 0x34a4131) (.leaf 0x8f)) (.leaf 0x440d0ef)) (.fork (.leaf 0x2cbcb25)
      (.leaf 0x6a0493d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2910a422900a3e)
      (.leaf 0xcb1)) (.leaf 0x7e94d11)) (.fork (.fork (.leaf 0xfdb24cc86f) (.leaf 0x48e00f3))
      (.leaf 0x53313784890e28))) (.fork (.fork (.fork (.leaf 0x7415d01) (.leaf 0xfac3e88f98))
      (.leaf 0x48e5077)) (.fork (.fork (.leaf 0x2257) (.leaf 0x18ff)) (.leaf 0xba3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x42610964251092) (.leaf 0xe97)) (.leaf 0x1fc73a0ce33)) (.fork
      (.fork (.leaf 0x2cbc9db) (.leaf 0xb2a)) (.leaf 0x12e049011a))) (.fork (.fork (.fork
      (.leaf 0x152304e409b) (.leaf 0x112434a012f)) (.leaf 0x211149d5239)) (.fork (.leaf 0x54c4b3b)
      (.leaf 0xa40)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24609162450912)
      (.leaf 0x5334b81)) (.leaf 0x5284cad)) (.fork (.fork (.leaf 0x399c919)
      (.leaf 0x1e5554254e54228b982e48934)) (.leaf 0x252f7f6dfa3))) (.fork (.fork (.fork
      (.leaf 0x53954df) (.leaf 0x18fa5e98fae)) (.leaf 0x1e4b3ebcf7d)) (.fork (.fork
      (.leaf 0x1bdf2a6ca19) (.leaf 0x1227)) (.leaf 0x10fc3ea0d002eb0107)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3e00f7e3df0f7a) (.leaf 0x443ce67)) (.leaf 0x4face9b)) (.fork (.fork
      (.leaf 0x20f1) (.leaf 0xb99)) (.leaf 0x8401fac79611103444918))) (.fork (.fork (.fork
      (.leaf 0x125f046c085) (.leaf 0x3e10e302e20a34)) (.leaf 0x18f54935201)) (.fork
      (.leaf 0x13912e64b31) (.leaf 0xa39))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3298ca43288ca0) (.leaf 0x13b5)) (.leaf 0x3e14e31)) (.fork (.fork (.leaf 0x14fb)
      (.leaf 0x83bd4fe4ea8b2b)) (.leaf 0x54813cc49e0e7c34a0929))) (.fork (.fork (.fork
      (.leaf 0x2114844a110843a10c) (.leaf 0x8980f9d)) (.leaf 0x58d5095)) (.fork (.leaf 0x2cd4b0d)
      (.leaf 0xf9f)))) (.fork (.fork (.fork (.fork (.leaf 0x123248c122e48b122a) (.leaf 0x1e65))
      (.leaf 0x481cf23)) (.fork (.fork (.leaf 0x2a7c9af) (.leaf 0xcf3)) (.leaf 0x94224fe93d0fb1)))
      (.fork (.fork (.fork (.leaf 0x1e8505340df) (.leaf 0x53913912464084)) (.leaf 0x53954d1))
      (.fork (.leaf 0x27c9) (.leaf 0x7f6ca37))))))

/-- A part of `db7_29`. -/
def db7_29_17 : Bank ℕ :=
  .fork db7_29_15 db7_29_16

/-- A part of `db7_29`. -/
def db7_29_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0xb35))
      (.leaf 0x3e24c6b)) (.fork (.fork (.leaf 0x9c7) (.leaf 0x10773ce8919)) (.leaf 0x211154854e5)))
      (.fork (.fork (.fork (.leaf 0x4995263) (.leaf 0x597510d)) (.leaf 0x13913e54f2d)) (.fork
      (.fork (.leaf 0x44449cd) (.leaf 0x1241)) (.leaf 0x99ea670999910f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3838e0c3828e08) (.leaf 0x20f9)) (.leaf 0x43ecdc9)) (.fork (.fork
      (.leaf 0x23348c3) (.leaf 0xe31)) (.leaf 0x7401bac696110c))) (.fork (.fork (.fork
      (.leaf 0x2a2c13b) (.leaf 0x1bde6f51bca6f01bb66eb1b986e394b84d900cd)) (.leaf 0x7465125))
      (.fork (.leaf 0x3a1cb0d) (.leaf 0x8cf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x279c9e5) (.leaf 0xc6a)) (.leaf 0x19053444cad)) (.fork (.fork (.leaf 0x3ea486f)
      (.leaf 0x546c099)) (.leaf 0x27909da27409a8))) (.fork (.fork (.fork
      (.leaf 0x18fe63f18fa63e18f6) (.leaf 0x8401fac7960918)) (.leaf 0x422d077)) (.fork (.fork
      (.leaf 0x841ca41) (.leaf 0x252e)) (.leaf 0x8c7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4211082420107e) (.leaf 0x79dce2d)) (.leaf 0x7934e2d)) (.fork (.fork
      (.leaf 0x267324ec913) (.leaf 0x1e3d)) (.leaf 0x4ea93a04e589dc))) (.fork (.fork (.fork
      (.leaf 0x14f5042409b) (.leaf 0x13bf)) (.leaf 0x1fc149dd231)) (.fork (.leaf 0x15032edcb3b)
      (.leaf 0xa1d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae)
      (.leaf 0xb27)) (.leaf 0x4ed4d11)) (.fork (.fork (.leaf 0x248c851) (.leaf 0x1a63))
      (.leaf 0x24fd7955e4f))) (.fork (.fork (.fork (.leaf 0x53354cb) (.leaf 0x54a13d44a00931))
      (.leaf 0x18b5)) (.fork (.fork (.leaf 0x54249e7) (.leaf 0xe35)) (.leaf 0xf8a38d8b8e28e80e9))))
      (.fork (.fork (.fork (.fork (.leaf 0x3c98f243c88f20) (.leaf 0x10fb)) (.leaf 0x134d)) (.fork
      (.fork (.leaf 0x7ef4929) (.leaf 0x20ef)) (.leaf 0x8391f9078f0cff))) (.fork (.fork (.fork
      (.leaf 0x123703cc085) (.leaf 0xe9)) (.leaf 0x5485279)) (.fork (.leaf 0x49e4b2b)
      (.leaf 0xc9b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2eb0baa2ea0ba6) (.leaf 0xfef))
      (.leaf 0x348cd19)) (.fork (.fork (.leaf 0x4ec4919) (.leaf 0x38a40f2))
      (.leaf 0x53f93aa4958d06))) (.fork (.fork (.fork (.leaf 0x7f7dfdb) (.leaf 0x1e5e7950b80))
      (.leaf 0x54fd08d)) (.fork (.leaf 0xb07) (.leaf 0x8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x120a48212064811202) (.leaf 0x5344f3b)) (.leaf 0x1093)) (.fork (.fork
      (.leaf 0x342c9af) (.leaf 0xba8)) (.leaf 0x79b1e627960f7d2e10a30))) (.fork (.fork (.fork
      (.leaf 0x1d0b049c0d7) (.leaf 0x54854cd48f110c2e009d32464084)) (.leaf 0x266d4f553b7)) (.fork
      (.leaf 0x2667) (.leaf 0x1631))))))

/-- A part of `db7_29`. -/
def db7_29_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0xba1))
      (.leaf 0x47f4cad)) (.fork (.fork (.leaf 0x2cf4851) (.leaf 0x912)) (.leaf 0x267354bd507)))
      (.fork (.fork (.fork (.leaf 0x4e4538b) (.leaf 0x47e08b3)) (.leaf 0x14e13e54f3b)) (.fork
      (.fork (.leaf 0x47e49d1) (.leaf 0x24f5)) (.leaf 0x10843cc0b34278008f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x38f4e3b) (.leaf 0x1099)) (.leaf 0x11ef)) (.fork (.fork (.leaf 0x1e47)
      (.leaf 0xf34)) (.leaf 0x48f123248a107a))) (.fork (.fork (.fork (.leaf 0x3cec09b)
      (.leaf 0xc9c22800a3)) (.leaf 0x99dd10f)) (.fork (.leaf 0x484cb2b) (.leaf 0x1fbd))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2c30b06) (.leaf 0xf89)) (.leaf 0x844cd29)) (.fork (.fork
      (.leaf 0x480c8bb) (.leaf 0x123d)) (.leaf 0x536938648c8e36))) (.fork (.fork (.fork
      (.leaf 0x7965e55) (.leaf 0x83b8e3f)) (.leaf 0x126b445d077)) (.fork (.fork (.leaf 0x2503)
      (.leaf 0x1397)) (.leaf 0x937)))) (.fork (.fork (.fork (.fork (.leaf 0x43f10fa43e10f6)
      (.leaf 0x1207)) (.leaf 0x211b3a0ce3d)) (.fork (.fork (.leaf 0x27849af) (.leaf 0x14fd4e68cfd))
      (.leaf 0x49e126e4990f232ca89d6))) (.fork (.fork (.fork (.leaf 0x179d04240af) (.leaf 0x1fd1))
      (.leaf 0x541d3b3)) (.fork (.leaf 0x2e4cb89) (.leaf 0x111b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0x540cbb7)) (.leaf 0x3284c97)) (.fork (.fork
      (.leaf 0x3ce486f) (.leaf 0x13e24edcfe93cace65)) (.leaf 0x24fb84060f5))) (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0x123848b9076)) (.leaf 0x1f9d3eb4f85)) (.fork (.fork
      (.leaf 0x1e732a2ca31) (.leaf 0x1fc7)) (.leaf 0x112439f0d2824b012f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3e78f9c3e68f98) (.leaf 0xe99)) (.leaf 0x5984e69)) (.fork (.fork
      (.leaf 0x8464931) (.leaf 0x14cd)) (.leaf 0x84b9fda7a18946))) (.fork (.fork (.fork
      (.leaf 0x138d03d4091) (.leaf 0x108)) (.leaf 0x486520f)) (.fork (.leaf 0x4eccb2f)
      (.leaf 0xd15))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3400cfe33f0cfa)
      (.leaf 0x5ec4ca3)) (.leaf 0x423cdc9)) (.fork (.fork (.leaf 0x167524a48a1)
      (.leaf 0x4ea938c3e1cf352cac9e4)) (.leaf 0x47e11ee47909d5))) (.fork (.fork (.fork
      (.leaf 0x2268899a264898a260) (.leaf 0x4a5128a4a01077)) (.leaf 0x1667445d095)) (.fork
      (.leaf 0x3834b0d) (.leaf 0x92b)))) (.fork (.fork (.fork (.fork (.leaf 0x48e5237)
      (.leaf 0x4ead081)) (.leaf 0x123d3e54f23)) (.fork (.fork (.leaf 0x42849cd) (.leaf 0x112))
      (.leaf 0x12904a1927c41dcb24))) (.fork (.fork (.fork (.leaf 0x1fd105140eb)
      (.leaf 0x14e44e44919)) (.leaf 0x1e6d54854cd)) (.fork (.leaf 0x39dcd23) (.leaf 0x847ca8b))))))

/-- A part of `db7_29`. -/
def db7_29_20 : Bank ℕ :=
  .fork db7_29_18 db7_29_19

/-- A part of `db7_29`. -/
def db7_29_21 : Bank ℕ :=
  .fork db7_29_17 db7_29_20

/-- A part of `db7_29`. -/
def db7_29_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0xa87))
      (.leaf 0x3314c6b)) (.fork (.fork (.leaf 0x212d05340f3) (.leaf 0x47a09d5))
      (.leaf 0x20f753fd4e5))) (.fork (.fork (.fork (.leaf 0x496d255) (.leaf 0x59250f9))
      (.leaf 0x13813e14f2b)) (.fork (.fork (.leaf 0x43f49cd) (.leaf 0x17a7))
      (.leaf 0x84ba1248468b94)))) (.fork (.fork (.fork (.fork (.leaf 0x34a0d263490d22)
      (.leaf 0x7414ccf)) (.leaf 0x3904dc9)) (.fork (.fork (.leaf 0x1a63247c8bb) (.leaf 0xf87))
      (.leaf 0xd403280c0))) (.fork (.fork (.fork (.leaf 0x234c0d7) (.leaf 0x3f68fb23e50f3a))
      (.leaf 0x6e8d103)) (.fork (.leaf 0x39ccb0d) (.leaf 0x1519))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x27749db) (.leaf 0xbb3)) (.leaf 0x18f133f4cad)) (.fork (.fork
      (.leaf 0x3e2c86f) (.leaf 0x15215395238)) (.leaf 0x99ee669))) (.fork (.fork (.fork
      (.leaf 0x59ad667) (.leaf 0x83b8d09)) (.leaf 0x212d3fa4f8f)) (.fork (.fork (.leaf 0x83cca41)
      (.leaf 0x267a)) (.leaf 0xb3d)))) (.fork (.fork (.fork (.fork (.leaf 0x41ed075)
      (.leaf 0x6f2ce15)) (.leaf 0x78cce29)) (.fork (.fork (.leaf 0x24a4915) (.leaf 0x14ff))
      (.leaf 0x495924c49089d2))) (.fork (.fork (.fork (.leaf 0x14d703ac09b) (.leaf 0x125))
      (.leaf 0x1fa3496d22f)) (.fork (.leaf 0x14e52e64b3b) (.leaf 0x10a1)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x214084a) (.leaf 0xe87)) (.leaf 0x4e6ccf7)) (.fork (.fork
      (.leaf 0x2e8c851) (.leaf 0x91e)) (.leaf 0x744dbbf))) (.fork (.fork (.fork
      (.leaf 0x13ea4fa13e64f913e2) (.leaf 0x13c849d0e78)) (.leaf 0x15353f84f3b)) (.fork (.fork
      (.leaf 0x138d29049dd) (.leaf 0x1fa2)) (.leaf 0xe223338a2623480d5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a40e8e3a30e8a) (.leaf 0xe41)) (.leaf 0x133d)) (.fork (.fork (.leaf 0x1f9b)
      (.leaf 0xf2c)) (.leaf 0x53914da534108e))) (.fork (.fork (.fork (.leaf 0x1223037c085)
      (.leaf 0xcce23480d5)) (.leaf 0x5435265)) (.fork (.leaf 0x12572edcb2b) (.leaf 0x9d7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e54b93) (.leaf 0xd27)) (.leaf 0x3494d11)) (.fork
      (.fork (.leaf 0x1389) (.leaf 0x539522e3cd40f2)) (.leaf 0x53d13a04930cfc))) (.fork (.fork
      (.fork (.leaf 0x7f2dfc7) (.leaf 0x167459a9660)) (.leaf 0x548d089)) (.fork (.fork
      (.leaf 0x2a3ca85) (.leaf 0x0)) (.leaf 0x8ab)))) (.fork (.fork (.fork (.fork
      (.leaf 0x11ec47a91e847991e4) (.leaf 0x125d)) (.leaf 0x41fcf2b)) (.fork (.fork
      (.leaf 0x290c9af) (.leaf 0x2529)) (.leaf 0x7461d0e7410a26))) (.fork (.fork (.fork
      (.leaf 0x1bd505140cd) (.leaf 0x497c11b)) (.leaf 0x22614f35397)) (.fork (.leaf 0x93d4bb7)
      (.leaf 0x4e349dd))))))

/-- A part of `db7_29`. -/
def db7_29_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0xe17))
      (.leaf 0x3f94c6b)) (.fork (.fork (.leaf 0x2ca4851) (.leaf 0x2464085)) (.leaf 0x5445507)))
      (.fork (.fork (.fork (.leaf 0x13904e3938c4e29388) (.leaf 0x9e427689d0))
      (.leaf 0x14db3e1cf3b)) (.fork (.fork (.leaf 0x47ac9d5) (.leaf 0x1501)) (.leaf
      (words [0x6654493be49a8127, 0x9bb6698990e5ee96, 0x96a1067ec9e5e742, 0x29f227be940a3ae8,
      0x27d]))))) (.fork (.fork (.fork (.fork (.leaf 0x38cce31) (.leaf 0x1085)) (.leaf 0x3a64dc9))
      (.fork (.fork (.leaf 0x1d0f247c8d3) (.leaf 0x2100)) (.leaf 0x48d922c4889074))) (.fork (.fork
      (.fork (.leaf 0x39a411d) (.leaf 0x41f8f2a2cb89da)) (.leaf 0x99b510f)) (.fork
      (.leaf 0x11f92d74b25) (.leaf 0x74648d3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a50a922a40a8e) (.leaf 0xcc5)) (.leaf 0x83bcd07)) (.fork (.fork (.leaf 0x1101)
      (.leaf 0x1238)) (.leaf 0x535138048b0e30))) (.fork (.fork (.fork (.leaf 0x743dd0b)
      (.leaf 0x14fe53d09e6)) (.leaf 0x125143e507b)) (.fork (.fork (.leaf 0x23af) (.leaf 0xcfc))
      (.leaf 0x923)))) (.fork (.fork (.fork (.fork (.leaf 0x42b10aa42a10a6) (.leaf 0xf7c))
      (.leaf 0x210139a4e3d)) (.fork (.fork (.leaf 0xa99) (.leaf 0x1247)) (.leaf 0x447911444289c6)))
      (.fork (.fork (.fork (.leaf 0x1667049c0a5) (.leaf 0x144)) (.leaf 0x266d4a05265)) (.fork
      (.leaf 0x2e54b81) (.leaf 0x1107)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24b092a24a0926) (.leaf 0x5394b99)) (.leaf 0x546cd23)) (.fork (.fork
      (.leaf 0x3c9486f) (.leaf 0x99a910f)) (.leaf 0x267b7f6dfad))) (.fork (.fork (.fork
      (.leaf 0x14ee53b14ea53a14e6) (.leaf 0x1d046ec1a5c)) (.leaf 0x1e873facf7d)) (.fork (.fork
      (.leaf 0x2904a2d) (.leaf 0xcff)) (.leaf 0x111039a0d14246011b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3e1cf85) (.leaf 0xe82)) (.leaf 0x530ce1f)) (.fork (.fork (.leaf 0x840c91f)
      (.leaf 0x14ca)) (.leaf 0x8479fca79d8936))) (.fork (.fork (.fork (.leaf 0x13650334091)
      (.leaf 0x10f233d80fd)) (.leaf 0x487d20b)) (.fork (.leaf 0x139f2e9cb2f) (.leaf 0xd01)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x33d8cf433c8cf0) (.leaf 0xc99)) (.leaf 0x3fa4e95))
      (.fork (.fork (.leaf 0x543c91f) (.leaf 0x4ea938c3ca8b2e)) (.leaf 0x54893ce49e8935))) (.fork
      (.fork (.fork (.leaf 0x84a6123) (.leaf 0xa47a7ca99d8fe1)) (.leaf 0x1653440d095)) (.fork
      (.leaf 0x2d24b0d) (.leaf 0x917)))) (.fork (.fork (.fork (.fork (.leaf 0x48cd22f)
      (.leaf 0x47a5077)) (.leaf 0x12253df4f23)) (.fork (.fork (.leaf 0x1083277c9cd) (.leaf 0x111))
      (.leaf 0xa48a7ce99e8fed))) (.fork (.fork (.fork (.leaf 0x1fa904740eb)
      (.leaf 0x539138a48e4919)) (.leaf 0x1e4b53fd4cd)) (.fork (.leaf 0xc65) (.leaf 0x20fd))))))

/-- A part of `db7_29`. -/
def db7_29_24 : Bank ℕ :=
  .fork db7_29_22 db7_29_23

/-- A part of `db7_29`. -/
def db7_29_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0xb3a))
      (.leaf 0xfb3341cc6b)) (.fork (.fork (.leaf 0x28848cd) (.leaf 0x83bd2392cac0f5))
      (.leaf 0x213354ed4e5))) (.fork (.fork (.fork (.leaf 0x4a2d287) (.leaf 0x1ba3))
      (.leaf 0x13ab3ebcf2d)) (.fork (.fork (.leaf 0x2a249cd) (.leaf 0x20f4))
      (.leaf 0x3fb8fe43f68fb23ea0f9e3e50f8a3e00f3a3cc0f26)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3888e203878e1c) (.leaf 0xd25)) (.leaf 0x110d39a4dc9)) (.fork (.fork
      (.leaf 0x1bb124648c5) (.leaf 0xf94)) (.leaf 0x7429bb66989116))) (.fork (.fork (.fork
      (.leaf 0x2e640f5) (.leaf 0x1fb27979d0a6ed9a6264397ba59993be49a8127)) (.leaf 0x7e7d103))
      (.fork (.leaf 0x3e54b97) (.leaf 0x6974919))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x28e8a3828d8a34) (.leaf 0xf31)) (.leaf 0x1d053444ccf)) (.fork (.fork
      (.leaf 0x248486f) (.leaf 0x14fe536d3ab48bcf853cb4d08)) (.leaf 0x422107e41d0dc2))) (.fork
      (.fork (.fork (.leaf 0x6ec5bad) (.leaf 0x1fda7a18946)) (.leaf 0x486d077)) (.fork (.fork
      (.leaf 0x212f2a6ca41) (.leaf 0x18d2)) (.leaf 0xb85)))) (.fork (.fork (.fork (.fork
      (.leaf 0x423908c4229088) (.leaf 0x846ce3d)) (.leaf 0x1e773a0ce2d)) (.fork (.fork
      (.leaf 0x9a9) (.leaf 0x9e6)) (.leaf 0x63f98f463a88b4))) (.fork (.fork (.fork
      (.leaf 0x1507046c099) (.leaf 0x1bb7)) (.leaf 0x20f7496d239)) (.fork (.leaf 0x544cb3b)
      (.leaf 0xa3b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23208c623108c2)
      (.leaf 0x4e5cb31)) (.leaf 0x13dd)) (.fork (.fork (.leaf 0x24dc851) (.leaf 0x2103))
      (.leaf 0x7e8df91))) (.fork (.fork (.fork (.leaf 0x536d4d5) (.leaf 0x13d84a1093f))
      (.leaf 0x6dc4f7d)) (.fork (.fork (.leaf 0x58c4a41) (.leaf 0x1f91))
      (.leaf 0xf943900b9829100f3)))) (.fork (.fork (.fork (.fork (.leaf 0x3ce8f383cd8f34)
      (.leaf 0x1102)) (.leaf 0x4ee4e69)) (.fork (.fork (.leaf 0x20db) (.leaf 0x14df))
      (.leaf 0x83b9f9a7918d09))) (.fork (.fork (.fork (.leaf 0x124103f4085) (.leaf 0x1383))
      (.leaf 0x548d281)) (.fork (.leaf 0x4a44b25) (.leaf 0xcaf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31a8c64) (.leaf 0x1261)) (.leaf 0xf21)) (.fork (.fork (.leaf 0x53148d3)
      (.leaf 0x3e1c0f2)) (.leaf 0x54293b64988e663448913))) (.fork (.fork (.fork
      (.leaf 0x210083fa0fc83ea0f8) (.leaf 0x1fb27ea0f852e28a36)) (.leaf 0x5835095)) (.fork
      (.leaf 0x3414bb1) (.leaf 0xf81)))) (.fork (.fork (.fork (.fork (.leaf 0x121e487121a4861216)
      (.leaf 0xf91)) (.leaf 0x43b4f99)) (.fork (.fork (.leaf 0x347c9af) (.leaf 0x13ab))
      (.leaf 0x7ef1fb27ea0f872e28a36))) (.fork (.fork (.fork (.leaf 0x1e5504740e1)
      (.leaf 0x138c41d0f35)) (.leaf 0x26814fa53b7)) (.fork (.leaf 0x267d) (.leaf 0xa2d))))))

/-- A part of `db7_29`. -/
def db7_29_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0xbab))
      (.leaf 0x4984d11)) (.fork (.fork (.leaf 0x231c851) (.leaf 0x13b1)) (.leaf 0x291f54cd521)))
      (.fork (.fork (.fork (.leaf 0x4e6d397) (.leaf 0x14da4e19232)) (.leaf 0x14fd3eb4f35)) (.fork
      (.fork (.leaf 0x122d28d49d1) (.leaf 0x14fc)) (.leaf 0x108e3ce8b3e27a8099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x39a4e63) (.leaf 0xe19)) (.leaf 0x4814e09)) (.fork (.fork
      (.leaf 0x797c91f) (.leaf 0xf2b)) (.leaf 0x4e313824de1080))) (.fork (.fork (.fork
      (.leaf 0x41ec087) (.leaf 0xae)) (.leaf 0x99ed10d)) (.fork (.leaf 0x12292e04b2b)
      (.leaf 0x2265))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cacb25) (.leaf 0x3eccd07))
      (.leaf 0x212b)) (.fork (.fork (.leaf 0x122b) (.leaf 0x1077)) (.leaf 0x538138c48e0e3c)))
      (.fork (.fork (.fork (.leaf 0x1e6c79a9e687999e64) (.leaf 0x111e445110a))
      (.leaf 0x139b43cd081)) (.fork (.fork (.leaf 0x99bca8b) (.leaf 0x9dc)) (.leaf 0x86e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x444110e443110a) (.leaf 0x1225)) (.leaf 0x266b3a0ce65)) (.fork
      (.fork (.leaf 0x32949af) (.leaf 0xbb7)) (.leaf 0x59d166a5980b48))) (.fork (.fork (.fork
      (.leaf 0x17bb049c0af) (.leaf 0x1291)) (.leaf 0x1fa94ee5387)) (.fork (.leaf 0x8444b95)
      (.leaf 0xa93)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89a8)
      (.leaf 0x1513)) (.leaf 0x58dcc9d)) (.fork (.fork (.leaf 0x22d486f) (.leaf 0x843952153940f3))
      (.leaf 0x267b84b60ff))) (.fork (.fork (.fork (.leaf 0x1520547951c5469518)
      (.leaf 0x14e453694d0)) (.leaf 0x1fdb3facf87)) (.fork (.fork (.leaf 0x1e8b2a6ca31)
      (.leaf 0x1e54)) (.leaf 0x850)))) (.fork (.fork (.fork (.fork (.leaf 0x3ec8fb03eb8fac)
      (.leaf 0x136f)) (.leaf 0x1bab398ce13)) (.fork (.fork (.leaf 0x93dc913) (.leaf 0x84))
      (.leaf 0x11004180fc))) (.fork (.fork (.fork (.leaf 0x13bf049c091) (.leaf 0x179d))
      (.leaf 0x1d05499521b)) (.fork (.leaf 0x4f8cb31) (.leaf 0xa95))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3428d083418d04) (.leaf 0x63c4cfd)) (.leaf 0x428cdc9)) (.fork (.fork
      (.leaf 0x63e48af) (.leaf 0x14fe41f8f873cd4b2b)) (.leaf 0x63e97a65948fae))) (.fork (.fork
      (.fork (.leaf 0x252e94b252a94a2526) (.leaf 0x1e8a7a01e76)) (.leaf 0x17b1443509f)) (.fork
      (.leaf 0x3884b0d) (.leaf 0x3f6c933)))) (.fork (.fork (.fork (.fork (.leaf 0x48f5239)
      (.leaf 0x10a9)) (.leaf 0x4974f23)) (.fork (.fork (.leaf 0x28749cd) (.leaf 0x1255))
      (.leaf 0x54d952c548908d))) (.fork (.fork (.fork (.leaf 0x20ef04440f5) (.leaf 0x5390919))
      (.leaf 0x1fa154054db)) (.fork (.leaf 0x3c9cc6b) (.leaf 0x252b))))))

/-- A part of `db7_29`. -/
def db7_29_27 : Bank ℕ :=
  .fork db7_29_25 db7_29_26

/-- A part of `db7_29`. -/
def db7_29_28 : Bank ℕ :=
  .fork db7_29_24 db7_29_27

/-- A part of `db7_29`. -/
def db7_29_29 : Bank ℕ :=
  .fork db7_29_21 db7_29_28

/-- A part of `db7_29`. -/
def db7_29_30 : Bank ℕ :=
  .fork db7_29_14 db7_29_29

/-- The clauses of the refutation of the board 7_29. -/
def db7_29 : Bank ℕ :=
  db7_29_30

end RACatalog.S4N0.RA2963
