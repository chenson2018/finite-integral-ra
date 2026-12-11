/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_10 of $2963_{3013}$

The board of the chart 10 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_10.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_10. -/
def board6_10 : Board :=
  ⟨32,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0x84420828318c6318, 0x7bdef7bdeb5ad6b5,
        0xf7bdef7bdef7bdef, 0xeb5ad6b588410448, 0xdef7bdef7bdef7bd, 0x88208888f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0xeb5ad6b584111088, 0xdef7bdef7bdef7bd,
        0x82221048f7bdef7b, 0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0x844912106d6b5ad0,
        0x4420bdef7bdef210, 0xad6b5ad01109ef78, 0x790847bde4224208, 0x21042213def7bdef,
        0xe9224114ad6b5ad0, 0xdef7908423def7bd, 0x2d6b5ad0f7bc420b, 0x7bdef08841483292,
        0xf7bdef7908423def, 0xe1064844ad6b5ad0, 0xdef78442084427bd, 0x2d6b5ad0f7bc8423,
        0x7884110820885242, 0x4211ef7bdef7bdef, 0x11789ef23def7bc6, 0xfffffffffffff904,
        0x3def7bc6ffffffff, 0xfffff88222789ef2, 0xffffffffffffffff, 0x42785ef23def7bc6,
        0xfffffffffffff844, 0xbdef7bc6ffffffff, 0xfc820ffff113de47, 0xffffffffffffffff,
        0xf213de47bdef7bc6, 0xfffffffffc4117ff, 0xbdef7bc6ffffffff, 0xfc2227fff20bde47,
        0xffffffffffffffff, 0xff0bc8f7bdef7bc6, 0xffffc84107ffffff, 0xbdef7bc6ffffffff,
        0x8bffffffff13c8f7, 0xffffffffffffc820, 0xff13c8f7bdef7bc6, 0xffffc41113ffffff,
        0xbdef7bc6ffffffff, 0x13ffffffff0bc8f7, 0xffffffffffffc222, 0xff791ef0bdef7bc6,
        0x84107fffffffffff, 0x3def7bc6fffffffc, 0xffffffffff791ef1, 0xfffffffc8208bfff,
        0xff791ef13def7bc6, 0x41113fffffffffff, 0xbdef7bc6fffffffc, 0xffffffffff791ef0,
        0xfffffffc22213fff, 0xff23c227bdef7bc6, 0xffffffffffffffff, 0xbdef7bc6fffe4107,
        0xffffffffff23c427, 0xfffe208bffffffff, 0xff23c417bdef7bc6, 0xffffffffffffffff,
        0x3def7bc6fffe1113, 0xfffffffff47bde11, 0x2083ffffffffffff, 0xf47bde213def7bc6,
        0xffffffffffffffff, 0xbdef7bc61045ffff, 0xfffffffff47bde20, 0x889ffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x7a0000000000, 0x0, 0x0, 0x38c00, 0x0, 0x3c040000000000, 0x0, 0x0, 0x3c00040, 0x0,
        0x1c00018000000000, 0x0, 0x0, 0xe00000c0])⟩

/-- A part of `db6_10`. -/
def db6_10_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f007a) (.leaf 0xc492fcc9552514833))
      (.leaf 0x4514ecd)) (.fork (.leaf 0x1647221c82d) (.leaf 0x86da1ac8688ecb))) (.fork (.fork
      (.fork (.leaf 0x1dea77a1de67791de2) (.leaf 0x122d)) (.leaf 0x4a6d291)) (.fork
      (.leaf 0x167d2cfcab1) (.leaf 0x90f52bb04ec08f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b34ec9) (.leaf 0x48c103036f8cfd2274894)) (.leaf 0x243b40ed01d)) (.fork
      (.leaf 0x150f) (.leaf 0x22e7))) (.fork (.fork (.leaf 0x1f3b04ec0f5) (.leaf 0x4ab916e40b8c6e))
      (.fork (.leaf 0x31e4c6f) (.leaf 0x8942248890))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a28a882a18a84) (.leaf 0x123031b8a85227481f)) (.leaf 0x4a85021)) (.fork
      (.leaf 0x401493b) (.leaf 0x3e5881d))) (.fork (.fork (.leaf 0x101d047407d) (.leaf 0x86fe1ad))
      (.fork (.leaf 0x4a94c65) (.leaf 0xec736f8daf36a888d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45fd179) (.leaf 0xc51)) (.leaf 0x21a745ad145)) (.fork (.leaf 0xfad2ab4a7b)
      (.leaf 0x90f643590aca80))) (.fork (.fork (.leaf 0x406489d) (.leaf 0x45791544528d052a20948))
      (.fork (.leaf 0x12af36bcd0f) (.leaf 0x40aca81)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x223088a2220886) (.leaf 0x599952636a8c652a1409b)) (.leaf 0x3b6ced1)) (.fork
      (.leaf 0x90c489d) (.leaf 0x36b8c6e2cb8131))) (.fork (.fork (.fork (.leaf 0x20cc0af)
      (.leaf 0x22fc)) (.leaf 0x22ed59bd657)) (.fork (.leaf 0x3b6cc5b)
      (.leaf 0x5980c492fccaae2ab00ad)))) (.fork (.fork (.fork (.fork (.leaf 0x40ed039)
      (.leaf 0x89d20b808f)) (.leaf 0x152b459d0e1)) (.fork (.leaf 0x2a04a63)
      (.leaf 0x3afcea52a04091))) (.fork (.fork (.leaf 0x34247ed) (.leaf 0x593150c4f30ecc)) (.fork
      (.leaf 0x4564d05) (.leaf 0x4af92bc4ae92b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x33fccfd) (.leaf 0x12b048c0db0369c89d)) (.leaf 0x167f40fcfaf)) (.fork
      (.leaf 0x45ec947) (.leaf 0x90fa43490a8edb))) (.fork (.fork (.leaf 0x12b904e408f)
      (.leaf 0x122843a0fa82fa0823)) (.fork (.leaf 0x72d4c73)
      (.leaf 0x242386cd2be4ac101a405100d3448cfd318493e04ec07b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4fc53ef) (.leaf 0x1167)) (.leaf 0x13ff4af521d)) (.fork (.leaf 0x12232a8ca8f)
      (.leaf 0x243d4ac4ed0253c11b))) (.fork (.fork (.leaf 0x48ac82f) (.leaf 0x243c8bf21bc36ecb3c))
      (.fork (.leaf 0x8ba4dab) (.leaf 0x3168c503118a5c))))))

/-- A part of `db6_10`. -/
def db6_10_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138)
      (.leaf 0x24304a8517040c101f31bcc5b2a44a7b)) (.leaf 0x5434ecd)) (.fork (.leaf 0x816489d)
      (.leaf 0x3400a80250007b))) (.fork (.fork (.fork (.leaf 0x8bd62f3) (.leaf 0x12bf))
      (.leaf 0x4aed2a7)) (.fork (.leaf 0x342cbad) (.leaf 0xd13254094e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x10024000ffe3ff0ffa) (.leaf 0xdbf2cfc89d)) (.leaf 0x4a95165)) (.fork
      (.leaf 0x270c9af) (.leaf 0x318011b))) (.fork (.fork (.leaf 0x9bd)
      (.leaf 0xfb23ea0f9e340093d)) (.fork (.leaf 0x1027369ccfd) (.leaf 0xc7c31e8c78))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f78bdc2f68bd8) (.leaf 0x13b)) (.leaf 0x15154054fa7))
      (.fork (.leaf 0x43ac945) (.leaf 0xc5a3140c46297091c))) (.fork (.fork (.leaf 0x117104c4087)
      (.leaf 0x90f6423)) (.fork (.leaf 0x151b316cbe3)
      (.leaf 0x59e166654e0dbe36f0db820c883020a0826207881c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a7d29b) (.leaf 0x150d)) (.leaf 0x242b45ad15d)) (.fork (.leaf 0x103b2cfca81)
      (.leaf 0x90f52be4ae129e4a68eda31e0139046c07b))) (.fork (.fork (.leaf 0x453c891)
      (.leaf 0x59716525920aae)) (.fork (.leaf 0x1cbb36ecd61) (.leaf 0x48710dc3e70819)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2524945)
      (.leaf 0x121e45750e13b70c6e2a04952222082c20887e6046c0ad)) (.leaf 0x4565019)) (.fork
      (.leaf 0x31d4923) (.leaf 0xd0b))) (.fork (.fork (.leaf 0x36d4131) (.leaf 0x8bb61ad)) (.fork
      (.leaf 0x453cc51) (.leaf 0x311c88d)))) (.fork (.fork (.fork (.fork (.leaf 0x453514b)
      (.leaf 0x36f894625107e7)) (.leaf 0x166145750f3)) (.fork (.leaf 0x2aa4a77)
      (.leaf 0x90f64358bf92bb36eca80251013b))) (.fork (.fork (.leaf 0x3e5c819)
      (.leaf 0x3ff0ff23fa0fde)) (.fork (.leaf 0x48acd13) (.leaf 0x457411d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36acda7) (.leaf 0x123040e4dbf2ce489d)) (.leaf 0x21bf40ed00d)) (.fork
      (.leaf 0x4a14955) (.leaf 0xc7f))) (.fork (.fork (.leaf 0x1527049c0a5)
      (.leaf 0x4a3114c4030ecc3130887)) (.fork (.leaf 0x316cc51) (.leaf 0xdbb2ce494825107e7))))
      (.fork (.fork (.fork (.fork (.leaf 0x16565951652594164e) (.leaf 0x1657))
      (.leaf 0x16754ac5233)) (.fork (.leaf 0x4f84a9f) (.leaf 0x90f52b14a8529e3b4408f))) (.fork
      (.fork (.leaf 0x208c819) (.leaf 0x4ae92b04a98950)) (.fork (.leaf 0x36fcdab)
      (.leaf 0xbe22a88822))))))

/-- A part of `db6_10`. -/
def db6_10_2 : Bank ℕ :=
  .fork db6_10_0 db6_10_1

/-- A part of `db6_10`. -/
def db6_10_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf
      (words [0x7b253c8902068131, 0x8daa3454d0533f4a, 0xc101536f0db836b, 0xa45990f140fd0384,
      0x59e13f045f917]))) (.leaf 0x49fcebf)) (.fork (.leaf 0x59c482f)
      (.leaf 0x243c90ca4283b6c89e))) (.fork (.fork (.fork (.leaf 0x21be86f21ba86e21b6)
      (.leaf 0x81a)) (.leaf 0x24294aad29f)) (.fork (.leaf 0x8bfcb3f)
      (.leaf 0x4f810dc4078ede344cd08251489d20a081e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b7cedd) (.leaf 0x12302ce489d)) (.leaf 0x4a1d147)) (.fork (.leaf 0x1677)
      (.leaf 0xa9e2078099))) (.fork (.fork (.leaf 0x243104c411d) (.leaf 0x20c882820787ec)) (.fork
      (.leaf 0x4014cfd) (.leaf 0xab02ab8aac))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a94aa3) (.leaf 0x12302fb4a852274139)) (.leaf 0x3eb4f97)) (.fork (.leaf 0x40ec93d)
      (.leaf 0x3ec8fa83e7893b))) (.fork (.fork (.leaf 0x112b03ac087) (.leaf 0x8bbe2e5)) (.fork
      (.leaf 0x13eb31acbdb) (.leaf 0x59992bb4aa917e45990f140c10263eb4c6a2fcc944)))) (.fork (.fork
      (.fork (.fork (.leaf 0x48cd22d) (.leaf 0x151d)) (.leaf 0x21bd45fd14b)) (.fork
      (.leaf 0x4064a81) (.leaf 0x90f643590acc60))) (.fork (.fork (.leaf 0x4384825)
      (.leaf 0x4a812964a30d0f2a50954)) (.fork (.leaf 0x4fc4db1) (.leaf 0x4f74c5d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x227c89d) (.leaf 0x40eca81)) (.leaf 0x4374f97))
      (.fork (.leaf 0x2f9c923) (.leaf 0x2a7c81b))) (.fork (.fork (.leaf 0x2cfc13b)
      (.leaf 0x59ed667)) (.fork (.leaf 0x409cc67) (.leaf 0x311c89d225488d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x43a50e7) (.leaf 0x48c50ec3eb0bec)) (.leaf 0x165345450eb)) (.fork
      (.leaf 0xc6b2c9ca63) (.leaf 0x4038ede3b44eca22787e7))) (.fork (.fork (.leaf 0x22547ed)
      (.leaf 0x59995264f98da6)) (.fork (.leaf 0x117b36ecd07) (.leaf 0x242a90a2422))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3454d13) (.leaf 0x3b40db931e4b382228888))
      (.leaf 0x207f40fcfff)) (.fork (.leaf 0x48ac955) (.leaf 0xbf1))) (.fork (.fork
      (.leaf 0x13e50494099) (.leaf 0x48a90ea3ea8831)) (.fork (.leaf 0x81dcc7b)
      (.leaf 0xdbb36bcdaa3184b39252489d028807b)))) (.fork (.fork (.fork (.fork (.leaf 0x548551b)
      (.leaf 0x117f)) (.leaf 0x15394ae5223)) (.fork (.leaf 0x12a72c9ca91)
      (.leaf 0x164c4a6d29448a92284880ed23180950227408f))) (.fork (.fork (.leaf 0x4a54895)
      (.leaf 0x36f8db436a87ec)) (.fork (.leaf 0x90a4dab) (.leaf 0x90a22e886a0da7))))))

/-- A part of `db6_10`. -/
def db6_10_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2094823) (.leaf 0x12923140895))
      (.leaf 0x20533b4cebf)) (.fork (.leaf 0x86b488b) (.leaf 0xea03580ae026800df))) (.fork (.fork
      (.fork (.leaf 0x90d642f) (.leaf 0x1516)) (.leaf 0x546d511)) (.fork (.leaf 0x317cbad)
      (.leaf 0x103136c4131)))) (.fork (.fork (.fork (.fork (.leaf 0x407d01d)
      (.leaf 0x48b0d152510823207881a)) (.leaf 0x43cd0e1)) (.fork (.leaf 0x21b1)
      (.leaf 0x24358bce1af40c4db1))) (.fork (.fork (.leaf 0xaaf20cc7d9)
      (.leaf 0x122c4889218343894f)) (.fork (.leaf 0x43b4d05) (.leaf 0x40d103240c102e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x319cc65) (.leaf 0x4ac116636b8da72cb889d))
      (.leaf 0x1653403cfb1)) (.fork (.leaf 0x4514945) (.leaf 0x90d22f486d0daf))) (.fork (.fork
      (.leaf 0x127503d4091) (.leaf 0x3448d0833f87e7)) (.fork (.leaf 0x165d3184bf3)
      (.leaf 0x3b30c60224008f)))) (.fork (.fork (.fork (.fork (.leaf 0x4ac52af) (.leaf 0x2a00944))
      (.leaf 0x243d45f515f)) (.fork (.leaf 0x453ca85) (.leaf 0x48b408f))) (.fork (.fork
      (.leaf 0x1177) (.leaf 0x24328bca1b236bcb32)) (.fork (.leaf 0x86ccdb3) (.leaf 0x2b0098))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0x166054212922f94aac2274099)) (.leaf 0x48ccfb3)) (.fork (.leaf 0x254493d)
      (.leaf 0xc5f))) (.fork (.fork (.leaf 0xfaf02bc07d) (.leaf 0x90d61ad)) (.fork
      (.leaf 0x48acbf3) (.leaf 0x12b036c8dae2cb8131)))) (.fork (.fork (.fork (.fork
      (.leaf 0x116a45a11664591162) (.leaf 0xc61)) (.leaf 0x207f45fd13f)) (.fork (.leaf 0x2a14a7b)
      (.leaf 0x2550950253808f))) (.fork (.fork (.leaf 0x4014887) (.leaf 0x3168c503118bad297091c))
      (.fork (.leaf 0x4a64d11) (.leaf 0x547411d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36fcdb9) (.leaf 0x12303b40dbe3180a912274891)) (.leaf 0x22f940fd00f)) (.fork
      (.leaf 0x4a64955) (.leaf 0xaa9))) (.fork (.fork (.leaf 0x166504940ad)
      (.leaf 0x4a6915a4068eda316889d)) (.fork (.leaf 0x24233194c61) (.leaf 0x1513)))) (.fork (.fork
      (.fork (.fork (.leaf 0x599d665) (.leaf 0x165b)) (.leaf 0x21a74a9d289)) (.fork
      (.leaf 0x15272c9caa5) (.leaf 0x243d224411a))) (.fork (.fork (.leaf 0x4fc481b)
      (.leaf 0x1cbe72d1caa3a7c9a4)) (.fork (.leaf 0x401cec7)
      (.leaf 0x243d48cd16636a8da631c089d))))))

/-- A part of `db6_10`. -/
def db6_10_5 : Bank ℕ :=
  .fork db6_10_3 db6_10_4

/-- A part of `db6_10`. -/
def db6_10_6 : Bank ℕ :=
  .fork db6_10_2 db6_10_5

/-- A part of `db6_10`. -/
def db6_10_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2)
      (.leaf 0x16605930c5c2f8ca84255089d)) (.leaf 0x1217)) (.fork (.leaf 0x165d227482f)
      (.leaf 0x22fc8bca2e83b4c894))) (.fork (.fork (.fork (.leaf 0x207e81f207a81e2076)
      (.leaf 0x1232)) (.leaf 0x22fd4ae528f)) (.fork (.leaf 0x86e4b39)
      (.leaf 0x116045791583410a84)))) (.fork (.fork (.fork (.fork (.leaf 0x3b54ed1)
      (.leaf 0x24238bf10313b40dbe36ec7e6)) (.leaf 0x40fd02b)) (.fork (.leaf 0x1645) (.leaf 0x85)))
      (.fork (.fork (.leaf 0x21af04bc107) (.leaf 0x4af917e40f8c7e)) (.fork (.leaf 0x3e94cfd)
      (.leaf 0xa8029f0a7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a6ca99)
      (.leaf 0x48c0c6e2a1489d)) (.leaf 0x4afd03f)) (.fork (.leaf 0x406c93b)
      (.leaf 0x128a452900a3b28887))) (.fork (.fork (.leaf 0x103904e407b) (.leaf 0x90ce2ed)) (.fork
      (.leaf 0x13d3314cbdb) (.leaf 0x122d3448d10)))) (.fork (.fork (.fork (.fork
      (.leaf 0x122848992244889220) (.leaf 0xc52)) (.leaf 0x21bf45e5145)) (.fork (.leaf 0x4014a81)
      (.leaf 0x90f643590ad27e3184091))) (.fork (.fork (.leaf 0x1037)
      (.leaf 0x45811564530d072a2894a)) (.fork (.leaf 0x12bb36ecd11) (.leaf 0x549caa5)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x22588942248890) (.leaf 0x2fb0aa22a1482f1fb4099))
      (.leaf 0x8bf4ed5)) (.fork (.leaf 0xb25) (.leaf 0xa89))) (.fork (.fork (.leaf 0x26bc0eb)
      (.leaf 0x2423599d661)) (.fork (.leaf 0x404cc53) (.leaf 0x4030a7b24f888d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43750d9) (.leaf 0x2fb0aac227408f)) (.leaf 0x164945150ed)) (.fork
      (.leaf 0xbed2ab4a5d) (.leaf 0x127e44fc951251c091))) (.fork (.fork (.leaf 0x20b47e7)
      (.leaf 0x596951a4f68eda)) (.fork (.leaf 0x1167369cd07) (.leaf 0x598165e597165a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3450d123440d0e) (.leaf 0x48c0db0369c89d))
      (.leaf 0x1f2d40c4ff3)) (.fork (.leaf 0x4884955) (.leaf 0x941))) (.fork (.fork
      (.leaf 0x13c7041c099) (.leaf 0x123043c0fb02fc082d)) (.fork (.leaf 0x813cc53)
      (.leaf 0x90f24238bf61bf86f0dbb)))) (.fork (.fork (.fork (.fork (.leaf 0x150c54295085419504)
      (.leaf 0x1019)) (.leaf 0x150b4a35227)) (.fork (.leaf 0x4a1ca8f) (.leaf 0x243d4ac411b)))
      (.fork (.fork (.leaf 0x4a1488d) (.leaf 0x31e0c6e319091c)) (.fork (.leaf 0x8bf4dbf)
      (.leaf 0x45811564530d07))))))

/-- A part of `db6_10`. -/
def db6_10_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x207881c2068818)
      (.leaf 0xc492f8ca84255089d)) (.leaf 0x3ad4ea1)) (.fork (.leaf 0x2274889)
      (.leaf 0x2f78a9e2078099))) (.fork (.fork (.fork (.leaf 0x8bfe2fd) (.leaf 0x10e2))
      (.leaf 0x4f6d3d1)) (.fork (.leaf 0x35b4bad) (.leaf 0x16744ac12a648cd1664098bf32540832))))
      (.fork (.fork (.fork (.fork (.leaf 0x4055013) (.leaf 0x12313454a8f)) (.leaf 0x43850df))
      (.fork (.leaf 0x81c49bf) (.leaf 0x243f))) (.fork (.fork (.leaf 0x2a4c7d9)
      (.leaf 0x10f243a10de3428945)) (.fork (.leaf 0x103d36fccff) (.leaf 0xede3b70eda))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3130c4a3120c46) (.leaf 0x130)) (.leaf 0x16514044fad))
      (.fork (.leaf 0x11252694947) (.leaf 0x129e4a5128a343c952))) (.fork (.fork
      (.leaf 0x1223028c08f) (.leaf 0x253894424e891c)) (.fork (.leaf 0x153b31ecbe5)
      (.leaf 0x13f52ce483220907ed04940a5)))) (.fork (.fork (.fork (.fork (.leaf 0x4a9d2a5)
      (.leaf 0x5974832)) (.leaf 0x243945ed159)) (.fork (.leaf 0x10ed2ab4a85)
      (.leaf 0x54c1526544950831ecbe222740a5))) (.fork (.fork (.leaf 0x457c89f)
      (.leaf 0x24288ba21a8369cb28)) (.fork (.leaf 0x86a4da9) (.leaf 0x48c10f03ec082f)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x255494f) (.leaf 0x48c0c6e2fb0a85227482f))
      (.leaf 0x4874f97)) (.fork (.leaf 0x344c953) (.leaf 0xd6d))) (.fork (.fork
      (.leaf 0xf97026c07b) (.leaf 0x908e1a5)) (.fork (.leaf 0x45acc6b)
      (.leaf 0x12863b18c602a00950223408f)))) (.fork (.fork (.fork (.fork (.leaf 0x457515b)
      (.leaf 0x22747ed)) (.leaf 0x1cab459d125)) (.fork (.leaf 0x3b84a77) (.leaf 0x90f64354ac0db9)))
      (.fork (.fork (.leaf 0x3e9c827) (.leaf 0x207a7ce9dfa72e8c7b)) (.fork (.leaf 0x4a3cd0f)
      (.leaf 0x488408f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36ccdaf)
      (.leaf 0x59e166436bcda63180b38222008f)) (.leaf 0x22ed40c500f)) (.fork (.leaf 0x4a3c955)
      (.leaf 0xbef))) (.fork (.fork (.leaf 0x164904240af) (.leaf 0x4a591564058ed63158891)) (.fork
      (.leaf 0x22f931e4c51) (.leaf 0x36ec94625107e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1660597965c5969658) (.leaf 0x122b)) (.leaf 0x4a7d285)) (.fork (.leaf 0x13f52cc4a9f)
      (.leaf 0x90c411d))) (.fork (.fork (.leaf 0x13cd223481b) (.leaf 0x4ff93f44fa881e)) (.fork
      (.leaf 0xfab) (.leaf 0xc612f88825))))))

/-- A part of `db6_10`. -/
def db6_10_9 : Bank ℕ :=
  .fork db6_10_7 db6_10_8

/-- A part of `db6_10`. -/
def db6_10_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110)
      (.leaf 0x599d6614fc13d24f2117a456d0ec3b68d052fb0aa22a44a87255093e2274832)) (.leaf 0x4a4ced3))
      (.fork (.leaf 0x1cad) (.leaf 0x243e90d242a3b748a0))) (.fork (.fork (.fork (.leaf 0x8ba62e5)
      (.leaf 0xf9d)) (.leaf 0x243d4af529f)) (.fork (.leaf 0x2cecb27)
      (.leaf 0x90f5223486c82620880a5)))) (.fork (.fork (.fork (.fork (.leaf 0xfb23ec0fae3eb0faa)
      (.leaf 0x86fd23136a8a8f)) (.leaf 0x4a3d157)) (.fork (.leaf 0x270c9a5) (.leaf 0x111))) (.fork
      (.fork (.leaf 0x4ec127) (.leaf 0xfb03e98f9c33f893b)) (.fork (.leaf 0x405ccff)
      (.leaf 0x2fc8bec))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cd0b322cc0b2e)
      (.leaf 0x48c0a852274139)) (.leaf 0x13dd4064f9f)) (.fork (.leaf 0x4384945)
      (.leaf 0x43c90e84378947))) (.fork (.fork (.leaf 0x1153044c087) (.leaf 0x8bfe2ed)) (.fork
      (.leaf 0x1507311cbe3) (.leaf 0x11783eb4fa43420a8004ec08f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a35287) (.leaf 0x243d)) (.leaf 0x22fd45f5155)) (.fork (.leaf 0x102f2cbca7b)
      (.leaf 0x90f643536ec11a))) (.fork (.fork (.leaf 0x113b) (.leaf 0x54695105418aa2)) (.fork
      (.leaf 0x54ecdbb) (.leaf 0x4fecc7b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24fc93b) (.leaf 0x13e048c122c2fb0be32a1495224f889d20bc7e7)) (.leaf 0x451500b))
      (.fork (.leaf 0x26dc923) (.leaf 0xb2b))) (.fork (.fork (.leaf 0x3454091)
      (.leaf 0x242b81ae05d)) (.fork (.leaf 0x4384be3) (.leaf 0xecd311c89d2234833)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4495121) (.leaf 0xbec227482e)) (.leaf 0x166145650ed)) (.fork
      (.leaf 0x33fca81) (.leaf 0x113e2684947))) (.fork (.fork (.leaf 0x36e47e7)
      (.leaf 0x59e15384fe0db8)) (.fork (.leaf 0x4884d13) (.leaf 0x403c07b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36a8da83698da4) (.leaf 0x4ae4db93448d10)) (.leaf 0x21b340cd00d))
      (.fork (.leaf 0x126b26ac951) (.leaf 0x9c1))) (.fork (.fork (.leaf 0x2b40a3)
      (.leaf 0x49d11343fd0eb4)) (.fork (.leaf 0x21ab31acc49) (.leaf 0x3448d1034147e7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x153e54f153a54e1536) (.leaf 0x81f)) (.leaf 0x16574a4d233))
      (.fork (.leaf 0x12bf2cfca91) (.leaf 0xf97254094e))) (.fork (.fork (.leaf 0x4a8489f)
      (.leaf 0x45e116e4590944)) (.fork (.leaf 0x90f4dbd) (.leaf 0x103e40d102a))))))

/-- A part of `db6_10`. -/
def db6_10_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20bc82d) (.leaf 0x2fc8a5d227482d))
      (.leaf 0x86ccecd)) (.fork (.leaf 0x86dc88d) (.leaf 0x3b40c502240113))) (.fork (.fork (.fork
      (.leaf 0x90f6439) (.leaf 0xdbf)) (.leaf 0x242b549d521)) (.fork (.leaf 0xdbf31ecbad)
      (.leaf 0x90f62ed59e166448cd031318489d221c826208881e1f980a5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x103440c903040b902c) (.leaf 0x90e13f831e4be3227482d)) (.leaf 0x151d45850e1)) (.fork
      (.leaf 0x22fb) (.leaf 0xa7b253813b))) (.fork (.fork (.leaf 0x2cd47d9)
      (.leaf 0x123248a121e3450951)) (.fork (.leaf 0x452cd09) (.leaf 0x4559154454114e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31c4c6f) (.leaf 0x4ac0dbf369ca87297489e))
      (.leaf 0x16614074fb3)) (.fork (.leaf 0x4564947) (.leaf 0x21b686b0ecb))) (.fork (.fork
      (.leaf 0x1299047408f) (.leaf 0x121c4370f9c2f7081b)) (.fork (.leaf 0x166f31bcbed)
      (.leaf 0x24383b44dbb2ce0a5d222811b)))) (.fork (.fork (.fork (.fork (.leaf 0x4afd2bb)
      (.leaf 0x10eb)) (.leaf 0x488d219)) (.fork (.leaf 0x11792ce4a85) (.leaf 0x22f93b40c79)))
      (.fork (.fork (.leaf 0x489c827) (.leaf 0x90b22ec86b0db3)) (.fork (.leaf 0x86f4dbd)
      (.leaf 0x16524f48ed2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71)
      (.leaf 0x4a3c894)) (.leaf 0x4a3d015)) (.fork (.leaf 0x3ea493f) (.leaf 0x36fcc7b))) (.fork
      (.fork (.leaf 0x1005041c07d) (.leaf 0x90fe1bf)) (.fork (.leaf 0x4a3cc53)
      (.leaf 0x12bb36fcd123420cfd)))) (.fork (.fork (.fork (.fork (.leaf 0x117445c917045b916c)
      (.leaf 0x1021)) (.leaf 0x457d145)) (.fork (.leaf 0xf9f2a6ca81)
      (.leaf 0x90f64354a1114436ecc6e318089404e407d))) (.fork (.fork (.leaf 0x403488b)
      (.leaf 0x40710124020cfd29f093c)) (.fork (.leaf 0x4a7cd15) (.leaf 0x594c0af))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3afcebd) (.leaf 0xed136f8a912a10a5d227411b041c08f))
      (.leaf 0x242940ad01f)) (.fork (.leaf 0x4aec951) (.leaf 0xb29))) (.fork (.fork
      (.leaf 0x3a40df) (.leaf 0x4a61158406089f)) (.fork (.leaf 0x243931e4c5b)
      (.leaf 0x121843c10ea3438be32550952)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167e59f167a59e1676) (.leaf 0x10f2)) (.leaf 0x21bf4aed285)) (.fork
      (.leaf 0x16672c9caaf) (.leaf 0x4ae0d0f04ec08f))) (.fork (.fork (.leaf 0x15112244823)
      (.leaf 0x21bc86ca1a83b1c88a)) (.fork (.leaf 0x10d7) (.leaf 0x12193124be32510833))))))

/-- A part of `db6_10`. -/
def db6_10_12 : Bank ℕ :=
  .fork db6_10_10 db6_10_11

/-- A part of `db6_10`. -/
def db6_10_13 : Bank ℕ :=
  .fork db6_10_9 db6_10_12

/-- A part of `db6_10`. -/
def db6_10_14 : Bank ℕ :=
  .fork db6_10_6 db6_10_13

/-- A part of `db6_10`. -/
def db6_10_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0xc492f8c833))
      (.leaf 0x453ced1)) (.fork (.leaf 0x1653224c82f) (.leaf 0x22fc8bca2e83b44894))) (.fork (.fork
      (.fork (.leaf 0x2060817a05c816a058) (.leaf 0xaa3)) (.leaf 0x22eb4a9528f)) (.fork
      (.leaf 0x86bcb2f) (.leaf 0x243d45e413b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b58ed43b48ed0) (.leaf 0x48c103036f889d)) (.leaf 0x243d40fd01f)) (.fork
      (.leaf 0x1523) (.leaf 0xb3b))) (.fork (.fork (.leaf 0x21a50494107) (.leaf 0x4ae117840e0c78))
      (.fork (.leaf 0x3aa4d69) (.leaf 0x93e24f093a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a50a922a40a8e) (.leaf 0x90e1530547550836a8c7831b8be22274824)) (.leaf 0x4ad5035))
      (.fork (.leaf 0x403c93b) (.leaf 0x12204380827))) (.fork (.fork (.leaf 0x1027049c07d)
      (.leaf 0x908e2e9)) (.fork (.leaf 0x2fbcbdb)
      (.leaf 0x166143b10ea4078fac3b78d123440bec227482d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x121e487121a4861216) (.leaf 0x11c)) (.leaf 0x21af45d5145)) (.fork
      (.leaf 0xfb32abca81) (.leaf 0x90f643590ac13b))) (.fork (.fork (.leaf 0x408489f)
      (.leaf 0x45711524520d072a18946)) (.fork (.leaf 0x12b536c4d15) (.leaf 0x4a9ca91)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234889) (.leaf 0x4aecc792f8ca85222082f209809b))
      (.leaf 0x8bb4ed3)) (.fork (.leaf 0x2a14945) (.leaf 0x7d8))) (.fork (.fork (.fork
      (.leaf 0x2554091) (.leaf 0x0)) (.leaf 0x22ff59fd653)) (.fork (.leaf 0x3eccbf3)
      (.leaf 0x16605448c47224088c)))) (.fork (.fork (.fork (.fork (.leaf 0x40fd03b)
      (.leaf 0x2fb0be22a88a8520bc099)) (.leaf 0x153945ed0e1)) (.fork (.leaf 0xbdb2a7ca63)
      (.leaf 0x816116f457513e40c501d3ffcd7c3424cfd31cc11b))) (.fork (.fork (.leaf 0x207c7ed)
      (.leaf 0x59495124f48ed2)) (.fork (.leaf 0x4584d09) (.leaf 0x593164a5921646))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x341cd05) (.leaf 0x86fd2be4a1900436fcd12342089d224488a))
      (.leaf 0x1c9d4074fe1)) (.fork (.leaf 0x488494f) (.leaf 0x9088edf))) (.fork (.fork
      (.leaf 0x28c099) (.leaf 0x48810e03e80827)) (.fork (.leaf 0x778cc6b)
      (.leaf 0x12b03450d1204ec08f)))) (.fork (.fork (.fork (.fork (.leaf 0x13fe4ff13fa4fe13f6)
      (.leaf 0xd05)) (.leaf 0x48cd221)) (.fork (.leaf 0x12612b84a91)
      (.leaf 0x243d4af92a53b68db4046c08f))) (.fork (.fork (.leaf 0x48c4831)
      (.leaf 0x90da2f686d8dbd)) (.fork (.leaf 0x8bb4db1) (.leaf 0x45811564530d05))))))

/-- A part of `db6_10`. -/
def db6_10_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fb07e6)
      (.leaf 0x43b0c492f8ca84255089d)) (.leaf 0x5474edd)) (.fork (.leaf 0x2079)
      (.leaf 0x3410a842510087))) (.fork (.fork (.fork (.leaf 0x8bf62f9) (.leaf 0x103e))
      (.leaf 0x599d3e7)) (.fork (.leaf 0x2fa4bad) (.leaf 0x4568eda318489d023c07b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x403500b) (.leaf 0x36fc89d)) (.leaf 0x438d0d9)) (.fork
      (.leaf 0x77ec9ab) (.leaf 0x36d012f))) (.fork (.fork (.leaf 0x29fc7d9)
      (.leaf 0x10ec43890d83410945)) (.fork (.leaf 0x103b36eccfd) (.leaf 0xd083418d04))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec) (.leaf 0x22f7)) (.leaf 0x15174054fa7))
      (.fork (.leaf 0x43c4949) (.leaf 0x115e455114a3414948))) (.fork (.fork (.leaf 0x1219026408f)
      (.leaf 0x90fe42b)) (.fork (.leaf 0x15253194be3) (.leaf 0x45e0fad3454bf3253c944)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4a8529f) (.leaf 0x21bd)) (.leaf 0x242b45a515f)) (.fork
      (.leaf 0x10e12a94a85) (.leaf 0x90e0dbb2ce08912228888))) (.fork (.fork (.leaf 0x455c895)
      (.leaf 0x24288ba21a83694b28)) (.fork (.leaf 0x207b36ecd7f) (.leaf 0x48990e63e98823))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e)
      (.leaf 0x4a6128445e903a344cc6e2f94952251082c1f9c0ad)) (.leaf 0x45e5039)) (.fork
      (.leaf 0x33fc93f) (.leaf 0xbe9))) (.fork (.fork (.leaf 0x3a940e1) (.leaf 0x8bb61b5)) (.fork
      (.leaf 0x4584c61) (.leaf 0x12863b18c5022347e7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x455d155) (.leaf 0x2fb089d)) (.leaf 0x167d45f50f1)) (.fork (.leaf 0xea52b84a77)
      (.leaf 0x100f2a00944))) (.fork (.fork (.leaf 0x3e5c81f) (.leaf 0x49f927449a9260)) (.fork
      (.leaf 0x4a14d15) (.leaf 0x45c4131))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x36d0db236c0dae) (.leaf 0x123040e489d)) (.leaf 0x407d00f)) (.fork (.leaf 0x4a3c94f)
      (.leaf 0xf9b))) (.fork (.fork (.leaf 0x153b04ec0a5) (.leaf 0x4a191464018ec6311888d)) (.fork
      (.leaf 0x22eb31acc53) (.leaf 0xdbb2ce4948)))) (.fork (.fork (.fork (.fork (.leaf 0x595d651)
      (.leaf 0x82f)) (.leaf 0x4a45287)) (.fork (.leaf 0x13ef2cbca99)
      (.leaf 0x59313d23b48c5d22747ed))) (.fork (.fork (.leaf 0x20cc81f) (.leaf 0x4fe13ee4f90818))
      (.fork (.leaf 0xf99) (.leaf 0x54c15265420c7b2f8889d))))))

/-- A part of `db6_10`. -/
def db6_10_17 : Bank ℕ :=
  .fork db6_10_15 db6_10_16

/-- A part of `db6_10`. -/
def db6_10_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf
      (words [0x5424f889d20b408f, 0xaa22a44a8729ec9, 0x38eda36a0d052fb, 0xa456d0ec407d0124,
      0x3f04f493c84a8517, 0x5969]))) (.leaf 0x4a34ecd)) (.fork (.leaf 0x726489d)
      (.leaf 0x243a90c24263b7489c))) (.fork (.fork (.fork (.leaf 0x86fe1bd) (.leaf 0xf9e))
      (.leaf 0x24354acd29f)) (.fork (.leaf 0x90c4b31) (.leaf 0x90f4951251407b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3e7cf9d) (.leaf 0x22f940fd0124040dbf)) (.leaf 0x4a3d14f)) (.fork
      (.leaf 0x26e49a5) (.leaf 0xbf220c80ad))) (.fork (.fork (.leaf 0x243b04ec11d)
      (.leaf 0xaae2a90a9a)) (.fork (.leaf 0x403ccfd) (.leaf 0x2cf8b38))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2abcaad) (.leaf 0x59852302a1489d1fb4139)) (.leaf 0x3eccf9f)) (.fork
      (.leaf 0x4374949) (.leaf 0x3e5893f))) (.fork (.fork (.leaf 0x113f03fc087) (.leaf 0x8bfe2eb))
      (.fork (.leaf 0x13fb31ecbdb) (.leaf 0x54993e645e917843c50303eb4dae3454bf32cfca87251082d))))
      (.fork (.fork (.fork (.fork (.leaf 0x4995261) (.leaf 0xecc)) (.leaf 0x4565157)) (.fork
      (.leaf 0x10272c9ca7d) (.leaf 0x243d90d642b))) (.fork (.fork (.leaf 0x43ac82d)
      (.leaf 0x4f693d04f18a98)) (.fork (.leaf 0x4ffcdbf) (.leaf 0x4f9cc67)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0x123031b8a852274825))
      (.leaf 0x4384fa7)) (.fork (.leaf 0x268c923) (.leaf 0x897))) (.fork (.fork (.leaf 0x318411d)
      (.leaf 0x81addeb)) (.fork (.leaf 0x40c4c71) (.leaf 0x3b24c472fccbe2227488d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43c50ed) (.leaf 0x15263ebcdaa31e0a85297409b)) (.leaf 0x1657453d0ed))
      (.fork (.leaf 0xc792ce4a5d) (.leaf 0x1016404900e3b40895))) (.fork (.fork (.leaf 0x36ac7ed)
      (.leaf 0x59c15304fc0db0)) (.fork (.leaf 0x487cd15) (.leaf 0x243c90ea438))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35b8d6c35a8d68) (.leaf 0x10383b40db93448d102ce0a842228888))
      (.leaf 0x403d00d)) (.fork (.leaf 0x12612684951) (.leaf 0x9ad))) (.fork (.fork
      (.leaf 0x13f104c409b) (.leaf 0x49911243f90ea4)) (.fork (.leaf 0x3174c49)
      (.leaf 0x908d14a36ecb39)))) (.fork (.fork (.fork (.fork (.leaf 0x152a54a15265491522)
      (.leaf 0x13dd)) (.leaf 0x16574a3d22d)) (.fork (.leaf 0x12b12cc4a91) (.leaf 0x222c107)))
      (.fork (.fork (.leaf 0x4a6489d) (.leaf 0x40e9030409893c)) (.fork (.leaf 0x90ccdb3)
      (.leaf 0x90f22fc86f0dbb))))))

/-- A part of `db6_10`. -/
def db6_10_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x209c825)
      (.leaf 0x594122c48810f23448bec2a38a8425509522274890223082d)) (.leaf 0x3b74ec9)) (.fork
      (.leaf 0x86d488d) (.leaf 0x3b30c4c2230107))) (.fork (.fork (.fork (.leaf 0x90d6433)
      (.leaf 0xcff)) (.leaf 0x22fd54f5517)) (.fork (.leaf 0xdab319cbad)
      (.leaf 0xaac2a7c89d20b80a5)))) (.fork (.fork (.fork (.fork (.leaf 0x409d025)
      (.leaf 0xd1531b889d20bc81e)) (.leaf 0x151d456d0e1)) (.fork (.leaf 0x22e3)
      (.leaf 0x12b12ce4125))) (.fork (.fork (.leaf 0x22847d9) (.leaf 0x122c48892183438951)) (.fork
      (.leaf 0x1141360cd09) (.leaf 0x43a10e643890e0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31acc67) (.leaf 0x40f8b3f2a44a87)) (.leaf 0x16574054fb1)) (.fork (.leaf 0x453c945)
      (.leaf 0x22f686d8dbd))) (.fork (.fork (.leaf 0x1287041c08f) (.leaf 0x121c4370f9c2f70819))
      (.fork (.leaf 0x16653194bed) (.leaf 0x164c3b78ed13b28d082974944224011b041c08e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x12be4af12ba4ae12b6) (.leaf 0x947)) (.leaf 0x45fd16b)) (.fork
      (.leaf 0x4574a87) (.leaf 0x243d4af929e40f903a40e089d))) (.fork (.fork (.leaf 0x4884823)
      (.leaf 0x242e8bba1ae36c4b2e)) (.fork (.leaf 0x86dcdbb) (.leaf 0xaac2a88a98)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc)
      (.leaf 0x165a54212332ab0a85254889d1f9c107)) (.leaf 0x4a3500d)) (.fork (.leaf 0x3e5c93d)
      (.leaf 0x36acc67))) (.fork (.fork (.leaf 0xffd03f407b) (.leaf 0x90f61b7)) (.fork
      (.leaf 0x4a14c49) (.leaf 0x86b12b03b6cec836a8da62cb8131)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45ad165) (.leaf 0xedf)) (.leaf 0x4545147)) (.fork (.leaf 0xf972a64a81)
      (.leaf 0x90f643586e0db931b8c502ce0131))) (.fork (.fork (.leaf 0x402c88b)
      (.leaf 0xedc3b48ec8)) (.fork (.leaf 0x4a84d13) (.leaf 0x54c4131))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0x101240410063448cfd2a38a8402b408e))
      (.leaf 0x22fd40f5015)) (.fork (.leaf 0x4ac4951) (.leaf 0xed7))) (.fork (.fork
      (.leaf 0x167104c40af) (.leaf 0x4a7915e4078ede317889d)) (.fork (.leaf 0x242f31bcc5b)
      (.leaf 0xc492f88825)))) (.fork (.fork (.fork (.fork (.leaf 0x59c566f) (.leaf 0xbf3))
      (.leaf 0x21b34ad528b)) (.fork (.leaf 0x153f2cfcaa5) (.leaf 0x243d4ac4139))) (.fork (.fork
      (.leaf 0x20b4823) (.leaf 0x207e81d206a3afc9c2)) (.fork (.leaf 0x4044ed1)
      (.leaf 0x1678599953836f8dbc36e083220c0826207881c))))))

/-- A part of `db6_10`. -/
def db6_10_20 : Bank ℕ :=
  .fork db6_10_18 db6_10_19

/-- A part of `db6_10`. -/
def db6_10_21 : Bank ℕ :=
  .fork db6_10_17 db6_10_20

/-- A part of `db6_10`. -/
def db6_10_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x4a7129a4a60d13))
      (.leaf 0x122f)) (.fork (.leaf 0x599c82f) (.leaf 0x8bda2ec8b88ed5))) (.fork (.fork (.fork
      (.leaf 0x21b486ca1b086ba1ac) (.leaf 0x121f)) (.leaf 0x22ff4aed297)) (.fork (.leaf 0x8bb4b2f)
      (.leaf 0x36ecda83448951251013b024407b)))) (.fork (.fork (.fork (.fork (.leaf 0x3b74edb)
      (.leaf 0x123036f889d)) (.leaf 0x48b50ed)) (.fork (.leaf 0x1659) (.leaf 0xd042a10944))) (.fork
      (.fork (.leaf 0x22f704e4113) (.leaf 0x20b082220607e6)) (.fork (.leaf 0xfeb35accfd)
      (.leaf 0x2a40a8e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a7ca9b)
      (.leaf 0x12302fb4a85227482704e411b)) (.leaf 0x3e9cf97)) (.fork (.leaf 0x406493f)
      (.leaf 0x129445510143b50893))) (.fork (.fork (.leaf 0x10e1028c087) (.leaf 0x90e62f9)) (.fork
      (.leaf 0x13e13184bdb) (.leaf 0x117a43c50303454d052fccaac2a44a8729ec95424f888d20b408f))))
      (.fork (.fork (.fork (.fork (.leaf 0x123248c122e48b122a) (.leaf 0x115d))
      (.leaf 0x21bf45fd149)) (.fork (.leaf 0x403ca81) (.leaf 0x90f643590ac091))) (.fork (.fork
      (.leaf 0x437c81d) (.leaf 0x4a692904a18d0f2a3894e)) (.fork (.leaf 0x12bf36ecd15)
      (.leaf 0x4f24c49)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2254891)
      (.leaf 0x4f8115843b4fb13424be32a1493e)) (.leaf 0x908cedd)) (.fork (.leaf 0x252c923)
      (.leaf 0x2a6c81f))) (.fork (.fork (.leaf 0x270c0ff) (.leaf 0x243559c5661)) (.fork
      (.leaf 0x4064c61) (.leaf 0x59bd660311c89d22340ad)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10e843990e443890e0) (.leaf 0x227408f)) (.leaf 0x164945350f3)) (.fork
      (.leaf 0x311ca5d) (.leaf 0x90f62ff86be1a740c4ed43b40c7b31ccc502a047e7))) (.fork (.fork
      (.leaf 0x35f47e7) (.leaf 0x59815204f80ee0)) (.fork (.leaf 0x116f36bcd05)
      (.leaf 0x86fa1bc86e21b6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3454d0f)
      (.leaf 0x117936e4a84)) (.leaf 0x205d4074fff)) (.fork (.leaf 0x48c4953) (.leaf 0xbdd))) (.fork
      (.fork (.leaf 0x13db046c099) (.leaf 0x123043c0fb02fc082f)) (.fork (.leaf 0x81ccc73)
      (.leaf 0x8bf8dbb36a8b39)))) (.fork (.fork (.fork (.fork (.leaf 0x1520547951c5469518)
      (.leaf 0xc5c)) (.leaf 0x151d4a85229)) (.fork (.leaf 0x4a4ca91)
      (.leaf 0x243d4ac52a14a7903f3b44d152cfc08f))) (.fork (.fork (.leaf 0x4a3c891)
      (.leaf 0x36e0dae36907e6)) (.fork (.leaf 0x908cda7) (.leaf 0x1520545950c))))))

/-- A part of `db6_10`. -/
def db6_10_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x207c81b)
      (.leaf 0x165a48b0c502a14890222888820c8830)) (.leaf 0x1c9b3b6ce9f)) (.fork (.leaf 0x86ac88d)
      (.leaf 0x2f88aa220880a5))) (.fork (.fork (.fork (.leaf 0x90ae429) (.leaf 0x1521))
      (.leaf 0x243b4fed3dd)) (.fork (.leaf 0x312cbad) (.leaf 0x90f4945)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1020407901c4069018) (.leaf 0x2a0089d)) (.leaf 0x13e1457d0dd)) (.fork
      (.leaf 0x81fc9c3) (.leaf 0x90d62f536bcb2e))) (.fork (.fork (.leaf 0xa9d20747d9)
      (.leaf 0x10f243a10de3428947)) (.fork (.leaf 0x4384d05) (.leaf 0x3ea0fa63e90fa2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3180c5e3170c5a) (.leaf 0x1171)) (.leaf 0x1657403cfaf))
      (.fork (.leaf 0x113526d4947) (.leaf 0x90aa2ea86a8da7))) (.fork (.fork (.leaf 0x122b02b4091)
      (.leaf 0x2a38a8429e8a7029707d9)) (.fork (.leaf 0x16513144bed) (.leaf 0x12b131bca5d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4aad2a7) (.leaf 0x13f8251081f)) (.leaf 0x243945e515b)) (.fork
      (.leaf 0x451ca85) (.leaf 0x90f52b131c011b))) (.fork (.fork (.leaf 0x1163)
      (.leaf 0x908a2e28688da9)) (.fork (.leaf 0x86acda9) (.leaf 0x4a591564058891)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2554951) (.leaf 0x15084f20bf22ab089d20b8824))
      (.leaf 0x4884fa3)) (.fork (.leaf 0x3454953) (.leaf 0xc4b))) (.fork (.fork
      (.leaf 0xfa5029407d) (.leaf 0x908e1ab)) (.fork (.leaf 0x4884be5) (.leaf 0x4a18ec6318088d))))
      (.fork (.fork (.fork (.fork (.leaf 0x457d15d) (.leaf 0x89e)) (.leaf 0x20614575143)) (.fork
      (.leaf 0x2ccca77) (.leaf 0x12a04a60a912a00944))) (.fork (.fork (.leaf 0x3ec4833)
      (.leaf 0x227089222207e7)) (.fork (.leaf 0x4a54d15) (.leaf 0x4f4c09b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36f8dbc36e8db8) (.leaf 0x123040c0dbe2a3c89d)) (.leaf 0x22ed40c5011))
      (.fork (.leaf 0x4a6c94f) (.leaf 0xa8b))) (.fork (.fork (.leaf 0x165b046c0ad)
      (.leaf 0x4a591564058ed63158893)) (.fork (.leaf 0x242331acc5b) (.leaf 0xa4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x598565d) (.leaf 0x1660)) (.leaf 0x4a75289)) (.fork (.leaf 0x2ab4aa3)
      (.leaf 0x243d4ac529e3b44ecd))) (.fork (.fork (.leaf 0x13e1227481f) (.leaf 0x59e166e599082c))
      (.fork (.leaf 0x4014ec9) (.leaf 0x2ab0a9f227482e))))))

/-- A part of `db6_10`. -/
def db6_10_24 : Bank ℕ :=
  .fork db6_10_22 db6_10_23

/-- A part of `db6_10`. -/
def db6_10_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124)
      (.leaf 0x10ec3184c492f8ca84255089d)) (.leaf 0x4f44ed1)) (.fork (.leaf 0x1de7) (.leaf 0x922)))
      (.fork (.fork (.fork (.leaf 0x22f48bca2f08bba2ec) (.leaf 0x121d)) (.leaf 0x243b4afd2a1))
      (.fork (.leaf 0xba7) (.leaf 0x90f4d153448945)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3facfe9) (.leaf 0xede36fcb3f2a0489d)) (.leaf 0x4a6d15b)) (.fork (.leaf 0x26cc9a9)
      (.leaf 0x1153))) (.fork (.fork (.leaf 0x7d3) (.leaf 0xfae3e90f9a33f093d)) (.fork
      (.leaf 0x407ccff) (.leaf 0x3148c50))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2cfcb39)
      (.leaf 0x45c0dba31e0c6b2974131)) (.leaf 0x13f540c4f9f)) (.fork (.leaf 0x439c949)
      (.leaf 0x122a4880953))) (.fork (.fork (.leaf 0x115d0474087) (.leaf 0x90d6423)) (.fork
      (.leaf 0x15113144be3) (.leaf 0x11783eb4d152fccb3e251c944)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a5d295) (.leaf 0x1005)) (.leaf 0x22ff45ed157)) (.fork (.leaf 0x10392ce4a7b)
      (.leaf 0x90f6435))) (.fork (.fork (.leaf 0x451488d) (.leaf 0x54815165430aa8)) (.fork
      (.leaf 0x59bcdaf) (.leaf 0x94e251093a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x25289482518944) (.leaf 0x123031b8bec2f8ca85227482f)) (.leaf 0x4545011)) (.fork
      (.leaf 0x3134923) (.leaf 0xbac))) (.fork (.fork (.leaf 0x360c0ff) (.leaf 0x243d81f6061))
      (.fork (.leaf 0x43ccbf3) (.leaf 0x3b24c47227488d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x114c45291484519144) (.leaf 0xbec227409b)) (.leaf 0x1661457d0f1)) (.fork
      (.leaf 0x2a2ca77) (.leaf 0x243d90c089c))) (.fork (.fork (.leaf 0x3b3488b)
      (.leaf 0x59f953e4ff8dbe)) (.fork (.leaf 0x48a4d15) (.leaf 0x43ac0ad))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x36a4da5) (.leaf 0x48c1038369c89d)) (.leaf 0x21bf40ed005)) (.fork
      (.leaf 0x127f26fc951) (.leaf 0xc57))) (.fork (.fork (.leaf 0x1513044c0a5)
      (.leaf 0x4a191464018ec63118887)) (.fork (.leaf 0x21ad31bcc49) (.leaf 0xdbb2ce4947251008e))))
      (.fork (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf 0x832))
      (.leaf 0x16614a7d231)) (.fork (.leaf 0x2abca9b) (.leaf 0x90f564c4ac52a14a78ed1223008f)))
      (.fork (.fork (.leaf 0x12ad) (.leaf 0x45f917445a894a)) (.fork (.leaf 0x36bcda5)
      (.leaf 0x90ea4303b7489c))))))

/-- A part of `db6_10`. -/
def db6_10_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c482f)
      (.leaf 0x4fc0db22cb8aaf2a44131)) (.leaf 0x86dcec9)) (.fork (.leaf 0x8be4891)
      (.leaf 0x36a8c6a2ca8125))) (.fork (.fork (.fork (.leaf 0x207c09b) (.leaf 0xdba))
      (.leaf 0x243d54f5521)) (.fork (.leaf 0x3b1cc47) (.leaf 0x90f52334598daa3698c7022740a5))))
      (.fork (.fork (.fork (.fork (.leaf 0x40d5031) (.leaf 0xc6e227408f)) (.leaf 0x1521457d0e7))
      (.fork (.leaf 0x242d) (.leaf 0x453cc50))) (.fork (.fork (.leaf 0x318489f)
      (.leaf 0x59195064f18ec6)) (.fork (.leaf 0x4554d09) (.leaf 0x48a12264889220))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x31ecc79) (.leaf 0x21bf40c10264010951041c08f))
      (.leaf 0x1667409cfaf)) (.fork (.leaf 0x4594945) (.leaf 0x8bfa2f48ba8ed3))) (.fork (.fork
      (.leaf 0x12a5049408f) (.leaf 0x48590d63e5881d)) (.fork (.leaf 0x167931e4bed)
      (.leaf 0x90f22f936ecb3e)))) (.fork (.fork (.fork (.fork (.leaf 0x4f753db) (.leaf 0xa86))
      (.leaf 0x13d74a5d21b)) (.fork (.leaf 0x121b2a6ca91)
      (.leaf 0x243d8bf553a54715124a852284880c793184b3f04240a5))) (.fork (.fork (.leaf 0x48a4827)
      (.leaf 0x243c8bf21bc36e4b3c)) (.fork (.leaf 0x86fcdbd) (.leaf 0x166054813e0)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a04a7b) (.leaf 0x22f88bd92bb4a5d0152a04091))
      (.leaf 0x4a5d017)) (.fork (.leaf 0x3ecc93f) (.leaf 0x48790de3e78819))) (.fork (.fork
      (.leaf 0x1013044c07d) (.leaf 0x86fe1ab)) (.fork (.leaf 0x4a64c61)
      (.leaf 0x21af36f8daf36a888d)))) (.fork (.fork (.fork (.fork (.leaf 0x117e45f117a45e1176)
      (.leaf 0x1161)) (.leaf 0x21a74595145)) (.fork (.leaf 0xfa72a9ca81)
      (.leaf 0x243d90d642b2a00950))) (.fork (.fork (.leaf 0x403c893)
      (.leaf 0x40810164030cfd2a00940)) (.fork (.leaf 0x12a936a4d15) (.leaf 0x2a7ca63))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3b24ec7) (.leaf 0xed136f8a8e2a10a5d227411b))
      (.leaf 0x243340cd01f)) (.fork (.leaf 0x13f7) (.leaf 0xb3d))) (.fork (.fork
      (.leaf 0x1dfb04ec0eb) (.leaf 0x4a991664098c66)) (.fork (.leaf 0x31bcc65)
      (.leaf 0x36ecd1325107e7)))) (.fork (.fork (.fork (.fork (.leaf 0x1ca07279c9c7269c98)
      (.leaf 0xaac)) (.leaf 0x4a7d28f)) (.fork (.leaf 0x16712cc4aaf) (.leaf 0x243d4aec94e04ec08f)))
      (.fork (.fork (.leaf 0x549c825) (.leaf 0x21b886ba1a43b24886)) (.fork (.leaf 0x10ef)
      (.leaf 0x22f859f967854e129648710f23e70cff2514891207881c))))))

/-- A part of `db6_10`. -/
def db6_10_27 : Bank ℕ :=
  .fork db6_10_25 db6_10_26

/-- A part of `db6_10`. -/
def db6_10_28 : Bank ℕ :=
  .fork db6_10_24 db6_10_27

/-- A part of `db6_10`. -/
def db6_10_29 : Bank ℕ :=
  .fork db6_10_21 db6_10_28

/-- A part of `db6_10`. -/
def db6_10_30 : Bank ℕ :=
  .fork db6_10_14 db6_10_29

/-- A part of `db6_10`. -/
def db6_10_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x3124bf32554833))
      (.leaf 0x4534ecd)) (.fork (.leaf 0x16492234833) (.leaf 0x22f88bba2e43b44890))) (.fork (.fork
      (.fork (.leaf 0x20568152052814204e) (.leaf 0xbe3)) (.leaf 0x4a65297)) (.fork
      (.leaf 0x86b4b31) (.leaf 0x243d04ec08f)))) (.fork (.fork (.fork (.fork (.leaf 0x3b34ecb)
      (.leaf 0x4a9916640e0dbe3698cfc31b8a7c)) (.leaf 0x243d40f501f)) (.fork (.leaf 0x1519)
      (.leaf 0x2427))) (.fork (.fork (.leaf 0x205b046c0fd) (.leaf 0x4ac117040c0c70)) (.fork
      (.leaf 0xcfb) (.leaf 0x227889c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a1ca85)
      (.leaf 0x59496504054fb1)) (.leaf 0x4ac5031)) (.fork (.leaf 0x402493d)
      (.leaf 0x48a10e83ea0823))) (.fork (.fork (.leaf 0x1025049407b) (.leaf 0x86e61af)) (.fork
      (.leaf 0x4abcc6f) (.leaf 0x12862cb8a9122347ed)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45fd17b) (.leaf 0x7e6)) (.leaf 0x21af45cd145)) (.fork (.leaf 0xfb12ac4a81)
      (.leaf 0x243d90d642b344813b))) (.fork (.fork (.leaf 0x407c89f)
      (.leaf 0x45811564530d052a2894a)) (.fork (.leaf 0x12b136d4d15) (.leaf 0x459ca87)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234887) (.leaf 0x48c0a85227482d))
      (.leaf 0x8bb4ed1)) (.fork (.leaf 0x29ec93b) (.leaf 0x36f8c7e2cf8139))) (.fork (.fork (.fork
      (.leaf 0x2234109) (.leaf 0x22f8)) (.leaf 0x22f559c5657)) (.fork (.leaf 0x3e6cbdb)
      (.leaf 0x86b4888)))) (.fork (.fork (.fork (.fork (.leaf 0x40fd039) (.leaf 0x2fb0aae227408f))
      (.leaf 0x153545bd0e1)) (.fork (.leaf 0x2a3ca5d)
      (.leaf 0x814204e49f926444f91244054ffe3b4ca811f9c091))) (.fork (.fork (.leaf 0x344c7ed)
      (.leaf 0x59415104f40ed0)) (.fork (.leaf 0x457cd09) (.leaf 0x4ff93fc4fe93f8))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3428d083418d04) (.leaf 0x86b12b136c0dae)) (.leaf 0x400cfe5))
      (.fork (.leaf 0x4874955) (.leaf 0x90fa43490a8edd))) (.fork (.fork (.leaf 0x12bb04ec091)
      (.leaf 0x12264398fa62f98825)) (.fork (.leaf 0x72dcc7b) (.leaf 0xdbb36c0daa3690b3902b4091))))
      (.fork (.fork (.fork (.fork (.leaf 0x4fd53f1) (.leaf 0xc5b)) (.leaf 0x48c5221)) (.fork
      (.leaf 0x122b2ab4a91) (.leaf 0x90f52b13b4011b))) (.fork (.fork (.leaf 0x48ac833)
      (.leaf 0x243e8bfa1be36ecb3e)) (.fork (.leaf 0x8bacda9) (.leaf 0xeda3b40ec6))))))

/-- A part of `db6_10`. -/
def db6_10_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f607d2)
      (.leaf 0x10ec3454c492f8ca84255089d)) (.leaf 0x544ced3)) (.fork (.leaf 0x206d)
      (.leaf 0x3428a8a2528085))) (.fork (.fork (.fork (.leaf 0x22fe8bf22fa8be22f6) (.leaf 0x10dc))
      (.leaf 0x59753dd)) (.fork (.leaf 0x2f7cbad) (.leaf 0x22f954492b8488117825509502538139))))
      (.fork (.fork (.fork (.fork (.leaf 0x100c40290084019004) (.leaf 0xdbf2cc4a81))
      (.leaf 0x4ae5179)) (.fork (.leaf 0x77949a9) (.leaf 0xdaa31a8125))) (.fork (.fork
      (.leaf 0x89b) (.leaf 0x3ea8fa03e5893f)) (.fork (.leaf 0x103136c4cfd) (.leaf 0x33f8cfc)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa0be62f90be2) (.leaf 0x138))
      (.leaf 0x1517403cfa7)) (.fork (.leaf 0x43ac947) (.leaf 0x101e405100a33f493e))) (.fork (.fork
      (.leaf 0x117b04ec087) (.leaf 0x90fe423)) (.fork (.leaf 0x15213184be5)
      (.leaf 0x16664af916640e0dae36a8d1531b8a7b253c131)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a8529b) (.leaf 0x164d)) (.leaf 0x242945ad15f)) (.fork (.leaf 0x2a3ca85)
      (.leaf 0x12be4ae12ae31e0c6e2cbca7b))) (.fork (.fork (.leaf 0x4554895)
      (.leaf 0x59816565930ab2)) (.fork (.leaf 0x8154d83) (.leaf 0x48710dc3e7081b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2524947)
      (.leaf 0x150848c122031b8bf32a1489d20bc827)) (.leaf 0x456501d)) (.fork (.leaf 0x31fc923)
      (.leaf 0xbdf))) (.fork (.fork (.leaf 0x36fc13b) (.leaf 0x8bb61b3)) (.fork (.leaf 0x4564c5b)
      (.leaf 0x227088d)))) (.fork (.fork (.fork (.fork (.leaf 0x11564551152454114e)
      (.leaf 0xbec2274822)) (.leaf 0x166945ad0f1)) (.fork (.leaf 0x2acca77) (.leaf 0x3180c51)))
      (.fork (.fork (.leaf 0x3e5c81b) (.leaf 0x44f913444a9120)) (.fork (.leaf 0x48acd15)
      (.leaf 0x459c127))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36acda9)
      (.leaf 0x48c103936fc89d)) (.leaf 0x407500f)) (.fork (.leaf 0x4a34955) (.leaf 0xbda))) (.fork
      (.fork (.leaf 0x153104c40a5) (.leaf 0x4a11144401088b)) (.fork (.leaf 0x22e53194c51)
      (.leaf 0x251413b)))) (.fork (.fork (.fork (.fork (.leaf 0x594d651) (.leaf 0xaf))
      (.leaf 0x167f4aed233)) (.fork (.leaf 0x13eb2c9ca9f) (.leaf 0x4a812982a14a80))) (.fork (.fork
      (.leaf 0x20bc81b) (.leaf 0x4af92b44aa8954)) (.fork (.leaf 0x36e4daf)
      (.leaf 0x4a812964a3928c4a1123348992203454a8f2274830207881c))))))

/-- A part of `db6_10`. -/
def db6_10_33 : Bank ℕ :=
  .fork db6_10_31 db6_10_32

/-- A part of `db6_10`. -/
def db6_10_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2)
      (.leaf 0x24384a8517e40f903a40e101f)) (.leaf 0x4a24ec9)) (.fork (.leaf 0x59e482d)
      (.leaf 0x243e90d242a3b6c8a0))) (.fork (.fork (.fork (.leaf 0x86fe1b9) (.leaf 0xf97))
      (.leaf 0x242b4a9d2a1)) (.fork (.leaf 0x909cb27) (.leaf 0x243d4af92ba4a71298408101e345489d))))
      (.fork (.fork (.fork (.fork (.leaf 0xf9e3e70f9a3e60f96) (.leaf 0x40c0ed036fcdae2cfca87))
      (.leaf 0x4a25145)) (.fork (.leaf 0x26d49a1) (.leaf 0x20a00a3))) (.fork (.fork
      (.leaf 0x243904e411b) (.leaf 0x2ab0aa22a60a70)) (.fork (.leaf 0x4034cff)
      (.leaf 0x2cc0b2e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ac8ab02ab8aac)
      (.leaf 0x167859312b04a48dbe36f0c6f3180bf32cb889d20b0131)) (.leaf 0x3ec4f97)) (.fork
      (.leaf 0x253c945) (.leaf 0x3ec8fa83e7893d))) (.fork (.fork (.leaf 0x113503d4087)
      (.leaf 0x8bb62eb)) (.fork (.leaf 0x13f131c4bdb) (.leaf 0x12ba4ae117a45e103f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x48cd231) (.leaf 0x21b9)) (.leaf 0x21bf45ed14d)) (.fork
      (.leaf 0x4084a81) (.leaf 0x90d52b84ac529a4a60c78297408f))) (.fork (.fork (.leaf 0x4384829)
      (.leaf 0x4a6128e4a10d13)) (.fork (.leaf 0x4fecdbb) (.leaf 0x4f84c61)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x248c91d) (.leaf 0x152448c0c6a2a1489d2094099))
      (.leaf 0x437cf97)) (.fork (.leaf 0x2fc4923) (.leaf 0x2abc833))) (.fork (.fork
      (.leaf 0x2fcc0af) (.leaf 0x243d72f5ca1)) (.fork (.leaf 0x40acc6b)
      (.leaf 0x16503b34c472fccbe2227488d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10f243c10ee43b10ea) (.leaf 0x13f040c4faf)) (.leaf 0x165145450ed)) (.fork
      (.leaf 0xc6f2cbca5d) (.leaf 0x21b286a128440fd01e4010ec733f493e22787e7))) (.fork (.fork
      (.leaf 0x227c7ed) (.leaf 0x59a952a4fa8daa)) (.fork (.leaf 0x117f36fcd07)
      (.leaf 0x90d243290c242e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3590d623580d5e)
      (.leaf 0x103940c10262cfca87)) (.leaf 0x4045007)) (.fork (.leaf 0x48c4955) (.leaf 0x9a3)))
      (.fork (.fork (.leaf 0x13e7049c09b) (.leaf 0x49811203f80ea0)) (.fork (.leaf 0x3144c47)
      (.leaf 0x8bf0dbb2ce4a85)))) (.fork (.fork (.fork (.fork (.leaf 0x548551d) (.leaf 0x2439))
      (.leaf 0x164d4a25233)) (.fork (.leaf 0x12af2cbca8f) (.leaf 0x90f52b14a78ed1345408f))) (.fork
      (.fork (.leaf 0x4a5c895) (.leaf 0x40e102e409093a)) (.fork (.leaf 0x90acda9)
      (.leaf 0x90f22fc86f0db9))))))

/-- A part of `db6_10`. -/
def db6_10_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x209c823)
      (.leaf 0x4880c492a109542274822)) (.leaf 0x3b44ec7)) (.fork (.leaf 0x86b488d)
      (.leaf 0xebe35f8afe26f80fd))) (.fork (.fork (.fork (.leaf 0x90d6431) (.leaf 0x100f))
      (.leaf 0x22fd54f5515)) (.fork (.leaf 0xda731acbad) (.leaf 0x54e522045c116631e4c4922740a5))))
      (.fork (.fork (.fork (.fork (.leaf 0x408501f) (.leaf 0x121e31b8be2227482f20887e6))
      (.leaf 0x43b50e3)) (.fork (.leaf 0x21bb) (.leaf 0x24358bb8dae2ce4125))) (.fork (.fork
      (.leaf 0x225c7d9) (.leaf 0x123248a121e345094f)) (.fork (.leaf 0x43acd07)
      (.leaf 0x40f903c40e9038))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31acc65)
      (.leaf 0xdbe36e8db8)) (.leaf 0x16554054fb1)) (.fork (.leaf 0x4514949) (.leaf 0x22ec86b0db3)))
      (.fork (.fork (.leaf 0x127f03fc091) (.leaf 0x3440d0633f07ed)) (.fork (.leaf 0x16613174bf3)
      (.leaf 0xed136eca5d223411b)))) (.fork (.fork (.fork (.fork (.leaf 0x4ad52b1) (.leaf 0x944))
      (.leaf 0x243d45fd15f)) (.fork (.leaf 0x4564a85) (.leaf 0x54495082f8889d20940a5))) (.fork
      (.fork (.leaf 0x487481f) (.leaf 0x24348bd21b436bcb34)) (.fork (.leaf 0x86d4db3)
      (.leaf 0x83220787ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2)
      (.leaf 0x4a48c6022787e7)) (.leaf 0x4a35005)) (.fork (.leaf 0x3e5c93b) (.leaf 0x369cc6b)))
      (.fork (.fork (.leaf 0xfdf037c07b) (.leaf 0x90d61b5)) (.fork (.leaf 0x48b4bed)
      (.leaf 0x4a18ec622347e7)))) (.fork (.fork (.fork (.fork (.leaf 0x459d165) (.leaf 0x7ed))
      (.leaf 0x455d145)) (.fork (.leaf 0x2a44a7d)
      (.leaf 0x12a04a5928e4a3128448cd2264880d152a3c89d20c081e20700a5))) (.fork (.fork
      (.leaf 0x401488d) (.leaf 0x3b68ed03b18a70)) (.fork (.leaf 0x4a7cd13) (.leaf 0x549c127)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36fcdbb) (.leaf 0x48c0dbe3180a912274891))
      (.leaf 0x22ff40fd013)) (.fork (.leaf 0x4a9494f) (.leaf 0xab3))) (.fork (.fork
      (.leaf 0x166f04bc0ad) (.leaf 0x4a7115c4070edc317089d)) (.fork (.leaf 0x242b319cc61)
      (.leaf 0x13f84f90dbb3690c6e2098824)))) (.fork (.fork (.fork (.fork (.leaf 0x59ad665)
      (.leaf 0x10ed)) (.leaf 0x21a74aad28d)) (.fork (.leaf 0x15312cc4aa5) (.leaf 0x243d4ac488d)))
      (.fork (.fork (.leaf 0x4fe4819) (.leaf 0x72d9cac7288ea3)) (.fork (.leaf 0x403ced3)
      (.leaf 0x5980c47224088c))))))

/-- A part of `db6_10`. -/
def db6_10_36 : Bank ℕ :=
  .fork db6_10_34 db6_10_35

/-- A part of `db6_10`. -/
def db6_10_37 : Bank ℕ :=
  .fork db6_10_33 db6_10_36

/-- A part of `db6_10`. -/
def db6_10_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2940a3) (.leaf 0x43b0d123414bec2a04832))
      (.leaf 0x1225)) (.fork (.leaf 0x16612274833) (.leaf 0x22fe8bd22ea3b4c896))) (.fork (.fork
      (.fork (.leaf 0x21aa86a21a686921a2) (.leaf 0x822)) (.leaf 0x22ff4ae528f)) (.fork
      (.leaf 0x8b9cb27) (.leaf 0xdbb254494724ec13b024407b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b80ede3b70eda) (.leaf 0x48c0eda36f889d)) (.leaf 0x48850e9)) (.fork (.leaf 0x164f)
      (.leaf 0x86))) (.fork (.fork (.leaf 0x21b904e4107) (.leaf 0xac0288098)) (.fork
      (.leaf 0xfe53594cfd) (.leaf 0x2a18a84))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca99) (.leaf 0x24388be12b04880dbe2974944222083220c0139)) (.leaf 0x3e94f97))
      (.fork (.leaf 0x406493d) (.leaf 0x129445510143b50891))) (.fork (.fork (.leaf 0x103b04ec07d)
      (.leaf 0x90d62ed)) (.fork (.leaf 0x13dd3174bdb) (.leaf 0x2a14a80)))) (.fork (.fork (.fork
      (.fork (.leaf 0x489d223) (.leaf 0xdb9)) (.leaf 0x21bf45f5145)) (.fork (.leaf 0x403ca7b)
      (.leaf 0x243d90d642b3184091))) (.fork (.fork (.leaf 0x437481d) (.leaf 0x456114e4510d09))
      (.fork (.leaf 0x12bb36fcd15) (.leaf 0x599caaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x224c891) (.leaf 0x165259410103ec4c532fcca81)) (.leaf 0x908cedb)) (.fork
      (.leaf 0x2504923) (.leaf 0xa93))) (.fork (.fork (.leaf 0x26e40f5) (.leaf 0x242b599d661))
      (.fork (.leaf 0x4064c5b) (.leaf 0x59bd64636c4c472cbc89d22340a5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x437d0dd) (.leaf 0xaac227408f)) (.leaf 0x164745150f1)) (.fork
      (.leaf 0xbf32abca63) (.leaf
      (words [0x51251c7e7046c091, 0xced33424c732a049, 0xfd03140750153b6, 0x849f916f459d15d4,
      0x58814204e72d9c9, 0x90f6])))) (.fork (.fork (.leaf 0x357c7e7) (.leaf 0x597151c4f70edc))
      (.fork (.leaf 0x116b36acd07) (.leaf 0x86d21b286ba1ac))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x344cd0f) (.leaf 0x12923b40dbf36b8da72a1c89e)) (.leaf 0x20574055001)) (.fork
      (.leaf 0x489c955) (.leaf 0x94b))) (.fork (.fork (.leaf 0x13d3044c09b)
      (.leaf 0x122c43b0fac2fb082f)) (.fork (.leaf 0x817cc61) (.leaf 0x36ecd123424b3924ec07b))))
      (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e) (.leaf 0x117a))
      (.leaf 0x151f4a85227)) (.fork (.leaf 0x4a14a91)
      (.leaf 0x4f492bb4ae12b14a9922a457cede3b44eca29f089d023c07d))) (.fork (.fork (.leaf 0x4a2c88d)
      (.leaf 0xc7a31c0c66)) (.fork (.leaf 0x908cda5) (.leaf 0x151c5420aa4))))))

/-- A part of `db6_10`. -/
def db6_10_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x207c819) (.leaf 0x122c48a8953))
      (.leaf 0x3afcea1)) (.fork (.leaf 0x869c889) (.leaf 0x2fa0aa820a00a3))) (.fork (.fork (.fork
      (.leaf 0x242a90a24269092422) (.leaf 0x10e7)) (.leaf 0x22ed4fc53d1)) (.fork (.leaf 0x3604bad)
      (.leaf 0x4ae12a72cbc94e)))) (.fork (.fork (.fork (.fork (.leaf 0x405d015)
      (.leaf 0xa80298c89d)) (.leaf 0x43cd0df)) (.fork (.leaf 0x81ec9bf) (.leaf 0x90f4db236a8b3e)))
      (.fork (.fork (.leaf 0xa9b207c7d9) (.leaf 0x10f043990dc3420947)) (.fork (.leaf 0x343cd05)
      (.leaf 0xf9e3e70f96))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50)
      (.leaf 0xdb5)) (.leaf 0x1653403cfad)) (.fork (.leaf 0x112b26ac947) (.leaf 0x90aa2ea86a8da5)))
      (.fork (.fork (.leaf 0x122d02b408f) (.leaf 0x950251893c)) (.fork (.leaf 0x164d3124bf3)
      (.leaf 0x21b91fb4139)))) (.fork (.fork (.fork (.fork (.leaf 0x4aad2a5) (.leaf 0x4f7081f))
      (.leaf 0x243d45ed159)) (.fork (.leaf 0x11212b84a87)
      (.leaf 0x90ad5264fe93f04aacedc3194c612f8c94f049c08f))) (.fork (.fork (.leaf 0x458489f)
      (.leaf 0x242a8baa1aa369cb2a)) (.fork (.leaf 0x86a4dab) (.leaf 0x128c453100c3b30887))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x254c951) (.leaf 0x123031b8bec2a1489d))
      (.leaf 0x487cf9f)) (.fork (.leaf 0x344c955) (.leaf 0xd81))) (.fork (.fork
      (.leaf 0xfa3028c07b) (.leaf 0x908e1a9)) (.fork (.leaf 0x45ecc7b)
      (.leaf 0x12863b18c602a0488d)))) (.fork (.fork (.fork (.fork (.leaf 0x457d15b) (.leaf 0x89d))
      (.leaf 0x205d457513f)) (.fork (.leaf 0x2ca4a77) (.leaf 0x243d90d62fe4ac0a802540944))) (.fork
      (.fork (.leaf 0x3ea4827) (.leaf 0x11a0440106)) (.fork (.leaf 0x4a3cd15) (.leaf 0x4a3c08f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36ccdb1)
      (.leaf 0x86da1ac599d17e459903840c10264010dae318094e224008f)) (.leaf 0x22f340c500f)) (.fork
      (.leaf 0x4a5c955) (.leaf 0xa71))) (.fork (.fork (.leaf 0x1653044c0af)
      (.leaf 0x4a511544050ed43150893)) (.fork (.leaf 0x2423319cc5b) (.leaf 0xa3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x598565b) (.leaf 0x1231)) (.leaf 0x4a65287)) (.fork
      (.leaf 0x13ff2cfca9b) (.leaf 0x12a04a78ede3b44ecd318089d))) (.fork (.fork
      (.leaf 0x13dd227481b) (.leaf 0x54e95305498824)) (.fork (.leaf 0x3fcceb3)
      (.leaf 0x153948811704598c79312489d))))))

/-- A part of `db6_10`. -/
def db6_10_40 : Bank ℕ :=
  .fork db6_10_38 db6_10_39

/-- A part of `db6_10`. -/
def db6_10_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a)
      (.leaf 0x5998dae36a8d1531b8a912a1ca7b253c131)) (.leaf 0x4a74edd)) (.fork (.leaf 0x1cb9)
      (.leaf 0x90da42c9088edf))) (.fork (.fork (.fork (.leaf 0x8bae2e9) (.leaf 0x954))
      (.leaf 0x243d4afd29f)) (.fork (.leaf 0x2ce4b2f) (.leaf 0x90f516b3448d1034207ec)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3ebcfad) (.leaf 0x36fcc602cfc89d)) (.leaf 0x4a6515d)) (.fork
      (.leaf 0x72ec9a1) (.leaf 0x112))) (.fork (.fork (.leaf 0x4e412f) (.leaf 0xfb23ea0f9e340093b))
      (.fork (.leaf 0x4064cfd) (.leaf 0x3120c46))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2cf8b3c2ce8b38) (.leaf 0x12302a1489d)) (.leaf 0x13f540c4f97)) (.fork
      (.leaf 0x4384947) (.leaf 0x10ea4380949))) (.fork (.fork (.leaf 0x1159046c087)
      (.leaf 0x90ce423)) (.fork (.leaf 0x15093124be5) (.leaf 0x4a1900c401088d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12964a512924a4128e) (.leaf 0xec7)) (.leaf 0x22fd45fd155)) (.fork
      (.leaf 0x10352cc4a81) (.leaf 0x243d90d411a))) (.fork (.fork (.leaf 0x4514887)
      (.leaf 0x54715125420aa4)) (.fork (.leaf 0x5994da5) (.leaf 0x23807a)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x24fc93d) (.leaf 0x48c0c6e2fb0be32a1489d20bc826))
      (.leaf 0x451d007)) (.fork (.leaf 0x2704923) (.leaf 0xb35))) (.fork (.fork (.leaf 0x35bc0eb)
      (.leaf 0x243581d605d)) (.fork (.leaf 0x43acbf3) (.leaf 0x311cbe2227488d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1142450113e44f113a) (.leaf 0x2fb089d209c09b)) (.leaf 0x165f457d0f1))
      (.fork (.leaf 0x36f4b3f) (.leaf 0x90f64358bfe1aa2a0489d))) (.fork (.fork (.leaf 0x3b2c88d)
      (.leaf 0x59e953a4fe8dba)) (.fork (.leaf 0x4884d15) (.leaf 0x404c07d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x369cda5) (.leaf 0x40e10303b44dbe36b8da72a1089d))
      (.leaf 0x21b540c500d)) (.fork (.leaf 0x127526d4951) (.leaf 0xc4d))) (.fork (.fork
      (.leaf 0x150904240a5) (.leaf 0x49f913e3ff8ebe)) (.fork (.leaf 0x21af31bcc47)
      (.leaf 0x4a60dbb2ce49441f9c08f)))) (.fork (.fork (.fork (.fork (.leaf 0x54fd539)
      (.leaf 0x1652)) (.leaf 0x165f4a85231)) (.fork (.leaf 0x2a8ca99)
      (.leaf 0x243d59312b14a8529e3b44d0f223008f))) (.fork (.fork (.leaf 0x12a3)
      (.leaf 0x45e91704598946)) (.fork (.leaf 0x90f4dbf) (.leaf 0x243490a8edb))))))

/-- A part of `db6_10`. -/
def db6_10_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20cc82d)
      (.leaf 0x1660596964c54413e02ab0aa2)) (.leaf 0x86dcec7)) (.fork (.leaf 0x8bb4891)
      (.leaf 0x3b80c60228011b))) (.fork (.fork (.fork (.leaf 0x90f643b) (.leaf 0xb3e))
      (.leaf 0x243b54ed51d)) (.fork (.leaf 0xbd9)
      (.leaf 0x90f62ed59e166448cd031318489d221c826207881c1f980a5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40c502f) (.leaf 0x31b889d206808f)) (.leaf 0x152145650e3)) (.fork (.leaf 0x2425)
      (.leaf 0x243d90d62ff31c4a81))) (.fork (.fork (.leaf 0x2fcc831) (.leaf 0x48a92204858953))
      (.fork (.leaf 0x4534d09) (.leaf 0x487921c4869218))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31f8c7c31e8c78) (.leaf 0x43a8cff3180a80227482e)) (.leaf 0x16654094fad)) (.fork
      (.leaf 0x4564949) (.leaf 0x8bfa2f48ba8ed1))) (.fork (.fork (.leaf 0x129b046c08f)
      (.leaf 0x121e4378f9e2f7881b)) (.fork (.leaf 0x167531c4bf3)
      (.leaf 0x90e22ea8ba21b83b4cdbb2ce0894)))) (.fork (.fork (.fork (.fork (.leaf 0x4f4d3d1)
      (.leaf 0x115b)) (.leaf 0x48cd21f)) (.fork (.leaf 0x117f2cfca87)
      (.leaf 0x24388be0db92ce0888))) (.fork (.fork (.leaf 0x489c829) (.leaf 0x24388be21b836e4b38))
      (.fork (.leaf 0x86f4dbf) (.leaf 0x165654593d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a00a7e29f0a7a) (.leaf 0x59856525941230451500a33f4aac24f882f)) (.leaf 0x4a4500f))
      (.fork (.leaf 0x3ec493f) (.leaf 0xa8e2a10a7a29c0a5c))) (.fork (.fork (.leaf 0x100f044c07b)
      (.leaf 0x86be1a5)) (.fork (.leaf 0x4a44c51) (.leaf 0x21b886d8dbd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45d516f) (.leaf 0x115f)) (.leaf 0x4585145)) (.fork (.leaf 0xfa32a8ca7b)
      (.leaf 0x90d642b31e8c61))) (.fork (.fork (.leaf 0x403c891) (.leaf 0x40790144028cfd29f893e))
      (.fork (.leaf 0x12a53694d0f) (.leaf 0x8bdc139))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3b30eca3b20ec6) (.leaf 0x12844510ed13b24dbe2974894222011b)) (.leaf 0x243540c5019))
      (.fork (.leaf 0x4afc955) (.leaf 0xb33))) (.fork (.fork (.leaf 0x3fc0eb)
      (.leaf 0x4a911644090c64)) (.fork (.leaf 0x243d31f4c61) (.leaf 0x242b36ecc492f88833)))) (.fork
      (.fork (.fork (.fork (.leaf 0x59ed679) (.leaf 0xbec)) (.leaf 0x21bf4afd289)) (.fork
      (.leaf 0x166f2cbcaad) (.leaf 0xd143448d0e04ec08f))) (.fork (.fork (.leaf 0x151d2274825)
      (.leaf 0x21be86d21aa3b1c88c)) (.fork (.leaf 0x10e5) (.leaf 0x4a61018317089f))))))

/-- A part of `db6_10`. -/
def db6_10_43 : Bank ℕ :=
  .fork db6_10_41 db6_10_42

/-- A part of `db6_10`. -/
def db6_10_44 : Bank ℕ :=
  .fork db6_10_40 db6_10_43

/-- A part of `db6_10`. -/
def db6_10_45 : Bank ℕ :=
  .fork db6_10_37 db6_10_44

/-- A part of `db6_10`. -/
def db6_10_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098)
      (.leaf 0x548516045610ed3420be32a10954)) (.leaf 0x4564edb)) (.fork (.leaf 0x1657224c833)
      (.leaf 0x22fe8bd22ea3b44896))) (.fork (.fork (.fork (.leaf 0x207481ca07081ba06c)
      (.leaf 0x953)) (.leaf 0x22f94aed28f)) (.fork (.leaf 0x86dcb3f) (.leaf 0x243d457c13b))))
      (.fork (.fork (.fork (.fork (.leaf 0x3b4ced1) (.leaf 0x100e36f8cfe2a10a5d2274895))
      (.leaf 0x40ed027)) (.fork (.leaf 0x1537) (.leaf 0x2a0007b))) (.fork (.fork
      (.leaf 0x21ad04c4107) (.leaf 0x4ae917a40e8c7a)) (.fork (.leaf 0x3444cfd)
      (.leaf 0x9482518944))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a78a9c2a68a98)
      (.leaf 0x10f131b8bed2a1489d209081e)) (.leaf 0x4aed03b)) (.fork (.leaf 0x403c93f)
      (.leaf 0x122a43a8831))) (.fork (.fork (.leaf 0x103104c407d) (.leaf 0x908e2eb)) (.fork
      (.leaf 0x13c93124bdb) (.leaf 0x3eb0d123440d052fb082d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4875219) (.leaf 0x106)) (.leaf 0x21b345d514b)) (.fork (.leaf 0x401ca7b)
      (.leaf 0x90f643590ad28f))) (.fork (.fork (.leaf 0x102d) (.leaf 0x45791544528d072a20948))
      (.fork (.leaf 0x12b936e4d0f) (.leaf 0x4faca9f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x223488b) (.leaf 0x117a31e4be32a1489d20bc826)) (.leaf 0x8bdced3)) (.fork
      (.leaf 0x2a3c94f) (.leaf 0xa7f))) (.fork (.fork (.leaf 0x26940e1) (.leaf 0x24235995661))
      (.fork (.leaf 0x4024c49) (.leaf 0x5980aae2ab0894223088a22200ad)))) (.fork (.fork (.fork
      (.fork (.leaf 0x10de43710da43610d6) (.leaf 0x89d1f9c08f)) (.leaf 0x153f45ed0e9)) (.fork
      (.leaf 0xbe32a8ca5d) (.leaf
      (words [0x51251c7e7046c091, 0xcea23424c732a049, 0xfd03140750153b4, 0x445bd167457513e4,
      0x58814204e49f926, 0x2])))) (.fork (.fork (.leaf 0x20a47ed) (.leaf 0x59595164f58ed6)) (.fork
      (.leaf 0x11653694d05) (.leaf 0x59596545949650))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3424d05) (.leaf 0x4ac523036fca8f2274127)) (.leaf 0x1cbf40fcfe1)) (.fork
      (.leaf 0x4884951) (.leaf 0x91d))) (.fork (.fork (.leaf 0x2bc09b)
      (.leaf 0x122c43b0fac2fb082d)) (.fork (.leaf 0x77a4c6b)
      (.leaf 0x908e2fd86f0ec736ecdaf2ce411b)))) (.fork (.fork (.fork (.fork (.leaf 0x4ffd3f9)
      (.leaf 0xedb)) (.leaf 0x48b5223)) (.fork (.leaf 0x127f2bfca91)
      (.leaf 0x243d4af929e4a6903a3b68139046c07b))) (.fork (.fork (.leaf 0x48c4833)
      (.leaf 0x13804b8124)) (.fork (.leaf 0x8bdcdbb) (.leaf 0x115c4520d072a18946))))))

/-- A part of `db6_10`. -/
def db6_10_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fb47e7) (.leaf 0x10f243c0f973420945))
      (.leaf 0x5934ecd)) (.fork (.leaf 0x2244887) (.leaf 0x3450a94255008f))) (.fork (.fork (.fork
      (.leaf 0x8bfe2f9) (.leaf 0x10d9)) (.leaf 0x59ed3fb)) (.fork (.leaf 0x358cbad)
      (.leaf 0x243d251407b)))) (.fork (.fork (.fork (.fork (.leaf 0x10164051012404100e)
      (.leaf 0x2cb8a912a0089d)) (.leaf 0x43850dd)) (.fork (.leaf 0x7cec9b5) (.leaf 0xdbe2cf8139)))
      (.fork (.fork (.leaf 0x2a247d9) (.leaf 0x10f043990dc3420945)) (.fork (.leaf 0x103f36fccfd)
      (.leaf 0xed43b48ed0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fccbed) (.leaf 0x12f))
      (.leaf 0x153b40fcfa9)) (.fork (.leaf 0x11212684947) (.leaf 0x115e455114a341c948))) (.fork
      (.fork (.leaf 0x1221029408f) (.leaf 0x8e021007a)) (.fork (.leaf 0x153931e4be3)
      (.leaf 0x86d8dbd)))) (.fork (.fork (.fork (.fork (.leaf 0x12aa4aa12a64a912a2)
      (.leaf 0x13c62a7ca9a)) (.leaf 0x243545d515d)) (.fork (.leaf 0x10e12a8ca87)
      (.leaf 0x242b54a15264fe93f04888edc3194c612f8c94f049c08f))) (.fork (.fork (.leaf 0x456489d)
      (.leaf 0x242a8baa1aa3694b2a)) (.fork (.leaf 0x207f36ecd83) (.leaf 0x48c10f03ec082d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x254494f)
      (.leaf 0x123031b8bec2a1489d20bc7ec)) (.leaf 0x4864f97)) (.fork (.leaf 0x3424949)
      (.leaf 0xd63))) (.fork (.fork (.leaf 0x3b34109) (.leaf 0x8be61b9)) (.fork (.leaf 0x459cc67)
      (.leaf 0x12864518ec62a00950223408f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1160457915c4569158) (.leaf 0xa9f253c89d)) (.leaf 0x167f45f50f1)) (.fork
      (.leaf 0x3b5ca77) (.leaf 0x90f64358bf92bb4ac0dbb2a00944))) (.fork (.fork (.leaf 0x3e7481f)
      (.leaf 0x206c7cb1dec72b0c73)) (.fork (.leaf 0x4a2cd15) (.leaf 0x45ec13b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36c4daf) (.leaf 0xd0831e8a8f2274125)) (.leaf 0x408500f)) (.fork
      (.leaf 0x4a4c951) (.leaf 0x10db))) (.fork (.fork (.leaf 0x1647041c0ad)
      (.leaf 0x4a511544050ed43150891)) (.fork (.leaf 0x22ed31bcc53) (.leaf 0x36ecb39)))) (.fork
      (.fork (.fork (.fork (.leaf 0x595d653) (.leaf 0x10f1)) (.leaf 0x4a3d289)) (.fork
      (.leaf 0x13f12cc4a9b) (.leaf 0x4a8129e3b78ed13b34c60317489d))) (.fork (.fork
      (.leaf 0x13c7221c819) (.leaf 0x4fe93f04f9881a)) (.fork (.leaf 0xfa1)
      (.leaf 0x5420be22274825))))))

/-- A part of `db6_10`. -/
def db6_10_48 : Bank ℕ :=
  .fork db6_10_46 db6_10_47

/-- A part of `db6_10`. -/
def db6_10_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x45c103031bca5d))
      (.leaf 0x4a3ced1)) (.fork (.leaf 0x1ca3) (.leaf 0x243c90ca4283b7489e))) (.fork (.fork (.fork
      (.leaf 0x22ea8ba22e68b922e2) (.leaf 0x93f)) (.leaf 0x24354ac52a1)) (.fork (.leaf 0x90fcb3f)
      (.leaf 0x243d2544945)))) (.fork (.fork (.fork (.fork (.leaf 0xfa83e98fa43e88fa0)
      (.leaf 0x48c089d)) (.leaf 0x4a3d155)) (.fork (.leaf 0x26fc9a1) (.leaf 0xecc2230107))) (.fork
      (.fork (.leaf 0x4bc125) (.leaf 0xfae3e90f9a33f093b)) (.fork (.leaf 0x4054cff)
      (.leaf 0x2f90be2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ca8b282c98b24)
      (.leaf 0x12302a1489d1fb4139)) (.leaf 0x13db407cf97)) (.fork (.leaf 0x437c949)
      (.leaf 0x43c90e84378945))) (.fork (.fork (.leaf 0x1145041c087) (.leaf 0x8bf62ed)) (.fork
      (.leaf 0x2fb4be3) (.leaf 0x13e643c50303eb4dbe36e4d052fcca87251082d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x128c4a292884a19284) (.leaf 0x13d3)) (.leaf 0x22f945e5151)) (.fork
      (.leaf 0x102b2c9ca81) (.leaf 0x243d90d52b0))) (.fork (.fork (.leaf 0x43c4833)
      (.leaf 0x4f713d24f20a9a)) (.fork (.leaf 0x549cda7) (.leaf 0x4fc4c71)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x24f493b) (.leaf 0x12302fb0be32a1482f20907ed))
      (.leaf 0x43b4fad)) (.fork (.leaf 0x26b4923) (.leaf 0x8a1))) (.fork (.fork (.leaf 0x31ac127)
      (.leaf 0x81bdded)) (.fork (.leaf 0x436cbdb) (.leaf 0xc472fccbe2227488d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43cd0f1) (.leaf 0x2fb089d20b8825)) (.leaf 0x1661457d0eb)) (.fork
      (.leaf 0xc7b2cfca63) (.leaf 0x49fcdbb31ec95104ec091))) (.fork (.fork (.leaf 0x36d47ed)
      (.leaf 0x59d15344fd0db4)) (.fork (.leaf 0x4884d0f) (.leaf 0x3e9407d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3608d8035f8d7c) (.leaf 0x10303b50ed036b8da72a1089d))
      (.leaf 0x21af40c5005)) (.fork (.leaf 0x12652694951) (.leaf 0x9b7))) (.fork (.fork
      (.leaf 0x13f904e4099) (.leaf 0x49a912a3fa8eaa)) (.fork (.leaf 0x21a7319cc49)
      (.leaf 0x36ecdaa36a0b39)))) (.fork (.fork (.fork (.fork (.leaf 0x549d525) (.leaf 0xed3))
      (.leaf 0x16514a3d233)) (.fork (.leaf 0x12b92ce4a8f) (.leaf 0x4a7914c403cede341c89d))) (.fork
      (.fork (.leaf 0x4a7c89f) (.leaf 0x40f903440a8940)) (.fork (.leaf 0x90d4db3)
      (.leaf 0xc7831b8c64))))))

/-- A part of `db6_10`. -/
def db6_10_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c883020b882c) (.leaf 0x165b3124bf3))
      (.leaf 0x86a4ecd)) (.fork (.leaf 0x86e4887) (.leaf 0x3b58c562258111))) (.fork (.fork (.fork
      (.leaf 0x243e90f243a90e2436) (.leaf 0xcfc)) (.leaf 0x242b54ad51d)) (.fork
      (.leaf 0xdb331ccbad) (.leaf 0x48ccfac3b48bec2a04944227482d20780a5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x40ad027) (.leaf 0x31b889d20bc08f)) (.leaf 0x151d457d0e1)) (.fork
      (.leaf 0x22f1) (.leaf 0x2a3c13b))) (.fork (.fork (.leaf 0x2cac7d9)
      (.leaf 0x1230489921c3448951)) (.fork (.leaf 0x4514d07) (.leaf 0x43c90f043b10ea))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31d0c7231c0c6e) (.leaf 0xdbf369ccfd2a1ca5d))
      (.leaf 0x1661407cfb1)) (.fork (.leaf 0x456c945) (.leaf 0x72d8ea3))) (.fork (.fork
      (.leaf 0x128f044c08f) (.leaf 0x121e4378f9e2f78819)) (.fork (.leaf 0x166b319cbf3)
      (.leaf 0x22fc3b44dbb2cfca5d2240887046c107)))) (.fork (.fork (.fork (.fork (.leaf 0x4aed2b9)
      (.leaf 0xa85)) (.leaf 0x45e516f)) (.fork (.leaf 0x11672c9ca87) (.leaf 0x15123184be220940a5)))
      (.fork (.fork (.leaf 0x4884825) (.leaf 0x24328bca1b236c4b32)) (.fork (.leaf 0x86dcdbf)
      (.leaf 0x3eb8fa433f093d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2988a5c)
      (.leaf 0x21b62a14952227488c22287e7)) (.leaf 0x4a3d011)) (.fork (.leaf 0x3e9c93f)
      (.leaf 0x36ccc73))) (.fork (.fork (.leaf 0x1007041c07b) (.leaf 0x90fe1b7)) (.fork
      (.leaf 0x4a1cc47) (.leaf 0x12863b1888d)))) (.fork (.fork (.fork (.fork (.leaf 0x45ad167)
      (.leaf 0x101f)) (.leaf 0x456d145)) (.fork (.leaf 0xf972a6ca81)
      (.leaf 0x243d90d52be4a11226488114e4510d122a3ca872a00946))) (.fork (.fork (.leaf 0x402c88d)
      (.leaf 0x40690104018cfd29e893a)) (.fork (.leaf 0x4a64d15) (.leaf 0x54ec13b))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3a94e9f) (.leaf 0x123036f8c602a3889d)) (.leaf 0x22fd40fd015))
      (.fork (.leaf 0x4ad4955) (.leaf 0xee1))) (.fork (.fork (.leaf 0x167904e40ad)
      (.leaf 0x4a811604080ee0318089d)) (.fork (.leaf 0x243531c4c61)
      (.leaf 0x12b036eca5d20c883020987e7)))) (.fork (.fork (.fork (.fork (.leaf 0x59d5671)
      (.leaf 0x1647)) (.leaf 0x21b34acd28d)) (.fork (.leaf 0x594caaf) (.leaf 0x90f52b1))) (.fork
      (.fork (.leaf 0x150d2234825) (.leaf 0x21b886ba1a43b1c886)) (.fork (.leaf 0x4064edd)
      (.leaf 0x2550952251493e))))))

/-- A part of `db6_10`. -/
def db6_10_51 : Bank ℕ :=
  .fork db6_10_49 db6_10_50

/-- A part of `db6_10`. -/
def db6_10_52 : Bank ℕ :=
  .fork db6_10_48 db6_10_51

/-- A part of `db6_10`. -/
def db6_10_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de)
      (.leaf 0x129e4a7115e4570edb317089d)) (.leaf 0x4994ea5)) (.fork (.leaf 0x59ac833)
      (.leaf 0x243a90c24263b6c89c))) (.fork (.fork (.fork (.leaf 0x86ce1af) (.leaf 0x825))
      (.leaf 0x24234aad29b)) (.fork (.leaf 0x8bdcb39) (.leaf 0x90f413b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b7cedb) (.leaf 0x8bf0ed036b8c79)) (.leaf 0x48c50eb)) (.fork (.leaf 0x1663)
      (.leaf 0xd14255008f))) (.fork (.fork (.leaf 0x2423049c11b) (.leaf 0x82e209081a)) (.fork
      (.leaf 0xfff35fccfd) (.leaf 0xaa62a90aa2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2aa0aa62a90aa2) (.leaf 0x48c0bed2a1489d04e411b)) (.leaf 0x3ea4f97)) (.fork
      (.leaf 0x40c493d) (.leaf 0x129e457901e3b7889d))) (.fork (.fork (.leaf 0x10eb02b4087)
      (.leaf 0x90f62f7)) (.fork (.leaf 0x13e7319cbdb) (.leaf 0x59e13fb45f917a43c4dbe36f0d05))))
      (.fork (.fork (.fork (.fork (.leaf 0x48c522d) (.leaf 0x2431)) (.leaf 0x21bd45f514b)) (.fork
      (.leaf 0x405ca81) (.leaf 0x243d90d642b4ac0c60))) (.fork (.fork (.leaf 0x4384823)
      (.leaf 0x4a792944a28d0f2a48952)) (.fork (.leaf 0x4f9cda7) (.leaf 0x4f4cc53)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x228089e227089a) (.leaf 0x48c122c2a1489d20947ec))
      (.leaf 0x90f4edf)) (.fork (.leaf 0x2f74923) (.leaf 0x2a7481d))) (.fork (.fork
      (.leaf 0x2a0407d) (.leaf 0x243b59fd661)) (.fork (.leaf 0x4084c61) (.leaf 0x311c89e22280af))))
      (.fork (.fork (.fork (.fork (.leaf 0x439d0e3) (.leaf 0x43c90ed2ab489d))
      (.leaf 0x164b452d0f3)) (.fork (.leaf 0x3184a63) (.leaf 0x90f64358bfe1a731b8a81))) (.fork
      (.fork (.leaf 0x222c7ed) (.leaf 0x59915244f90da4)) (.fork (.leaf 0x117936e4d05)
      (.leaf 0x8bfa2fc8be22f6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3454d11)
      (.leaf 0x12b94a98950)) (.leaf 0x207140c4fff)) (.fork (.leaf 0x48cc953) (.leaf 0xbe7))) (.fork
      (.fork (.leaf 0x13dd047409b) (.leaf 0x123243c8fb22fc882f)) (.fork (.leaf 0x81d4c73)
      (.leaf 0x86f517a45e114b)))) (.fork (.fork (.fork (.fork (.leaf 0x547551b) (.leaf 0xed0))
      (.leaf 0x15294aad227)) (.fork (.leaf 0x4a74a91) (.leaf 0x90f52b14a8529e3b44d152cfc08f)))
      (.fork (.fork (.leaf 0x4a3c893) (.leaf 0xdba36c0da6)) (.fork (.leaf 0x908cdab)
      (.leaf 0x1660595964c))))))

/-- A part of `db6_10`. -/
def db6_10_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a08262090822)
      (.leaf 0x12202f88a872090822)) (.leaf 0x3afceab)) (.fork (.leaf 0x86b4887)
      (.leaf 0x2fc8ab220c80ad))) (.fork (.fork (.fork (.leaf 0x243490ca43090ba42c) (.leaf 0xfa6))
      (.leaf 0x591d507)) (.fork (.leaf 0x3154bad) (.leaf 0x16785990daf36a0da6)))) (.fork (.fork
      (.fork (.fork (.leaf 0x407501b) (.leaf 0x3454a87227481a)) (.leaf 0x43c50e1)) (.fork
      (.leaf 0x21a3) (.leaf 0x90d62f536d0b2e))) (.fork (.fork (.leaf 0xa9f206c7d9)
      (.leaf 0x43a90e04358949)) (.fork (.leaf 0x4384d09) (.leaf 0x3ec8fb03eb8fac))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3184c5b) (.leaf 0x1531)) (.leaf 0x1657405cfaf)) (.fork
      (.leaf 0x113f26fc947) (.leaf 0x9088da9))) (.fork (.fork (.leaf 0x126b03ac091)
      (.leaf 0x3440d0633f07e7)) (.fork (.leaf 0x1657314cbf3) (.leaf 0x8bf103036ecc6f2240131))))
      (.fork (.fork (.fork (.fork (.leaf 0x12b44ac92b04ab92ac) (.leaf 0x2510099))
      (.leaf 0x243b45ed15d)) (.fork (.leaf 0x4514a87) (.leaf 0x90f52b131ec11b))) (.fork (.fork
      (.leaf 0x116d) (.leaf 0x242e8bba1ae36bcb2e)) (.fork (.leaf 0x86b4db1)
      (.leaf 0x12be45f903e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26909a2268099e)
      (.leaf 0x59815082ab0a9f)) (.leaf 0x48a4fa9)) (.fork (.leaf 0x251493b) (.leaf 0xc55))) (.fork
      (.fork (.leaf 0xfad02b407b) (.leaf 0x90ae1ab)) (.fork (.leaf 0x488cbe3)
      (.leaf 0x100729f0107)))) (.fork (.fork (.fork (.fork (.leaf 0x458515f) (.leaf 0x88d))
      (.leaf 0x206f45bd13d)) (.fork (.leaf 0x2cf4a77) (.leaf 0x90f64358bf8a802540944))) (.fork
      (.fork (.leaf 0xffb) (.leaf 0x227889422287e7)) (.fork (.leaf 0x4a64d0f) (.leaf 0x5424109)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36ecdb9)
      (.leaf 0x153a48c0ec731e0c602a4489d221808f)) (.leaf 0x22ed40c5015)) (.fork (.leaf 0x4a64951)
      (.leaf 0xa95))) (.fork (.fork (.leaf 0x165d04740af) (.leaf 0x4a3914e4038895)) (.fork
      (.leaf 0x242331acc5d) (.leaf 0x829)))) (.fork (.fork (.fork (.fork
      (.leaf 0x166a59a16665991662) (.leaf 0xac)) (.leaf 0x4a8528d)) (.fork (.leaf 0x5474aa5)
      (.leaf 0x90f52b14a78ed1))) (.fork (.fork (.leaf 0x4f9c81b) (.leaf 0x59f967459a8832)) (.fork
      (.leaf 0x4014ecd) (.leaf 0x12333eb0ed22fb0a81251089d20b481e))))))

/-- A part of `db6_10`. -/
def db6_10_55 : Bank ℕ :=
  .fork db6_10_53 db6_10_54

/-- A part of `db6_10`. -/
def db6_10_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e)
      (.leaf 0x59855304fc122c45e916643b103a40c0edd36bcdaa3454cfd2fb094f2510832)) (.leaf 0x5424ec9))
      (.fork (.leaf 0x8144891) (.leaf 0xa76))) (.fork (.fork (.fork (.leaf 0x8bd62ef)
      (.leaf 0x1227)) (.leaf 0x243d4af52a1)) (.fork (.leaf 0x3404bad) (.leaf 0x90f4d123438945))))
      (.fork (.fork (.fork (.fork (.leaf 0x3fd4ff3) (.leaf 0x36fcb3f2274127)) (.leaf 0x4a85159))
      (.fork (.leaf 0x26fc9ab) (.leaf 0xed03140890))) (.fork (.fork (.leaf 0x99f)
      (.leaf 0xfb03e98f9c33f893d)) (.fork (.leaf 0x4084cff) (.leaf 0xc603170c5a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2eb0ba6) (.leaf 0x36c413b)) (.leaf 0x13fd40f4f9f)) (.fork
      (.leaf 0x43a4949) (.leaf 0x1f2c77b0c73))) (.fork (.fork (.leaf 0x1167049c087)
      (.leaf 0x90e6423)) (.fork (.leaf 0x1513314cbe5) (.leaf 0x4a292844010b3f2a0094e251008f))))
      (.fork (.fork (.fork (.fork (.leaf 0x12a04a7929c4a69298) (.leaf 0x114d))
      (.leaf 0x2423459d15b)) (.fork (.leaf 0x103f2cfca7d) (.leaf 0x90f642a))) (.fork (.fork
      (.leaf 0x452c88d) (.leaf 0x59696505918aac)) (.fork (.leaf 0x35fcd61)
      (.leaf 0x2a38a8429e8a5c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x251c945)
      (.leaf 0x45e917036a8c6e2a049542548946)) (.leaf 0x455d00f)) (.fork (.leaf 0x315c923)
      (.leaf 0xd01))) (.fork (.fork (.leaf 0x36ac127) (.leaf 0x8b961a5)) (.fork (.leaf 0x4524c49)
      (.leaf 0xc47227488d)))) (.fork (.fork (.fork (.fork (.leaf 0x452d147)
      (.leaf 0x2fb0a852274825)) (.leaf 0x165d45850f3)) (.fork (.leaf 0x2a54a77)
      (.leaf 0x90f64358bfe1aa))) (.fork (.fork (.leaf 0x3b7c89f) (.leaf 0x3af0eb23aa0e9e)) (.fork
      (.leaf 0x48b4d0f) (.leaf 0x4514107))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36acda5)
      (.leaf 0x1230369c89d)) (.leaf 0x21bd40fd00b)) (.fork (.leaf 0x4a24951) (.leaf 0xc75))) (.fork
      (.fork (.leaf 0x151d04740a5) (.leaf 0x4a2914a4028eca3128887)) (.fork (.leaf 0x21b731e4c49)
      (.leaf 0xdbb2ce49441f9c08f)))) (.fork (.fork (.fork (.fork (.leaf 0x5925647) (.leaf 0x1651))
      (.leaf 0x166f4ac522b)) (.fork (.leaf 0x4f1ca99) (.leaf 0x243d4ac52a14a78ed1223408f))) (.fork
      (.fork (.leaf 0x12b7) (.leaf 0x4ae12ae4a9094e)) (.fork (.leaf 0x36ecda7)
      (.leaf 0x243490a8edd))))))

/-- A part of `db6_10`. -/
def db6_10_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20cc82f)
      (.leaf 0x16784fe0c793144be32ce0888)) (.leaf 0x86f4ecd)) (.fork (.leaf 0x908c89f)
      (.leaf 0x36d0c742cd012f))) (.fork (.fork (.fork (.leaf 0x20a40a5) (.leaf 0xb39))
      (.leaf 0x5975649)) (.fork (.leaf 0x3b44c51) (.leaf 0x22ed59bd66036b8131)))) (.fork (.fork
      (.fork (.fork (.leaf 0x103e40f103a40e1036) (.leaf 0xc6f227481b)) (.leaf 0x1525459d0e1))
      (.fork (.leaf 0x2437) (.leaf 0x207f45fd03f36ecd7c3578cfd2544947))) (.fork (.fork
      (.leaf 0x33fc7ed) (.leaf 0x59215084f20ec8)) (.fork (.leaf 0x455cd09)
      (.leaf 0x48c923048b122a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3400cfe33f0cfa)
      (.leaf 0x4ac123036c0daf369c89d)) (.leaf 0x167140c4faf)) (.fork (.leaf 0x45c4947)
      (.leaf 0x22f68bb0ed5))) (.fork (.fork (.leaf 0x12b104c4091) (.leaf 0x12264398fa62f98823))
      (.fork (.leaf 0x727cc61) (.leaf 0x86f61aa40fd03140210043b1c88c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f9d3e5) (.leaf 0x1158)) (.leaf 0x13dd4a65219)) (.fork (.leaf 0x121f2a7ca91)
      (.leaf 0x94f028c08f))) (.fork (.fork (.leaf 0x48ac82d) (.leaf 0x24388be21b836ecb38)) (.fork
      (.leaf 0x8ba4da9) (.leaf 0x468106)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a04a7d) (.leaf 0x22f88bd929745e901536f0a8120bc8261f9c091)) (.leaf 0x4a6501b))
      (.fork (.leaf 0xfe926a493b) (.leaf 0x48790de3e7881b))) (.fork (.fork (.leaf 0x101b046c07b)
      (.leaf 0x86f61ad)) (.fork (.leaf 0x4a6cc5b) (.leaf 0x86e4107)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45ed179) (.leaf 0x11b)) (.leaf 0x21a745a5145)) (.fork (.leaf 0xfa92a94a81)
      (.leaf 0x243d90d52b04a512924a3928404e407d))) (.fork (.fork (.leaf 0x4054895)
      (.leaf 0x406100e4010cff)) (.fork (.leaf 0x12ab369cd15) (.leaf 0x31aca63))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3b34ec7) (.leaf 0x24224a4900e36f8cfe2a10a5d2274895))
      (.leaf 0x243340d501f)) (.fork (.leaf 0x1505) (.leaf 0xb26))) (.fork (.fork (.leaf 0x3f40f3)
      (.leaf 0x4aa916a40a8c6a)) (.fork (.leaf 0x31ecc67) (.leaf 0x8262090822)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1cbe72f1cba72e1cb6) (.leaf 0x10df)) (.leaf 0x4a8528f)) (.fork
      (.leaf 0x167f2cfcaaf) (.leaf 0x243d4aeca8104ec08f))) (.fork (.fork (.leaf 0x54e4823)
      (.leaf 0x21be86d21aa3b2488c)) (.fork (.leaf 0x4514ec7) (.leaf 0x4864c492f8c833))))))

/-- A part of `db6_10`. -/
def db6_10_58 : Bank ℕ :=
  .fork db6_10_56 db6_10_57

/-- A part of `db6_10`. -/
def db6_10_59 : Bank ℕ :=
  .fork db6_10_55 db6_10_58

/-- A part of `db6_10`. -/
def db6_10_60 : Bank ℕ :=
  .fork db6_10_52 db6_10_59

/-- A part of `db6_10`. -/
def db6_10_61 : Bank ℕ :=
  .fork db6_10_45 db6_10_60

/-- A part of `db6_10`. -/
def db6_10_62 : Bank ℕ :=
  .fork db6_10_30 db6_10_61

/-- The clauses of the refutation of the board 6_10. -/
def db6_10 : Bank ℕ :=
  db6_10_62

end RACatalog.S4N0.RA2963
