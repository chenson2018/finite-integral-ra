/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_11 of $2963_{3013}$

The board of the chart 11 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db6_11.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_11. -/
def board6_11 : Board :=
  ⟨32,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0x84420828318c6318, 0x7bdef7bdeb5ad6b5,
        0xf7bdef7bdef7bdef, 0xeb5ad6b588410448, 0xdef7bdef7bdef7bd, 0x88208888f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0xeb5ad6b584111088, 0xdef7bdef7bdef7bd,
        0x82221048f7bdef7b, 0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0x894912906d6b5ad0,
        0x4420bdef7bde4210, 0xad6b5ad0f7bdef78, 0x2108f7bde422420c, 0x11082213def7bdef,
        0xe4224114ad6b5ad0, 0xdef790847bdef7bd, 0x2d6b5ad02104420b, 0x7bde110829483292,
        0xf7bdef7908423def, 0xe1064844ad6b5ad0, 0xdef784420884f7bd, 0xad6b5ad0f7bc8423,
        0x1082f7bde08a4844, 0x4211ef7bdef78841, 0x1f785ef23def7bc6, 0xffffffffffff2104,
        0x3def7bc6ffffffff, 0xffff20822f789ef2, 0xffffffffffffffff, 0x4f789ef23def7bc6,
        0xffffffffffff1044, 0x3def7bc6ffffffff, 0xffff08884f785ef2, 0xffffffffffffffff,
        0xf113de47bdef7bc6, 0xffffffff9041ffff, 0xbdef7bc6ffffffff, 0x8822fffff213de47,
        0xffffffffffffffff, 0xf20bde47bdef7bc6, 0xffffffff8444ffff, 0xbdef7bc6ffffffff,
        0xfffffffff113c8f7, 0xffffffffffffc820, 0xf213c8f7bdef7bc6, 0xffffc4117fffffff,
        0xbdef7bc6ffffffff, 0x7ffffffff20bc8f7, 0xffffffffffffc222, 0xff791ef0bdef7bc6,
        0x84107fffffffffff, 0x3def7bc6fffffffc, 0xffffffffff791ef1, 0xfffffffc8208bfff,
        0xff791ef13def7bc6, 0x41113fffffffffff, 0xbdef7bc6fffffffc, 0xffffffffff791ef0,
        0xfffffffc22213fff, 0xff23c227bdef7bc6, 0xffffffffffffffff, 0xbdef7bc6fffe4107,
        0xffffffffff23c427, 0xfffe208bffffffff, 0xff23c417bdef7bc6, 0xffffffffffffffff,
        0xbdef7bc6fffe1113, 0xfffffffff47bc227, 0x2083ffffffffffff, 0xf47bc427bdef7bc6,
        0xffffffffffffffff, 0xbdef7bc61045ffff, 0xfffffffff47bc417, 0x889ffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0xf20000000000, 0x0, 0x0, 0x70c00, 0x0, 0x380c0000000000, 0x0, 0x0, 0x3c00040, 0x0,
        0x1c00018000000000, 0x0, 0x0, 0xe0000180])⟩

/-- A part of `db6_11`. -/
def db6_11_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f007a) (.leaf 0x8186045)) (.fork
      (.leaf 0x152f31bcbe3) (.leaf
      (words [0xa4247484420900a3, 0x4a6326f89b426b09, 0x3b8d5e2fe4be32eb, 0xc588961e53f94f45,
      0x8b65d1165c58b962, 0x718f963318c66301, 0x7279c947235b5c68, 0x8bf5ca8])))) (.fork (.fork
      (.leaf 0x318489f) (.leaf 0x48e40b9)) (.leaf 0x1a07541d4cb))) (.fork (.fork (.fork
      (.leaf 0x6c8db1f) (.leaf 0x77d9dec7788ead)) (.fork (.leaf 0x1cb736e4d61)
      (.leaf 0x22fc81e9de87781dde7278ed13a84daf357cc7a31c4aec2ba88aa))) (.fork (.fork
      (.leaf 0x1b2726ac99b) (.leaf 0xbf3)) (.leaf 0x2063689d9fd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3604d7d) (.leaf 0x3af0eb23aa0e9e2edc7f0)) (.fork (.leaf 0x77b4c71)
      (.leaf 0xed131247f7))) (.fork (.fork (.leaf 0x7214889)
      (.leaf 0x81e2064815204a7759dcc7268ec236bcd8235acc5b26cc7ce)) (.leaf 0x1ca75e9575d))) (.fork
      (.fork (.fork (.leaf 0x10f502dc087) (.leaf 0x207154e9526540950053e80b9)) (.leaf 0x72fcea3))
      (.fork (.fork (.leaf 0x629cae9)
      (.leaf 0x1b4267c98f8636977d59014f435fcd6c301cbe326ac99f2668982)) (.leaf 0x7c95de5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2a04a7d) (.leaf 0x5d816205380ea0358099f)) (.fork
      (.leaf 0x18f531c4c07) (.leaf 0x22e881f20567cb9f2c7c55c8a3b44d6131f8c7c314cae222f00a3)))
      (.fork (.fork (.leaf 0x1649222482f) (.leaf 0x2c08ae4298c7d8)) (.leaf 0x1b2d58b561b))) (.fork
      (.fork (.fork (.leaf 0x20568152052814204e) (.leaf 0x112b)) (.fork (.leaf 0x3964e4f)
      (.leaf 0x8ae))) (.fork (.fork (.leaf 0x3a8cae5) (.leaf 0x17925448ed2)) (.leaf 0x7c25c89))))
      (.fork (.fork (.fork (.fork (.leaf 0x1606581160258015fe) (.leaf 0x3170c523120ba7)) (.fork
      (.leaf 0x13fb36fcd1f) (.leaf 0x3b44daf31c47f7))) (.fork (.fork (.leaf 0x4a3c94f) (.leaf
      (words [0xf626cc91d20b00af, 0xcbf82fa0be62edca, 0x198c5d3128c172fe, 0x736acd7635d4c7b3,
      0x7a45e1967a54e94d, 0xe9a1c63e98dc5ea9, 0x1f3668]))) (.leaf 0x1cbd63f58a5))) (.fork (.fork
      (.fork (.leaf 0x1a3104c40cd) (.leaf 0x3058c05297498a2110842)) (.leaf 0x18d3453d105)) (.fork
      (.fork (.leaf 0x2fdcba7) (.leaf 0x63698c604e412503540c102dc0a3)) (.leaf 0x77fddeb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22588942248890) (.leaf 0x90962e5)) (.fork
      (.leaf 0x178b312cbfb) (.leaf 0x22f586ce0738178d7f2c009c0))) (.fork (.fork (.leaf 0x45f48bd)
      (.leaf 0x6cac0d7)) (.leaf 0x2061546d4fb))) (.fork (.fork (.fork (.leaf 0x7735dcb)
      (.leaf 0x36f8c7e22f8139)) (.fork (.leaf 0x8114d7f)
      (.leaf 0x20547cb9f2c77f9dde7278ed13a84dbf36bcd6b357cc7f314ca62))) (.fork (.fork
      (.leaf 0x7c6c9b3) (.leaf 0x86edb7863718d236fcc7e31f0c17303499b)) (.leaf 0x1ded6dc5b29))))
      (.fork (.fork (.fork (.fork (.leaf 0x11564551152454114e) (.leaf 0x8121f087721c88311c888))
      (.fork (.leaf 0x81f4c7f) (.leaf 0x6d9d7ab))) (.fork (.fork (.leaf 0x22ef22bc891) (.leaf
      (words [0x1d22a08861f9c7d2, 0xbe42a889b326849, 0x698d6231acbf02fa, 0xc53794c73b18ea23,
      0x52a549952454194f, 0xe963e58e963458a9, 0x6d71a1c63a98e45d, 0x909e2e5819dcab])))
      (.leaf 0x21bb5eed789))) (.fork (.fork (.fork (.leaf 0x153b04ec0a5) (.leaf
      (words [0x7e31f0aec22f07ce, 0x4eab3a88ea036ecc, 0x2f9c947248ed13b3, 0x87cd9f1977a1dd77,
      0x7a81da0557ce9f3, 0x8bf6]))) (.leaf 0x205d3b84ec3)) (.fork (.fork (.leaf 0x725cae5) (.leaf
      (words [0xaa223083c1fdc7e6, 0xa5c26b091c22e88, 0x1f8c5c2e9caf22bb, 0xa35f8d7c35d0d5e3,
      0xedc3af8eb33aacda, 0x81cb46d998f86294, 0x7c61f087c11dec77, 0x3290a2070814a044, 0x24])))
      (.leaf 0x21b377d5dcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3040c0e3030c0a)
      (.leaf 0x586160e5810aaf)) (.fork (.leaf 0x1b513144c15) (.leaf 0x8140ebe360cb03))) (.fork
      (.fork (.leaf 0x62ec847) (.leaf 0x3aa0d682ba09a8)) (.leaf 0x18e75e9d743))) (.fork (.fork
      (.fork (.leaf 0x228411d) (.leaf 0xdb5)) (.leaf 0x6274ea5)) (.fork (.fork (.leaf 0x5484aa9)
      (.leaf 0x90fd7be5ee17a05e6953054995125420aa4)) (.leaf 0x21b572d5c89)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5e9d7a5) (.leaf 0x816204e8110d81)) (.fork (.leaf 0x62d4d75) (.leaf
      (words [0xba22988a52280858, 0x8c4c3058c0629748, 0x60cd7635b0c7a31a, 0x662717b83b44daf3,
      0xde67761cb86de18e, 0xea07881aa0627c99, 0x243f81])))) (.fork (.fork (.leaf 0x5de49b7)
      (.leaf 0x5e0177e5dd97745db176a59014f453a94e03b00d802fe4be326fc83a)) (.leaf 0x207563c58c3)))
      (.fork (.fork (.fork (.leaf 0x474109) (.leaf 0x5e8179e5e7179a)) (.leaf 0x5d9d4ed)) (.fork
      (.fork (.leaf 0x4a24c49) (.leaf 0x1f200c102dc0a3)) (.leaf 0x22eb7ca5f15))))))

/-- A part of `db6_11`. -/
def db6_11_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4825) (.leaf 0x22fd81f6057)) (.fork
      (.leaf 0x167b31ecbef) (.leaf
      (words [0xba22847f71f3c0a3, 0x8ba72b78a6324708, 0x6a8d7e35dcc5c312, 0x26270edc3b00eac3,
      0x42881118c062e98a, 0x90ca])))) (.fork (.fork (.leaf 0x208c7f1) (.leaf 0x58d40af))
      (.leaf 0x53cd4e9))) (.fork (.fork (.fork (.leaf 0x6dfdb79)
      (.leaf 0x22f88b422a88a0225888c2168850211883c20c8828)) (.fork (.leaf 0x1df736e4d6b)
      (.leaf 0x81b9f2a7c89dfc72b9caa7291ca23aacc7131acaec26b08ae))) (.fork (.fork (.leaf 0x72349a5)
      (.leaf 0x1b3b300c9b3)) (.leaf 0x1c856d1db23)))) (.fork (.fork (.fork (.fork (.leaf 0x3afcebd)
      (.leaf 0x5e017765db17622fe483a)) (.fork (.leaf 0x7cd4c73) (.leaf 0x17bc5ee97b8))) (.fork
      (.fork (.leaf 0x7c648a1) (.leaf
      (words [0x152bb099422787ce, 0xcd623580c603178c, 0xb74ecd3a94daf35a, 0x57729cb06d198d23,
      0x428818205e7cdddf, 0x2]))) (.leaf 0x5df5773))) (.fork (.fork (.fork (.leaf 0x13810304099)
      (.leaf 0x81c4ecd3afcc712ed8a6326cc7ce)) (.leaf 0x1f053b1ceb5)) (.fork (.fork (.leaf 0x1a19)
      (.leaf 0x5e0177d35fcd623010bb72c009ab261c0c1)) (.leaf 0x819dde7))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c08b002bf8afc) (.leaf 0x5e816605480ee0)) (.fork (.leaf 0x1a3b31ecc0d)
      (.leaf 0x1767))) (.fork (.fork (.leaf 0x17892224839) (.leaf 0x1ddc7720d692ba89aa))
      (.leaf 0x1f2b599d639))) (.fork (.fork (.fork (.leaf 0x21b486ca1b086ba1ac)
      (.leaf 0x20715eb97805df977a31c4bfc2fd8aa8298c8b3)) (.leaf 0x58aceab)) (.fork (.fork
      (.leaf 0x13c32bfca9f) (.leaf 0x1b3a36fcc032168854)) (.leaf 0x818dca9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x59fd67b) (.leaf 0x7271c927220d5f2b809a0)) (.fork (.leaf 0x58ecd83)
      (.leaf 0x31c083a1fdc7d9))) (.fork (.fork (.leaf 0x5814987) (.leaf
      (words [0xb72bd4ae226cc0d5, 0x4c7b3180c4a3060b, 0xb80ebe3600d6b358, 0xc7719b346ca18b43,
      0x204c8111dc]))) (.leaf 0x1f0f634d8b7))) (.fork (.fork (.fork (.leaf 0x1cb904e40df)
      (.leaf 0xc0e3030c0a)) (.leaf 0x189d4e85385)) (.fork (.fork (.leaf 0xed13144bb1)
      (.leaf 0x1b7031f8c78305cc04265898a22a884220e87f71f9c0b7)) (.leaf 0x7c6df05)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x257895c2568958) (.leaf 0x4fc92b245c903231c88b1))
      (.fork (.leaf 0x629cc03) (.leaf
      (words [0xf71f987d81f3c0a3, 0x889c225084620a07, 0xe9cafc2b7892322e, 0x13b24daa3124c022,
      0x50053e94e25370ee, 0x21dc872116665921, 0x20447c])))) (.fork (.fork (.leaf 0x53ac825)
      (.leaf 0x816c11b)) (.leaf 0x18a35895605))) (.fork (.fork (.fork (.leaf 0x7c35f0b)
      (.leaf 0xc57)) (.fork (.leaf 0x868cda5) (.leaf 0xc6f31a8125))) (.fork (.fork (.leaf 0x22f1)
      (.leaf 0x243f63f953e3b70eda31f8c7a3180c5e306cc03261c84e20f07f004e411b))
      (.leaf 0x20636da5b3f)))) (.fork (.fork (.fork (.fork (.leaf 0x14e453894e053794dc)
      (.leaf 0x81a1f2877a1ca8319c8a8)) (.fork (.leaf 0x3914d05)
      (.leaf 0x243290a21be86ca0757cd5df772ccedd36ecdaf314c894))) (.fork (.fork (.leaf 0xc1b265c923)
      (.leaf 0xc1a300899a1fc47e61f3c0d5)) (.leaf 0x6cc58b3))) (.fork (.fork (.fork
      (.leaf 0x17b104c40b9) (.leaf 0x207131809b3266c7ce)) (.leaf 0x4545011)) (.fork (.fork
      (.leaf 0x7c94af3) (.leaf 0x8bf0c6a314cc4c3068c062ff0be822e489f22187e71f487c8))
      (.leaf 0x24277795dd9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d0c7231c0c6e)
      (.leaf 0x6d19a066318ec6)) (.fork (.leaf 0x72a4c69) (.leaf 0xee13b44ec2360cc7231247f7)))
      (.fork (.fork (.leaf 0x6c9c855) (.leaf
      (words [0x65314c8a42250890, 0x9dcc7721dc47290c, 0x141f2c77b1de9773, 0x586be1ab81920548,
      0x8bce2e]))) (.leaf 0x1b3f5df5753))) (.fork (.fork (.fork (.leaf 0x35bc0eb)
      (.leaf 0x85a215084621007d9)) (.leaf 0x6d24ec9)) (.fork (.fork (.leaf 0x17612b94abd)
      (.leaf 0x177d3afcb0326ac0c0)) (.leaf 0x243f72f5c9f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63c58ef) (.leaf 0xdbe36d0daa)) (.fork (.leaf 0x6de4db9)
      (.leaf 0x22f381c9f177755c9e72297b1357cc712b888b2))) (.fork (.fork (.leaf 0x18bf270c987)
      (.leaf 0x3adceab2ed89b3)) (.leaf 0x1ca3689d9e3))) (.fork (.fork (.fork (.leaf 0xaa520a47d9)
      (.leaf 0x21b486ca1ae)) (.leaf 0x18ad53b54c7)) (.fork (.fork (.leaf 0x53b4be7)
      (.leaf 0xaac1fdc0a3)) (.leaf 0x242f7cb5f21))))))

/-- A part of `db6_11`. -/
def db6_11_2 : Bank ℕ :=
  .fork db6_11_0 db6_11_1

/-- A part of `db6_11`. -/
def db6_11_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0x21bb81ee049)) (.fork
      (.leaf 0x58bcbf1) (.leaf
      (words [0x281fdc7c804940a3, 0x8bb62eb4a6324748, 0x3914e236ecc68319, 0x8540950053e14f65,
      0x627ca1f2277a152, 0x242a81a2])))) (.fork (.fork (.leaf 0x357c7e7) (.leaf 0x4f8c127))
      (.leaf 0x53d54e1))) (.fork (.fork (.fork (.leaf 0x6d05b3f) (.leaf 0x81da06c8188ec1)) (.fork
      (.leaf 0x775cd6d) (.leaf 0x22fc7778ed136bcc7a31c48aa))) (.fork (.fork (.leaf 0x1b4326fc99b)
      (.leaf 0x3aa4c192ec49b3)) (.leaf 0x243568d5a1d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3900e3e38f0e3a) (.leaf 0x54014f653b14e22f94826)) (.fork (.leaf 0x7c5cc55)
      (.leaf 0x5d4174a))) (.fork (.fork (.leaf 0x777489d) (.leaf 0x3190c022eb49b31fc07ce))
      (.leaf 0x5dcd769))) (.fork (.fork (.fork (.leaf 0x123502dc091) (.leaf 0xc75))
      (.leaf 0x1ddd3b74eab)) (.fork (.fork (.leaf 0x18f7)
      (.leaf 0x163c586d60f53f14fa3b00ebe35fcb022c00aa927009be)) (.leaf 0x812ddc5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2af4ab9) (.leaf 0x5dd163453d0eb435d09b5)) (.fork
      (.leaf 0x67e4c0f) (.leaf 0x829))) (.fork (.fork (.leaf 0x1753215483d)
      (.leaf 0x20747cd1df472d0c71)) (.leaf 0x58c562f))) (.fork (.fork (.fork (.leaf 0x81c606d)
      (.leaf 0xdbf31f0bb02e98a63)) (.leaf 0x539cead)) (.fork (.fork (.leaf 0x40dca7b)
      (.leaf 0xeb235c8af2)) (.leaf 0x7cadcab)))) (.fork (.fork (.fork (.fork (.leaf 0x58b5629)
      (.leaf 0x4f613ce4f10d1d)) (.fork (.leaf 0x53fcd7f) (.leaf 0xed136bc7f7))) (.fork (.fork
      (.leaf 0x539c9ab) (.leaf 0x6cb59f162fd8af58b56245860bef2ab4832)) (.leaf 0x1dd9636d8af)))
      (.fork (.fork (.fork (.leaf 0x1b67049c0d7) (.leaf 0x3018a5d26cc85721187f01f380c1))
      (.leaf 0x4a55285)) (.fork (.fork (.leaf 0xdb931e4ba7) (.leaf 0x46c10703540c102dc0a3))
      (.leaf 0x818df29)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22d08b222c08ae)
      (.leaf 0x137e48f90fe3ef8845)) (.fork (.leaf 0x17b531c4bfd) (.leaf 0x7cf9f3c7cbceb62bd89b6)))
      (.fork (.fork (.leaf 0x4f5c895) (.leaf 0x7724109)) (.leaf 0x2427549d51d))) (.fork (.fork
      (.fork (.leaf 0x1df477c9df077b9dec) (.leaf 0x94b)) (.fork (.leaf 0x206b36acd7f)
      (.leaf 0x8119dde7771c863b44ea036bcc6f))) (.fork (.fork (.leaf 0x81649bf)
      (.leaf 0x6874ee03b78c603034bb1)) (.leaf 0x1f3b6de5b31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e15383) (.leaf 0x8169f1a7769c9a316c89a)) (.fork (.leaf 0x22e53194c51)
      (.leaf 0x3b44ecd360cc71316c7f7))) (.fork (.fork (.leaf 0x2a3c94f) (.leaf
      (words [0x8720f0832035c0af, 0xc9a122f88b222808, 0xedcba62bb0aa226c, 0x43128c062fa0be42,
      0xc6a3198c603174c5, 0xf8ea035fcd7635d4, 0x54194f85398ee03a, 0xa05ec162a5899524,
      0x204c8111f0c7731c]))) (.leaf 0x67c58b5))) (.fork (.fork (.fork (.leaf 0x175303540b9) (.leaf
      (words [0x1a3018bf92edcba7, 0x8c7a31a8c603130c, 0x4014fa3ad4d7531f, 0xa72c9cb05ed15025,
      0x81c5f2]))) (.leaf 0x868cecd)) (.fork (.fork (.leaf 0x771cae9) (.leaf 0x177d3af8d7e298c9ab))
      (.leaf 0x22f377d5dcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3158c543148c50)
      (.leaf 0x6cb19ec62b0eac35b0aeb)) (.fork (.leaf 0x7214c49)
      (.leaf 0x81da0587cd1f3272d1cb25e0177a5d8975c3b84ebf36fcdaf360cbad298c7d8))) (.fork (.fork
      (.leaf 0x18ff22ec847) (.leaf 0x77a9de27771dc436acd6d319cc482e9c9ab)) (.leaf 0x1a015e05751)))
      (.fork (.fork (.fork (.leaf 0x2bbc0eb) (.leaf 0xfc9)) (.leaf 0x67fcebf)) (.fork (.fork
      (.leaf 0x16332bccaad) (.leaf 0x207d5dec9ab)) (.leaf 0x22fd72fdc95)))) (.fork (.fork (.fork
      (.fork (.leaf 0x62e58b7) (.leaf 0x13804b8124)) (.fork (.leaf 0x689cda7) (.leaf
      (words [0xe22b80a5d265084e, 0x4c5b314caec2ba4a, 0x6bcda7360cd5f31c, 0xa6cb8ed13b24ea13,
      0xf2e77f1ddc72f1b5, 0xfa2fc86fa1bc8171, 0x243290aa4288b])))) (.fork (.fork
      (.leaf 0x18a52684987) (.leaf 0x243f3aacd6b3060bb72ba4ae52aa49b3)) (.leaf 0x6cc59f1))) (.fork
      (.fork (.fork (.leaf 0x987210c7cf) (.leaf 0x68a9a286899a24)) (.leaf 0x5e9d527)) (.fork (.fork
      (.leaf 0x2fe4be5) (.leaf 0x2ab07cf02dc0a3)) (.leaf 0x22fd7cf5f15))))))

/-- A part of `db6_11`. -/
def db6_11_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x214084e213084a) (.leaf 0x81be065))
      (.fork (.leaf 0x5db4bfb) (.leaf 0x811179b59754fc3b84d812bb09c026b07d8))) (.fork (.fork
      (.leaf 0x22f47f7) (.leaf 0x62740c3)) (.leaf 0x1df954e54e9))) (.fork (.fork (.fork
      (.leaf 0x72a5ca7) (.leaf 0x2fb0aac20b00af)) (.fork (.leaf 0x1f233694d75)
      (.leaf 0x7260ec63a84dbf36c0d653180bad))) (.fork (.fork (.leaf 0x26fc9ab)
      (.leaf 0x7c31f043ac8d77)) (.leaf 0x6cddb27)))) (.fork (.fork (.fork (.fork (.leaf 0x3b84edd)
      (.leaf 0x68099f867b99e4302c850)) (.fork (.leaf 0x8164c5d) (.leaf 0x5e94125))) (.fork (.fork
      (.leaf 0x818c8a7) (.leaf 0xc1a1fc07d91f3c0d5)) (.leaf 0x204b5e2d783))) (.fork (.fork (.fork
      (.leaf 0x14dd037c0a5) (.leaf 0x21bc81f1f3f7c7ddd572f0dbb31ec8bc)) (.leaf 0x7ccceb7)) (.fork
      (.fork (.leaf 0x6cecb03) (.leaf 0x18ea36a8c6b305cc0d)) (.leaf 0x776ddc5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2fc8bf02fb8bec) (.leaf 0x3050c0a3000bb02e98a5d)) (.fork
      (.leaf 0x6cdcc19) (.leaf 0x3b48bb72e987f7))) (.fork (.fork (.leaf 0x17bf22ec83d)
      (.leaf 0x77f9df477a8ea9)) (.leaf 0x2427599d65d))) (.fork (.fork (.fork (.leaf 0x8bfe2fd)
      (.leaf 0x205c8161dd9)) (.leaf 0x5d9cead)) (.fork (.fork (.leaf 0x14e72bacaa3)
      (.leaf 0x6de0db836b8c6e2650855)) (.leaf 0x725dc85)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17785dd97745dc9770) (.leaf 0x7c69f107c18d732bc89b2)) (.fork (.leaf 0x5dccd73)
      (.leaf 0xead))) (.fork (.fork (.leaf 0x1663)
      (.leaf 0x242886f21b27cd9f287c61f173b74eb636ecdaf2bd89b3)) (.leaf 0x204963258bf))) (.fork
      (.fork (.fork (.leaf 0x1f19046c0f5) (.leaf 0x4f593d44f493d0)) (.leaf 0x58bd4e7)) (.fork
      (.fork (.leaf 0x4384be3) (.leaf 0x1a1d63a97a45d0d61154f8c6a3190c052ff4bad26308aa04940c1))
      (.leaf 0x21b37cd5f0b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b89ac26a89a8)
      (.leaf 0x2ff0bf22fa0bb62eb0923)) (.fork (.leaf 0x6304c07) (.leaf 0x3b840a3))) (.fork (.fork
      (.leaf 0x153122c4825) (.leaf 0x17b459d1534)) (.leaf 0x19f158e560f))) (.fork (.fork (.fork
      (.leaf 0x7cadf27) (.leaf 0xd79)) (.fork (.leaf 0x36bcda5) (.leaf 0x124))) (.fork (.fork
      (.leaf 0x303ca63) (.leaf 0x58e163658c9630)) (.leaf 0x243f6dfdb5d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x54054fd) (.leaf 0x81f9f3e77f9cbe31e48be)) (.fork (.leaf 0x346cd07)
      (.leaf 0x3b44ec336bcd8331c47f7))) (.fork (.fork (.leaf 0x3a949a3)
      (.leaf 0x3b80dbf35a4bb72aa49b3)) (.leaf 0x62b589d))) (.fork (.fork (.fork
      (.leaf 0x18db046c0c1) (.leaf 0x9091a3a68718e46368ee1262c987)) (.leaf 0x1c954054fe5)) (.fork
      (.fork (.leaf 0x81c4aff) (.leaf 0x6de1b646390c1b24747c804e40c1)) (.leaf 0x243377cdde1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3590d623580d5e) (.leaf 0x26f09b226a099e24747c8))
      (.fork (.leaf 0x7734c4b) (.leaf 0x1f223b84ed131c8c4930687f7))) (.fork (.fork
      (.leaf 0x1b53224c857) (.leaf 0x77e9df677b0ead)) (.leaf 0x5dd5761))) (.fork (.fork (.fork
      (.leaf 0xfa3028c07b) (.leaf 0x5db976c5d9962653e94f053994dc3ab0d6c2fe89c026f09a2267891d))
      (.leaf 0x1c9b3b6ce9f)) (.fork (.fork (.leaf 0x177b2bfcabd)
      (.leaf 0x205e5df4ebf35f8bad26ac0c1)) (.leaf 0x7c1ddc7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x67fd9fd) (.leaf 0x6de1b6e6d90994)) (.fork (.leaf 0x727cd63) (.leaf
      (words [0x7e3130c482eb491d, 0x9ca43b34d7e3590c, 0x16204a8111dfc77c, 0x886ae066819205e8,
      0x243f90a22e])))) (.fork (.fork (.leaf 0x19f326cc98b)
      (.leaf 0x1de25d7162653914e23aa8d763588d5e2b94ab92aa49a8)) (.leaf 0x680d9f1))) (.fork (.fork
      (.fork (.leaf 0x22fc7d9) (.leaf 0x40dc13b)) (.leaf 0x18e954a54c7)) (.fork (.fork
      (.leaf 0x15093124be5) (.leaf 0x243e86f9ca87231c8a7210ecd3a88ea036ecd612b889a2))
      (.leaf 0x7cbdf25))))))

/-- A part of `db6_11`. -/
def db6_11_5 : Bank ℕ :=
  .fork db6_11_3 db6_11_4

/-- A part of `db6_11`. -/
def db6_11_6 : Bank ℕ :=
  .fork db6_11_2 db6_11_5

/-- A part of `db6_11`. -/
def db6_11_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x30c0c1) (.leaf 0x21b581d6049)) (.fork
      (.leaf 0x1607301cbef) (.leaf 0x2fa0be62eb4a6324747f71f200a3))) (.fork (.fork
      (.leaf 0x34247ed) (.leaf 0x4adc139)) (.leaf 0x1b4353fd4db))) (.fork (.fork (.fork
      (.leaf 0x6cd5b33) (.leaf 0x81e206e8190ebd2bf09bc)) (.fork (.leaf 0x35fcd6b)
      (.leaf 0x86a5caa7299ca27231c887210adf))) (.fork (.fork (.leaf 0x1b3926d499b) (.leaf 0x163b))
      (.leaf 0x21ab689da0d)))) (.fork (.fork (.fork (.fork (.leaf 0x36acda7)
      (.leaf 0x4ef93b44ea93a0)) (.fork (.leaf 0x77fcc7d) (.leaf 0x6dc4daf1fdc7e7))) (.fork (.fork
      (.leaf 0x72948a5) (.leaf 0x81e0c642eb49b31fc07ce)) (.leaf 0x1cb75ee5761))) (.fork (.fork
      (.fork (.leaf 0x1153044c087) (.leaf 0x1f2a3b34eb52bcc9b5)) (.leaf 0x1dc53b1ceab)) (.fork
      (.fork (.leaf 0x62ecaff)
      (.leaf 0x18bc62c18a2627977d5d957595380d7f3588c062fa0bb72b84ab926ac99f)) (.leaf 0x7cdddfb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa4aa5) (.leaf 0x5da962a53a8eaa35a89ab)) (.fork
      (.leaf 0x6794c0f) (.leaf 0xed1360cbb71fdc0a3))) (.fork (.fork (.leaf 0x167922e482d)
      (.leaf 0x1a0267e19ee6790c0b)) (.leaf 0x1c895925621))) (.fork (.fork (.fork (.leaf 0x818605f)
      (.leaf 0x22f386bddf477c1dec7739dc7)) (.leaf 0x4fcce5f)) (.fork (.fork (.leaf 0xfa92aa4a7d)
      (.leaf 0x165c5920aae)) (.leaf 0x7c75c9d)))) (.fork (.fork (.fork (.fork (.leaf 0x586d615)
      (.leaf 0x45791544528d052a20948)) (.fork (.leaf 0x5394d65)
      (.leaf 0x21a881a20547cb5f2077aced136bc7f7))) (.fork (.fork (.leaf 0x52fc987) (.leaf
      (words [0x2bd89c026d88a6, 0xc4a3018be82edcb, 0x600d7e31f8c66318, 0x63b34ebf36ecdab3,
      0x2f27cf1f1f7799ca, 0x243c90da]))) (.leaf 0x62c58af))) (.fork (.fork (.fork
      (.leaf 0x1b3d03f40d5) (.leaf 0x9b326288571fc07ce)) (.leaf 0x21bb45ed149)) (.fork (.fork
      (.leaf 0x312cbad) (.leaf 0x6798dab2ab098a24707f71f240d503040a3)) (.leaf 0x8125f05))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489d) (.leaf 0x90fe42b)) (.fork
      (.leaf 0x179d3184bfd) (.leaf
      (words [0xf62ba0a5d22907d2, 0xd7e35f0d76319ca, 0xaf8eb63ad4daf360, 0x62f0ed13b24ec03,
      0xf047791a0067f18c, 0xf1f3a7cb9f207c39, 0x81f205281320447c, 0x348be62f386f21bb, 0x24]))))
      (.fork (.fork (.leaf 0x4a5c895) (.leaf 0x721c107)) (.leaf 0x207d54e54fb))) (.fork (.fork
      (.fork (.leaf 0x777dddd) (.leaf 0x90d8dbd)) (.fork (.leaf 0x8164d7d)
      (.leaf 0x90ce0688189f2c7ca9f287c89dde72a1ca27278dab360cc5d))) (.fork (.fork (.leaf 0x81149bd)
      (.leaf 0x36fcc7e31f0c173034c0a210c7d3)) (.leaf 0x6cfdb31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a3528b) (.leaf 0x8149f127749c923144892)) (.fork (.leaf 0x21a33194c4d)
      (.leaf 0x1b7131c4c1a306091d21180c1))) (.fork (.fork (.leaf 0x243f22fc89d)
      (.leaf 0x90a22ee86b8edd3b34daf)) (.leaf 0x5ebd7a5))) (.fork (.fork (.fork
      (.leaf 0x164904240af) (.leaf 0x81c4a6326cc7ce)) (.leaf 0x81ccec3)) (.fork (.fork
      (.leaf 0x72c4ae1) (.leaf
      (words [0xe226ac923226c0d7, 0x4c7131b8af62bb0a, 0x32177d3b30d73358, 0xe7739dc672d1c9e6,
      0xf2c7c81f1e7c6ddd, 0xba1be86f20728165, 0x8b]))) (.leaf 0x776ddd1))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3064c17) (.leaf 0x6c799de6278e9e3578ae1)) (.fork (.leaf 0x1b6b31acc17)
      (.leaf 0x81a1f3e7c88ec23b00dbf36bcd8231e4c732eb4b002bd89c026d88ba))) (.fork (.fork
      (.leaf 0x18e52294841) (.leaf 0x8bcdf2e7cb1f15)) (.leaf 0x19e75db574b))) (.fork (.fork (.fork
      (.leaf 0x266c0d7) (.leaf 0x207f81c4ebf31c4c69)) (.leaf 0x62f4ebd)) (.fork (.fork
      (.leaf 0x586cab1) (.leaf 0x18c262f18ba3af8afe26f87d8)) (.leaf 0x22e972adc95)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18ae62b18aa62a18a6) (.leaf 0x90ba2ee86b8db1)) (.fork (.leaf 0x63fcdbf)
      (.leaf
      (words [0x62e988b922a88a6, 0xd6231e4c71319cc, 0x6fcdaf360cd7635b, 0xe7711c9e7260ed13,
      0x2fe7c99f1e7799dd, 0x909e])))) (.fork (.fork (.leaf 0x17ad)
      (.leaf 0x7760c543060bb72eb0ae52aa49b3)) (.leaf 0x2427639d8dd))) (.fork (.fork (.fork
      (.leaf 0x1f4c7c9) (.leaf 0x63d18f263c18ee)) (.leaf 0x5ded503)) (.fork (.fork
      (.leaf 0x4dfcc03) (.leaf 0x2ff0be82ab07f702dc0a3)) (.leaf 0x22f37cd5f15))))))

/-- A part of `db6_11`. -/
def db6_11_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20f4839) (.leaf 0x243581c6061)) (.fork
      (.leaf 0x175b305cbfd) (.leaf
      (words [0xf62bb09b622847d8, 0x8d6d3180c5c2e9ca, 0x2f18ba3600d7e35d, 0x87269b526ce98c06,
      0x8169dd])))) (.fork (.fork (.leaf 0xec922347f7) (.leaf 0x5dac0b9)) (.leaf 0x540d4ef)))
      (.fork (.fork (.fork (.leaf 0x7255c93) (.leaf 0x2eb07ec)) (.fork (.leaf 0x7c3cd73)
      (.leaf 0x207481c8ebe36bcd823600d7e))) (.fork (.fork (.leaf 0x728c9a5)
      (.leaf 0x21bb81eda1c6780c6730349bf)) (.leaf 0x1ca36d95b23)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b34ec7) (.leaf 0x62f98b462a98a0300c842)) (.fork (.leaf 0x8114c49)
      (.leaf 0x5dfcb03))) (.fork (.fork (.leaf 0x7cdc8bf)
      (.leaf 0x18f036acc7231a891c22f88b222b87f1)) (.leaf 0x1f295ea5777))) (.fork (.fork (.fork
      (.leaf 0x13e3049c099) (.leaf 0x8be22ee3b50ed03194890)) (.leaf 0x1f193b84eb5)) (.fork (.fork
      (.leaf 0x6c9cae9) (.leaf 0x5df4d8235a8c062fc09ab21587e7)) (.leaf 0x81e5df7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2ed8bb0) (.leaf 0xd403280c0)) (.fork (.leaf 0x6c9cc15)
      (.leaf 0x17a1))) (.fork (.fork (.leaf 0x17a7229c839) (.leaf 0x4e0124))
      (.leaf 0x20615975643))) (.fork (.fork (.fork (.leaf 0x8bae2e9)
      (.leaf 0x81fe0713b34ebf36c0c7122c08af1fdc131)) (.leaf 0x5984ee1)) (.fork (.fork
      (.leaf 0x5314aa9) (.leaf 0x19f662d975b58e163653d8eb635d8af62ab49b5)) (.leaf 0x81ddcb7))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d6d759) (.leaf 0x7771dd27720d692ba89aa)) (.fork
      (.leaf 0x1755) (.leaf 0x823))) (.fork (.fork (.leaf 0x58c49b3)
      (.leaf 0x1b3a6cbceab35acc183038bb72eb4ae927089b3)) (.leaf 0x1f2f63bd8b3))) (.fork (.fork
      (.fork (.leaf 0x1de7049c0eb) (.leaf 0xe483918e44)) (.leaf 0x582d4cb)) (.fork (.fork
      (.leaf 0x3ed4bf9) (.leaf 0x2ab091d1fdc0c102dc0a3)) (.leaf 0x21ab7c9df0d)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x265c995) (.leaf 0xab62ab0aa2)) (.fork (.leaf 0x62e4c05)
      (.leaf 0x7f71f200a3))) (.fork (.fork (.leaf 0x15112244823) (.leaf 0x4f490123148893))
      (.leaf 0x18bf590d607))) (.fork (.fork (.fork (.leaf 0x7c85f1b) (.leaf 0xfc)) (.fork
      (.leaf 0x8bf4dbf) (.leaf 0xdaa))) (.fork (.fork (.leaf 0xbe52aa4a63)
      (.leaf 0x6d317b05e9953e3b30c7d3068c0d300cbe22aa4a6326308a720c08262090139))
      (.leaf 0x207b6dfdb43)))) (.fork (.fork (.fork (.fork (.leaf 0x53bd4eb)
      (.leaf 0x81c1f3077c1cb031c48b0)) (.fork (.leaf 0x347cd01)
      (.leaf 0x206277d9dec3ad8ea22ec49bf))) (.fork (.fork (.leaf 0x31e491d)
      (.leaf 0x6cbd9f1590162c58894ec5360eac35b0bef2ab49ab265c830)) (.leaf 0x6d058bb))) (.fork
      (.fork (.fork (.leaf 0x18ab03ac0c3) (.leaf 0x19ff2bf89be)) (.leaf 0x4f4d013)) (.fork (.fork
      (.leaf 0x8114aff) (.leaf 0x17805df49ab)) (.leaf 0x243577cddd9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x31f4c7b) (.leaf 0x6d91a246390da4)) (.fork (.leaf 0x72dcc7f) (.leaf
      (words [0xfe27009be2250890, 0x4da735f4c532c00a, 0xc8ddf57740ed13b2, 0xe86aa07381520487,
      0x242a8bf21b])))) (.fork (.fork (.leaf 0x6cec857) (.leaf
      (words [0xb321188281fdc7ce, 0xcb002bd8aec2aa49, 0x6ecdab31c4c652e9, 0x153f14c73b34eaa3,
      0x8ae629976a58a953, 0x243c7789ddc7711]))) (.leaf 0x1b5f5e7d75b))) (.fork (.fork (.fork
      (.leaf 0x3ae40f5) (.leaf 0x20713b34ebf36c0c713018bb7298c8b12168854)) (.leaf 0x1c853b34ea1))
      (.fork (.fork (.leaf 0x17712bccab9) (.leaf
      (words [0x603170ba72bd889c, 0x1c9c3600d7c35a0c, 0xc61f0e7771dd8771, 0x817205a8161f207,
      0x206]))) (.leaf 0x72ddca5)))) (.fork (.fork (.fork (.fork (.leaf 0x19ee67b19ea67a19e6)
      (.leaf 0x5ee17ae5e90ab6)) (.fork (.leaf 0x7234d63) (.leaf 0x6cb9b286c9976e5da0eab))) (.fork
      (.fork (.leaf 0x63e4981)
      (.leaf 0x1cb672198b062994d85338eb63ab0d6531f8c693008bb626788541f647cf)) (.leaf 0x68059e7)))
      (.fork (.fork (.fork (.leaf 0x21147d9) (.leaf 0x3e840a5)) (.leaf 0x18bb53fd4c7)) (.fork
      (.fork (.leaf 0x53dcbe9) (.leaf 0x243f8bf5cbd7228d612b889a2)) (.leaf 0x243d7cf5f1f))))))

/-- A part of `db6_11`. -/
def db6_11_9 : Bank ℕ :=
  .fork db6_11_7 db6_11_8

/-- A part of `db6_11`. -/
def db6_11_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f647d3) (.leaf 0x22f381ce055)) (.fork
      (.leaf 0x16493124bef) (.leaf 0x1b4c31a8c5d3150c4c3128c062ff0be8298c99a))) (.fork (.fork
      (.leaf 0xdaf22bc7e7) (.leaf 0x53d40a5)) (.leaf 0x1c9d54754e1))) (.fork (.fork (.fork
      (.leaf 0x6d75b5b) (.leaf 0x8bfa2f48ba8ed1)) (.fork (.leaf 0x1de33694d6b) (.leaf
      (words [0xbc24748bc22c07c8, 0x8af62bb0ae227009, 0x1ecc6a3180bf82e9, 0x67210ea135d4d6b3,
      0xc9e7271c987231c8, 0x79f1c7779cbc72b9, 0x81ba05481220467c, 0xff8bce2e581f2072, 0x90d62]))))
      (.fork (.fork (.leaf 0x6de4995) (.leaf 0x3060a6326cc7d8)) (.leaf 0x6ca5b1f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3aacea9) (.leaf 0x590963858b96242fbc832)) (.fork (.leaf 0x7c8cc67)
      (.leaf 0x8be22a88a0223085a211883c))) (.fork (.fork (.leaf 0x77dc8b9)
      (.leaf 0x3190c48306c9b31fc07ce)) (.leaf 0x1dd75e4d76f))) (.fork (.fork (.fork
      (.leaf 0x1293044c091) (.leaf 0x20713b34ebf36ecdab31c4bb7298c9b321687ce)) (.leaf 0x77b4eab))
      (.fork (.fork (.leaf 0x67c4af5) (.leaf 0x5e0177d5d64d7f3588bb726ac0c1)) (.leaf 0x816ddd9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bb8aec2ba8ae8) (.leaf 0x5e016405400ec036009bf))
      (.fork (.leaf 0x1a213184c0d) (.leaf 0x14fb))) (.fork (.fork (.leaf 0x5dd4839)
      (.leaf 0x45811564530d05)) (.leaf 0x1dc9592d627))) (.fork (.fork (.fork (.leaf 0x81ee079)
      (.leaf 0x207f81c553e53e8db031c4bfc2fd8aa926908ba20a082204e4131)) (.leaf 0x5444ed1)) (.fork
      (.fork (.leaf 0x127f2bfca91) (.leaf 0x20627cf9ca26c998a631f8c7c31e8c7231b8bb12bd892322e0139))
      (.leaf 0x8115c8b)))) (.fork (.fork (.fork (.fork (.leaf 0x597565b) (.leaf 0x5e817965e30abc))
      (.fork (.leaf 0x5884d61) (.leaf 0x3b447f7))) (.fork (.fork (.leaf 0x54049c1)
      (.leaf 0x6cbd8aa6298c1a3060c0e29749b3)) (.leaf 0x1f0563258b3))) (.fork (.fork (.fork
      (.leaf 0x1c87041c0df) (.leaf 0x952254094e)) (.leaf 0x22eb4aa528f)) (.fork (.fork
      (.leaf 0x306cbb7) (.leaf 0x10703540c102dc0a3)) (.leaf 0x81ddf3b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22f48bb) (.leaf 0x4f4929245490123148893)) (.fork
      (.leaf 0x306cc07) (.leaf
      (words [0x5a211883c20a07cf, 0x8d632b78a6326d88, 0x210ed13b24eb635d, 0xc86f1f3c7cb1f227,
      0x22f])))) (.fork (.fork (.leaf 0x14c7210c829) (.leaf 0x7c24109)) (.leaf 0x5da5629))) (.fork
      (.fork (.fork (.leaf 0x77f5dfb) (.leaf 0x955)) (.fork (.leaf 0x207736e4d7f)
      (.leaf 0x36a8c702eb48aa))) (.fork (.fork (.leaf 0x81e49bd) (.leaf 0x6ce8ecd36fcc0a))
      (.leaf 0x20556d4db3b)))) (.fork (.fork (.fork (.fork (.leaf 0x13fe4ff13fa4fe13f6)
      (.leaf 0x20587c61dd87260c5f)) (.fork (.leaf 0x243531c4c61)
      (.leaf 0x90f607c8179f2d77e9df87771dda7760ecd31ecc5b22f089e))) (.fork (.fork (.leaf 0x2fc4923)
      (.leaf
      (words [0xfc26cc9a122287e7, 0x4c183008bb72e98a, 0xb84ebe35fcd75318, 0xe6ce99e662c18a63,
      0x1c9]))) (.leaf 0x6c858a1))) (.fork (.fork (.fork (.leaf 0x177b03f40b9)
      (.leaf 0x1b2e6c99a0067f8c182974847)) (.leaf 0x8bf4ed5)) (.fork (.fork (.leaf 0x77ecaeb)
      (.leaf
      (words [0xae22708411f9c0c1, 0x8a62260095225208, 0x58c052fa0af52a8, 0xa3178c5c3150c1a3,
      0xe523920daa35ccc7, 0x68fd23e98fa23e80, 0x4a61288456114840, 0xc44f693664d89360,
      0x16665811538535d4, 0x28989d5e997925d1, 0xc68218f863818da6, 0xb526d21b3a6c99b1,
      0x6de5b706d6d]))) (.leaf 0x22fd77fddcf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x317cc5d) (.leaf 0x6cc19f062c0af7)) (.fork (.leaf 0x7264c5d)
      (.leaf 0x242781d8ee13b44ec23b00da7360cc7131b8c4930687f7))) (.fork (.fork
      (.leaf 0x1a1d227484d) (.leaf 0x207c81ea07281c0ebd2c00afe27009be)) (.leaf 0x1b2f5da5753)))
      (.fork (.fork (.fork (.leaf 0x3134109) (.leaf 0x81c4ecd3afcdbf36c0c71298c7ec))
      (.leaf 0x6c9cea9)) (.fork (.fork (.leaf 0x5d14abd)
      (.leaf 0x1f2b6d98d7231f8c7c31ecc7231acc173038c0630107e61f3c125)) (.leaf 0x243372d5c9f))))
      (.fork (.fork (.fork (.fork (.leaf 0x634d8d1) (.leaf 0x31e8c703198bb1)) (.fork
      (.leaf 0x6ca4d69) (.leaf 0x3b44daf360cc7e31e8c712eb48aa))) (.fork (.fork
      (.leaf 0x18b126cc987) (.leaf 0x6ce9b266c70c182edc9b3)) (.leaf 0x6de5a39))) (.fork (.fork
      (.fork (.leaf 0x226c7c9) (.leaf 0x72d1cb272c1cae)) (.leaf 0x18a553854c7)) (.fork (.fork
      (.leaf 0x5374be3) (.leaf 0xbe32e98aac298c8be22a88a820e40a3)) (.leaf 0x24277c9df1d))))))

/-- A part of `db6_11`. -/
def db6_11_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2164857) (.leaf 0x81de073)) (.fork
      (.leaf 0x5decbf7) (.leaf
      (words [0xec2974980226c847, 0x4eac35b0c063008a, 0x3698bc62c189e3b8, 0xe7761b3a6ca9b1c6,
      0x1dd])))) (.fork (.fork (.leaf 0x406489b) (.leaf 0x63c40c3)) (.leaf 0x1f3554bd4f1))) (.fork
      (.fork (.fork (.leaf 0x72edcb9) (.leaf 0xeb235c8af226c80f5)) (.fork (.leaf 0x1f3736fcd73)
      (.leaf 0x3b44daf31c48aa))) (.fork (.fork (.leaf 0x77b49a9)
      (.leaf 0x86ed3f64a70eb636fcd1c3460d123420c17301cae029f89a022f4843)) (.leaf 0x1dc76d1db29))))
      (.fork (.fork (.fork (.fork (.leaf 0x10164051012404100e) (.leaf 0x6d01b366cb1b223054858))
      (.fork (.leaf 0x81a4c6b) (.leaf 0x16605480ee0))) (.fork (.fork (.leaf 0x2274889)
      (.leaf 0x1c987248c172edcbac2b889b31f600d5)) (.leaf 0x20735ec577b))) (.fork (.fork (.fork
      (.leaf 0x150904240a5) (.leaf
      (words [0xb322f08b222787ce, 0xc71316cafc298c9, 0x6ecd7f35d8d6931f, 0x7278edd3af4eab3,
      0xdea7729cbc72c9ca, 0x920508119f367c29, 0x242886f207181]))) (.leaf 0x20493b34ec3)) (.fork
      (.fork (.leaf 0x2bd4ae1) (.leaf
      (words [0x6131c4af626d889b, 0x9c953ad8dba36bcd, 0xc5ddf477b9cb4728, 0xe86ba1a87cf1f2e7,
      0x90a22e]))) (.leaf 0x21ab778ddcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bf9)
      (.leaf 0x53694d05318aa3)) (.fork (.leaf 0x6cecc1b) (.leaf 0x3b44c4929887f7))) (.fork (.fork
      (.leaf 0x62ac843) (.leaf 0x38f0cfc29f093c)) (.leaf 0x18b15dcd743))) (.fork (.fork (.fork
      (.leaf 0x20a40a5) (.leaf 0x207f81c4ebf36fcdb031c4c4822c08282088131)) (.leaf 0x5dfcebf))
      (.fork (.fork (.leaf 0x14ff2bfcaa5) (.leaf 0x1b3667e577658154cf3ad8d762bcc9b5))
      (.leaf 0x7285c8d)))) (.fork (.fork (.fork (.fork (.leaf 0x178c5e297885e19784)
      (.leaf 0x7c61f0e7c10d77)) (.fork (.leaf 0x6274d5f) (.leaf 0x847))) (.fork (.fork
      (.leaf 0x5d749a5) (.leaf 0x243f72e9cb87281c9c7268ae5)) (.leaf 0x206163758c3))) (.fork (.fork
      (.fork (.leaf 0x204f044c0fd) (.leaf 0x16065811600)) (.leaf 0x5d454d1)) (.fork (.fork
      (.leaf 0x4584c61) (.leaf 0x5358c172fe0be82ab083c1f240c102dc0a3)) (.leaf 0x7c65f17))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27089c026f89bc) (.leaf 0x5d41610534098b))
      (.fork (.leaf 0x18dd3174c03) (.leaf
      (words [0x5d2f8cba722f00a3, 0xcda631f8c7c3194c, 0xc3ddf67770ed136b, 0xa8ba207c8179f1e7,
      0x8bf22e])))) (.fork (.fork (.leaf 0x1615215482d) (.leaf 0x6ce19f862e0af3))
      (.leaf 0x1a3b59fd611))) (.fork (.fork (.fork (.leaf 0x7cedf39) (.leaf 0x139f)) (.fork
      (.leaf 0x10113b44e3b) (.leaf 0x3b848aa))) (.fork (.fork (.leaf 0x3194a5d)
      (.leaf 0xbfc2fa0bb62eb091d)) (.leaf 0x773dc95)))) (.fork (.fork (.fork (.fork
      (.leaf 0x547551b) (.leaf 0x11a0440106)) (.fork (.leaf 0x4a3cd0f) (.leaf
      (words [0xa526d499b1fdc7d8, 0x8c6a3198c1b2fe8a, 0x398ec236bcd8231c, 0x277b1b786cc18f06,
      0x20767cb1f2])))) (.fork (.fork (.leaf 0x404c93d) (.leaf 0x6c98ee035b0d6a3060bb726cc9a0))
      (.leaf 0x62fd8a1))) (.fork (.fork (.fork (.leaf 0x19dd037c0cd) (.leaf
      (words [0x5a216084d1fdc0c1, 0x498c22f88a022688, 0x14bfa2fc0bb7297, 0xb31f8c6a3130c1a3,
      0x44633167a540cda, 0x8132]))) (.leaf 0x4da50e9)) (.fork (.fork (.leaf 0x22fb)
      (.leaf 0x36fcc7e31f0c173038844210c7d3)) (.leaf 0x77b5de3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35b4d69) (.leaf 0x2c08af82bb8ae4298c7d8)) (.fork (.leaf 0x777cc61) (.leaf
      (words [0xe222f88b82278894, 0x4c5b314caf62bb0a, 0x6bcd8331f8c7a31e, 0x872a0eb33aacea13,
      0xf2e7cb1f2877e1de, 0x21b281fa0787cc9])))) (.fork (.fork (.leaf 0x1b67229c857)
      (.leaf 0x81e1dff7788c7026cc7ce)) (.leaf 0x5ded765))) (.fork (.fork (.fork
      (.leaf 0x1019047407b) (.leaf
      (words [0xf726b09a122c4838, 0x4ea235b0d6231c4b, 0x8b16225878eac3aa, 0xe5dd176e5d7962e5,
      0x7177e5dea72c977, 0x2]))) (.leaf 0x728cea1)) (.fork (.fork (.leaf 0x5ed4abd)
      (.leaf 0x1a0067f98ae62b17685d996413ab0d6c2bac9bd262c0b9)) (.leaf 0x7c65ddf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6875a1b) (.leaf 0x72f9cb472a8ea12b909a4)) (.fork (.leaf 0x1ca336acd63)
      (.leaf 0x8bf21b281ea0677cf9f187781dde7278ed13a84daf357cc7a31c4ae2))) (.fork (.fork
      (.leaf 0x1b1d268499b) (.leaf 0x1b303aa8d6a3060c063000be82f88af72bac8be216885420f083920c87cf))
      (.leaf 0x1f2768959f1))) (.fork (.fork (.fork (.leaf 0x301c845) (.leaf 0x4514107))
      (.leaf 0x19e753b54d1)) (.fork (.fork (.leaf 0x151f317cbe9) (.leaf 0x818205e8160ebe35f89bd))
      (.leaf 0x7cfdf2d))))))

/-- A part of `db6_11`. -/
def db6_11_12 : Bank ℕ :=
  .fork db6_11_10 db6_11_11

/-- A part of `db6_11`. -/
def db6_11_13 : Bank ℕ :=
  .fork db6_11_9 db6_11_12

/-- A part of `db6_11`. -/
def db6_11_14 : Bank ℕ :=
  .fork db6_11_6 db6_11_13

/-- A part of `db6_11`. -/
def db6_11_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2900a2) (.leaf 0x21ab81ae049)) (.fork
      (.leaf 0x153d31f4be7) (.leaf
      (words [0x1d21107e71f200a3, 0x4be32eb4a63261c9, 0x99d65c5898dbb2fc, 0x46d71a1c63e58c65,
      0xdca72a1ca27229c8, 0x86be04a77e9])))) (.fork (.fork (.leaf 0x31f48bf) (.leaf 0x4a14107))
      (.leaf 0x1b3153cd4d7))) (.fork (.fork (.fork (.leaf 0x6cbdb29)
      (.leaf 0x7ce9f307c98eb52bd09b4)) (.fork (.leaf 0x1cb736e4d65) (.leaf 0x21a281a604b))) (.fork
      (.fork (.leaf 0x1b3126cc997) (.leaf 0x136b)) (.leaf 0x207b68ed9ff)))) (.fork (.fork (.fork
      (.fork (.leaf 0x360cd81) (.leaf 0x4008ff83fb8fe4)) (.fork (.leaf 0x77dcc7b) (.leaf
      (words [0xac26888be22e0894, 0x8c79314ca6326d89, 0xacceab3a84daf31e, 0x87771dda7761ca83,
      0xf2e7cb1f2877e1de, 0xca07e81e20547cc9, 0x86])))) (.fork (.fork (.leaf 0x726489d)
      (.leaf 0x81e1f3877a9de872e1b796c98eac31b8c642ec4bad29709ab248c8b8)) (.leaf 0x1cb15ec5761)))
      (.fork (.fork (.fork (.leaf 0x1117035c087) (.leaf
      (words [0x5a211883220a07e6, 0xc8be22c08a622288, 0x1c4bb72e98ae2298, 0x5370ecd35ccd683,
      0x77e589961c53e94f, 0xc604c8111f0c5eb9, 0x243581]))) (.leaf 0x3afceab)) (.fork (.fork
      (.leaf 0x62c4af5) (.leaf 0x3068c062ff0be8298c923)) (.leaf 0x7cb5ded))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2a7ca9b) (.leaf 0x5d896225388ea235889a1)) (.fork (.leaf 0x18fd31fcc05)
      (.leaf 0xed1314cbb71fdc0a3))) (.fork (.fork (.leaf 0x1661228482f) (.leaf 0x44f9120))
      (.leaf 0x58a561f))) (.fork (.fork (.fork (.leaf 0x2060817a05c816a058)
      (.leaf 0xecd31d0c6a3180c4c3128c103018bf22fa0bb7)) (.fork (.leaf 0x4e5ce5b) (.leaf 0x8bc)))
      (.fork (.fork (.leaf 0x3b04b03) (.leaf 0x58f96202fbc82e)) (.leaf 0x7c3dc95)))) (.fork (.fork
      (.fork (.fork (.leaf 0x583d60b) (.leaf 0xeda3b40ec6)) (.fork (.leaf 0x5374d5f)
      (.leaf 0x7c89cb13b00db135c8c7122e08b022907f7))) (.fork (.fork (.leaf 0x4fdc95d) (.leaf
      (words [0xc026cc8a622807f1, 0x8be82edcb002bd89, 0x1f8c663180c4a301, 0xd3afcdab3600d7e3,
      0x7a45ddd67a54e8ec, 0x85f157799ca65ea9, 0x1f3f7c]))) (.leaf 0x62e58a7))) (.fork (.fork (.fork
      (.leaf 0x1b2703ac0d5) (.leaf 0xc0329709b326288421fdc7ce)) (.leaf 0x21a945a514d)) (.fork
      (.fork (.leaf 0x358cbad) (.leaf 0xbfa2fe0be82ab0aa820f08361f240a3)) (.leaf 0x77dddf3))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228089e227089a) (.leaf 0x8bfe2eb)) (.fork
      (.leaf 0x1793314cbf9) (.leaf 0x31f8be82edc7f71f200a3))) (.fork (.fork (.leaf 0x4a2c88b)
      (.leaf 0x6cec0d7)) (.leaf 0x206354954ff))) (.fork (.fork (.fork (.leaf 0x1de07779ddc7769dd8)
      (.leaf 0x52f8aa7)) (.fork (.leaf 0x812cd83) (.leaf 0xed13a84daf36a88aa))) (.fork (.fork
      (.leaf 0x7c8c9b7) (.leaf 0x8115b306ca9b2067c18dc63498ba629989c305caf22974856))
      (.leaf 0x1dfb6de5b27)))) (.fork (.fork (.fork (.fork (.leaf 0x117e45f117a45e1176)
      (.leaf 0x8121f087721c883124888)) (.fork (.leaf 0x3184c4d) (.leaf 0x586d60a2ab4983))) (.fork
      (.fork (.leaf 0x242722ac8a1) (.leaf
      (words [0xbe228085a20f0832, 0xcba62a889b326888, 0x128c483018bf02ed, 0xc3b18d7635d4c6b3,
      0x50653994e453794d, 0xf963a58996045491, 0x5d1974459e965c58, 0xb05e7177a5d9975c,
      0x9f1c7c61c8d5ee97, 0x242a86fa1bc86c]))) (.leaf 0x22ff5efd793))) (.fork (.fork (.fork
      (.leaf 0x162b03ac0af) (.leaf 0x2071298c9b321687ce)) (.leaf 0x818cec3)) (.fork (.fork
      (.leaf 0x7294adf) (.leaf 0x86cdf2e7cb1f0b)) (.leaf 0x21bb77e5dc5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3068c183058c14) (.leaf 0x5d697505d18ab9)) (.fork (.leaf 0x1b5d3174c17)
      (.leaf
      (words [0xb6266c8ba22287d8, 0x8aec2b88aa527009, 0x1ccc49306cb002bd, 0xa369cd833600c793,
      0xa266890ee13b44da, 0x89de67789b716d4d, 0x81da0628161f3e7c, 0x242786aa078])))) (.fork (.fork
      (.leaf 0x18d12244841) (.leaf 0xed03140890)) (.leaf 0x19e35d8d74f))) (.fork (.fork (.fork
      (.leaf 0x252c087) (.leaf 0x207f81c4ecd3afcdb031c47f1)) (.leaf 0x62cceb3)) (.fork (.fork
      (.leaf 0x54ecaa5) (.leaf 0x18b462c98b053dd4c5)) (.leaf 0x21bb72fdc8d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5efd7b9) (.leaf 0x90aa2ea86a8dab)) (.fork (.leaf 0x630cd83)
      (.leaf 0x242a90a22fc86f1dfe77cddde3b44ec9369cd6b2bb09ac))) (.fork (.fork (.leaf 0x1785)
      (.leaf 0x90fdcbd7274eab35acc182edcaff2ba4ae52aa49b3)) (.leaf 0x63758c9))) (.fork (.fork
      (.fork (.leaf 0x2425049411b) (.leaf 0x63318ca63218c6)) (.leaf 0x5de54f9)) (.fork (.fork
      (.leaf 0x4ab4c6f) (.leaf 0xbe82ab091d20f07d802dc0a3)) (.leaf 0x22f37cd5f0f))))))

/-- A part of `db6_11`. -/
def db6_11_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c482f) (.leaf 0x243381ce05f)) (.fork
      (.leaf 0x17513034bfd) (.leaf 0x90ca2fc81d2066818a0557c15dfe77cddee775ced13aacdaf31c48ae)))
      (.fork (.fork (.leaf 0x216c7f7) (.leaf 0x59c40af)) (.leaf 0x54054e7))) (.fork (.fork (.fork
      (.leaf 0x722dc89) (.leaf 0x1fc07e61f487c8)) (.fork (.leaf 0x35f4d73)
      (.leaf 0x22fc7778ed13a84daf31c48aa))) (.fork (.fork (.leaf 0x72649a1) (.leaf 0x1b3b36ac9b3))
      (.leaf 0x1c956d4db1d)))) (.fork (.fork (.fork (.fork (.leaf 0x3b0cebf)
      (.leaf 0x62f98b462a98a03004842)) (.fork (.leaf 0x7cf4c7d) (.leaf 0x5d917625d8175c))) (.fork
      (.fork (.leaf 0x7c9c8a7) (.leaf
      (words [0x653150bb126b08a5, 0xed43afcdbb35acc, 0x7d5dd07729c923b8, 0x3817a0588159f377,
      0x90f24288bba07]))) (.leaf 0x1f1b5e6d773))) (.fork (.fork (.fork (.leaf 0x13c50424099)
      (.leaf 0x7cf1f327ca0eb62bd89b6)) (.leaf 0x1f113b44eb3)) (.fork (.fork (.leaf 0x6c74adf)
      (.leaf 0x5e0177d35fcbb726ac0c1)) (.leaf 0x81bdded))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c04aff) (.leaf 0x5ed167454d0db4)) (.fork (.leaf 0x6c8cc19) (.leaf 0x1745))) (.fork
      (.fork (.leaf 0x179b226c837) (.leaf 0x1f1c7c20d732bd09b4)) (.leaf 0x204b592d641))) (.fork
      (.fork (.fork (.leaf 0x21be86f21ba86e21b6) (.leaf 0x81fe0717cd4ecd3afcdb031c4bb722c0131))
      (.leaf 0x590cec3)) (.fork (.fork (.leaf 0x4fdca9f) (.leaf 0x18a358896205814ae22b80aad))
      (.leaf 0x81adca3)))) (.fork (.fork (.fork (.fork (.leaf 0x5d4574b)
      (.leaf 0x7271c927220d612b809a0)) (.fork (.leaf 0x59acdab) (.leaf 0x7f7))) (.fork (.fork
      (.leaf 0x589c9a9) (.leaf
      (words [0x4621008321fb47cf, 0x8aad298c99621688, 0x128c062fa0bb72ac, 0x658516063b34dab3,
      0x1dcc771974]))) (.leaf 0x1f1b636d8b3))) (.fork (.fork (.fork (.leaf 0x1dd3044c0eb)
      (.leaf 0xd123440d0e)) (.leaf 0x21b34fcd3cb)) (.fork (.fork (.leaf 0x31a4bb7)
      (.leaf 0x6370ee1305891d035c0c1)) (.leaf 0x21a97ca5f0b)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x261c983) (.leaf 0xb602b00a2)) (.fork (.leaf 0x62b4c07) (.leaf
      (words [0x5a211883c20a07cf, 0x9b6260091c22e88, 0xe9cae42b78a63270, 0xf35d8d6c3140c022,
      0xee13b24db83600d7, 0xf9a2663e18c362e0, 0x7cb1c846d99b5268, 0x8bf21bc868a060])))) (.fork
      (.fork (.leaf 0x53e4829) (.leaf 0x2a78a8029887d9)) (.leaf 0x18b758e5605))) (.fork (.fork
      (.fork (.leaf 0x7c5df15) (.leaf 0x1293)) (.fork (.leaf 0x86f4dbf) (.leaf 0x3b448aa))) (.fork
      (.fork (.leaf 0x2439) (.leaf 0x5d2d743215884b20f07d3)) (.leaf 0x206f6dc5b3b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x14ee53b14ea53a14e6) (.leaf 0x81b9f2e77b9cae31bc8ae)) (.fork
      (.leaf 0x3accd73) (.leaf 0xecd36f0daf35d4c7022807f7))) (.fork (.fork (.leaf 0x2704923)
      (.leaf 0x8bf21bc81fa07881da06081620493b84c6a3178c543130c062fa0bb7)) (.leaf 0x6ced8c1)))
      (.fork (.fork (.fork (.leaf 0x35c0c3)
      (.leaf 0x20613184c183058afe29749c326ac9a12658994248c89d213884421080d5)) (.leaf 0x4a3d011))
      (.fork (.fork (.leaf 0x7cdcaf3) (.leaf 0xc5e3170c5122287e7)) (.leaf 0x242777adde1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31d4c71) (.leaf 0x6d49a126348ed2)) (.fork
      (.leaf 0x72ccc73) (.leaf 0x90ca42a8bfa2ea8129f2e7cb1de372cced136bcda7312488a))) (.fork (.fork
      (.leaf 0x6cc4855) (.leaf 0x7789dcc77118ae62994c73aa4dab35acaec2aa49ab))
      (.leaf 0x1b3f5e0d75b))) (.fork (.fork (.fork (.leaf 0x36fc13b)
      (.leaf 0x207181920548140ecd3afcd7f2c00afc27009bc)) (.leaf 0x3ad4ea1)) (.fork (.fork
      (.leaf 0x17672ba4ab9) (.leaf 0x205c5df54e63b84ebf3174be42eb47ec)) (.leaf 0x72bdca5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x19e467899e067799dc) (.leaf 0x54e95305498aa4)) (.fork
      (.leaf 0x360cd65) (.leaf
      (words [0x7b31c4c6a27009bc, 0x179b3a84daf357cc, 0x17a0547c41dde727, 0xd8bce2e586ee0668,
      0x243])))) (.fork (.fork (.leaf 0x634c983) (.leaf 0x2af0aa8)) (.leaf 0x67e59e7))) (.fork
      (.fork (.fork (.leaf 0xab320bc7d9) (.leaf 0x22fe8bf22f8)) (.leaf 0x18b553e54c7)) (.fork
      (.fork (.leaf 0x53c4be3) (.leaf 0x7ca1f265d9cbfb2edcba6298c0a3)) (.leaf 0x243f7cedf19))))))

/-- A part of `db6_11`. -/
def db6_11_17 : Bank ℕ :=
  .fork db6_11_15 db6_11_16

/-- A part of `db6_11`. -/
def db6_11_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0x22eb81a6055)) (.fork
      (.leaf 0x58e4bf1) (.leaf 0x31acbe82eb4a6324747f71f200a3))) (.fork (.fork (.leaf 0x227c7ed)
      (.leaf 0x53740a5)) (.leaf 0x540d4e5))) (.fork (.fork (.fork (.leaf 0x6d5db51)
      (.leaf 0x86fa1b486a8ec9)) (.fork (.leaf 0x7784d6d) (.leaf 0x8bf205e7778ed13a84daf31c48aa)))
      (.fork (.fork (.leaf 0x6d6c995) (.leaf 0x3aacc1926cc7e7)) (.leaf 0x68eda27)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0x58f963458a96202fb482e)) (.fork
      (.leaf 0x7c7cc5f) (.leaf 0xbe62f90be2))) (.fork (.fork (.leaf 0x778c8ab)
      (.leaf 0x7ccd8f063b98b7)) (.leaf 0x5dfd76b))) (.fork (.fork (.fork (.leaf 0x1257035c091)
      (.leaf 0x1cad)) (.leaf 0x778ceab)) (.fork (.fork (.leaf 0x679cae9) (.leaf 0x82620907f1))
      (.leaf 0x8155dcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b8cadf)
      (.leaf 0x5df163c53f0ebc35f09bd)) (.fork (.leaf 0x1a093124c0d) (.leaf 0x1361))) (.fork (.fork
      (.leaf 0x5dac839) (.leaf 0x8a022307e71f607ce)) (.leaf 0x590d627))) (.fork (.fork (.fork
      (.leaf 0x81ce071) (.leaf 0xc4a3120a5d)) (.leaf 0x53ecebf)) (.fork (.fork
      (.leaf 0x113f2bfca87) (.leaf 0x1b4c3b30c4d3034c03)) (.leaf 0x7cddcb9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x58e5637) (.leaf 0x59716525920aae)) (.fork (.leaf 0x54ecdbb)
      (.leaf 0x3b44d7e31c87f7))) (.fork (.fork (.leaf 0x53dc9b7)
      (.leaf 0x243290aa42881fa07881da0678174c6a3184bb7)) (.leaf 0x1dfd63e58a7))) (.fork (.fork
      (.fork (.leaf 0x3a40df) (.leaf 0x84e213084a)) (.leaf 0x21b34abd285)) (.fork (.fork
      (.leaf 0x2fccbb7) (.leaf 0x679c98a)) (.leaf 0x81adf23)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x22f88bc22e88b8) (.leaf 0x4ea926a44a8fea)) (.fork (.leaf 0x17bd31f4bfb)
      (.leaf 0xbe82edc7f71f200a3))) (.fork (.fork (.leaf 0x20b4823) (.leaf 0x779c127))
      (.leaf 0x5d05601))) (.fork (.fork (.fork (.leaf 0x1dfe77f1dfa77e1df6) (.leaf 0x9b)) (.fork
      (.leaf 0x206f36bcd7d) (.leaf 0xdaf))) (.fork (.fork (.leaf 0x818c9c3)
      (.leaf 0x21ab6d30ee03b20ec636fcc0a2ec4a6322f0888216883c1f9c107)) (.leaf 0x1f376de5b35))))
      (.fork (.fork (.fork (.fork (.leaf 0x13d64f513d24f413ce) (.leaf 0x8169f1a7769c9a317489a))
      (.fork (.leaf 0x22ff31fcc53) (.leaf 0x6d6db426cf18bc5e6d78253f14be360cc5b2fe87f7))) (.fork
      (.fork (.leaf 0x2bf49bd) (.leaf 0x3170bb02e98a63)) (.leaf 0x67f58bd))) (.fork (.fork (.fork
      (.leaf 0x176b03ac0b9) (.leaf 0x20466ced8d23b18ea935f4c6126cc89a)) (.leaf 0x3b6ced1)) (.fork
      (.fork (.leaf 0x7774aeb) (.leaf
      (words [0x7e29e889521040c1, 0xcaf52a70a982a20a, 0xe88fa03b44e5235c, 0x24d8128e3f50fa63,
      0x513535d4c44d9936, 0x298a262757445811, 0x63c98e863798d363, 0x18fc])))
      (.leaf 0x22f577b5dd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3180c5e3170c5a)
      (.leaf 0x6ce19f862e0eb835e0af3)) (.fork (.leaf 0x7234c4b)
      (.leaf 0x21be86a60697cf9f363b24daf369cd8231ccc673124bad22a888a))) (.fork (.fork
      (.leaf 0x67c484b) (.leaf
      (words [0xb322f08a422507ce, 0x8c79319cba72bb09, 0x5b0d693588d6031f, 0x43b44ecd3a80dbb3,
      0x2e881fa07a8191ca, 0x909e]))) (.leaf 0x1b235d95759))) (.fork (.fork (.fork (.leaf 0x2ff40b9)
      (.leaf 0x19dd)) (.leaf 0x6884ee1)) (.fork (.fork (.leaf 0x16432c0caaf)
      (.leaf 0x1c8c7210ea531f8c6a3180c1a305cc0e3018c042ff0be821180c1)) (.leaf 0x2427729dc9d))))
      (.fork (.fork (.fork (.fork (.leaf 0x18cc63298c863198c4) (.leaf 0x22f88b422a87f11f607ce))
      (.fork (.leaf 0x6c74d61) (.leaf
      (words [0xec2b88a5d26508ba, 0xcda735acc792c00a, 0x298ed13b24eab36b, 0xa6de1b5a67c18aa6,
      0xdde7761dc87711cb, 0xf21a281e9dfe7781, 0x242a90a22fc86])))) (.fork (.fork
      (.leaf 0x18af26ac987) (.leaf 0xc7f31a0c66)) (.leaf 0x6cdd9f1))) (.fork (.fork (.fork
      (.leaf 0x99b215c7cf) (.leaf 0x6d81b5e6d71b5a)) (.leaf 0x18a353954c5)) (.fork (.fork
      (.leaf 0x14c7300cbe9) (.leaf 0x36fcc062edca632618846)) (.leaf 0x22fd7cddf17))))))

/-- A part of `db6_11`. -/
def db6_11_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21688582158854) (.leaf 0x81de069))
      (.fork (.leaf 0x5dc4bf9)
      (.leaf 0x7779dd86ca98da62f18b062b989e3b84eac35b0c012c00aec2b88a5d262c840))) (.fork (.fork
      (.leaf 0x3f4c857) (.leaf 0x62d40c3)) (.leaf 0x1f0b542d4f7))) (.fork (.fork (.fork
      (.leaf 0x72cdcaf) (.leaf 0x306899a21680d5)) (.fork (.leaf 0x1f2936acd77)
      (.leaf 0x243f90ce07c81ca0607cf1dfc77c9de0727cc7b31c4c5d22988a0))) (.fork (.fork
      (.leaf 0x776c9a9) (.leaf 0x63757a05e79743228089e210c837)) (.leaf 0x6cc5b2f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3f34fcb) (.leaf 0x68099f867b99e43034850)) (.fork (.leaf 0x818cc65)
      (.leaf 0x162653989ad))) (.fork (.fork (.leaf 0x81dc8bb) (.leaf 0xebd305cbb726cc88a1f980d5))
      (.leaf 0x20595e6d781))) (.fork (.fork (.fork (.leaf 0x14f503d40a5)
      (.leaf 0x590163e58f163a58c961e53b94ec3ab0d6c2fc8bf026ac82c)) (.leaf 0x7cfceb7)) (.fork (.fork
      (.leaf 0x1b59) (.leaf
      (words [0x492bb09ac22287f7, 0xcdb835a4c7931c4c, 0x3f98f86294ec93aa, 0xa7781cb46d99a266,
      0x4a8125f3c7c3df0, 0xa22fe86f207c81ca, 0x90fe43290]))) (.leaf 0x21a977addc5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ff0bfa2fe0bf6) (.leaf 0x3f50fca3f00e3a33e8a7d)) (.fork
      (.leaf 0x6cecc15) (.leaf 0xc492edc7f7))) (.fork (.fork (.leaf 0x627c841)
      (.leaf 0x1f3a7c98eb52bd09b4)) (.leaf 0x5d6d747))) (.fork (.fork (.fork (.leaf 0x90d642f)
      (.leaf 0x207f81c577a5d9975c53e8dbf36c0c712ff0bb0298c9a422e88282088131)) (.leaf 0x5dd4eb5))
      (.fork (.fork (.leaf 0x14f12bd4aa3) (.leaf 0x1b225d8974658614da5318ea23588ae12ab4aa5267c983))
      (.leaf 0x727dc85)))) (.fork (.fork (.fork (.fork (.leaf 0x17825e0177e5df177a)
      (.leaf 0x7c69f107c18d752bc89b2)) (.fork (.leaf 0x5df4d7d) (.leaf 0xc73))) (.fork (.fork
      (.leaf 0x5d4c99b) (.leaf 0x3b34eab35acbb72ba4abd26cc9ab)) (.leaf 0x2055635d8c1))) (.fork
      (.fork (.fork (.leaf 0x1f3104c40f5) (.leaf 0x543150a5421506)) (.leaf 0x59054fb)) (.fork
      (.fork (.leaf 0x4514c47) (.leaf 0x3058bb11fdc0c102dc0a3)) (.leaf 0x21b37ccdf0d)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e09b626d09b2) (.leaf 0x5d196065318983)) (.fork
      (.leaf 0x18cb312cc05) (.leaf 0x3b44d762fa0bb71fdc0a3))) (.fork (.fork (.leaf 0x153f22ec829)
      (.leaf 0x1b2a62a8eaa35a8ae9)) (.leaf 0x19f758c5611))) (.fork (.fork (.fork (.leaf 0x7cd5f2f)
      (.leaf 0xe1)) (.fork (.leaf 0x3944e3d) (.leaf 0x2437))) (.fork (.fork (.leaf 0x2bdca63)
      (.leaf 0x599c127)) (.leaf 0x7725c85)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15165451512544150e) (.leaf 0x81f9f3e77f9cbe31ec8be)) (.fork (.leaf 0x116f36bcd05)
      (.leaf 0x3b44d8331c47f7))) (.fork (.fork (.leaf 0x3b0c9c1)
      (.leaf 0x81620467731dc47218d7235b0d5e3120bb02bb09b326b07d8)) (.leaf 0x62e58a5))) (.fork
      (.fork (.fork (.leaf 0x18f104c40c3) (.leaf 0x3008923211c11d)) (.leaf 0x22e940ad015)) (.fork
      (.fork (.leaf 0x81fcb03) (.leaf 0x6d91b3a6390c6a3060c1624708be22ec85a2160854213884404e4125))
      (.leaf 0x243f77ddddf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d61)
      (.leaf 0x2bf0af22ba0ade29747d2)) (.fork (.leaf 0x775cc55) (.leaf
      (words [0xb622e88aa225088a, 0x4bad2c00af627009, 0x1e4c73319cc53312, 0x93b08dbf369cd823,
      0x43490a21be7cb0ec, 0x2])))) (.fork (.fork (.leaf 0x1b5f227c859)
      (.leaf 0x81c9dfe77f0ea931c09b31fc07ce)) (.leaf 0x5df575d))) (.fork (.fork (.fork
      (.leaf 0xfdf037c07b) (.leaf
      (words [0x55211883220a07f1, 0xc8be22c488a21688, 0x1c4c153018bb7298, 0xa63e8ecd3afcd833,
      0x81c5df]))) (.leaf 0x1c993b6cea5)) (.fork (.fork (.leaf 0x5e74ab9) (.leaf 0x5e0177d3afc9ab))
      (.leaf 0x7c3ddd5)))) (.fork (.fork (.fork (.fork (.leaf 0x6825a07)
      (.leaf 0x72f1cb272a0e9f2b889a2)) (.fork (.leaf 0x1ca336acd5f) (.leaf 0x8bf5f3d7c41f0e)))
      (.fork (.fork (.leaf 0x686c98b) (.leaf 0x20788191ded62ec9bc)) (.leaf 0x1f0d68259f1))) (.fork
      (.fork (.fork (.leaf 0x2fec83d) (.leaf 0x43e40b9)) (.leaf 0x19e3538d4d1)) (.fork (.fork
      (.leaf 0x1513314cbe5) (.leaf
      (words [0x8821687e71f3c0a3, 0x8a6322f88a522808, 0x128c482fecbe32e9, 0x35b0d6231acc543,
      0x8a658c16263b34d8, 0x77d9ddc7761]))) (.leaf 0x7cddf25))))))

/-- A part of `db6_11`. -/
def db6_11_20 : Bank ℕ :=
  .fork db6_11_18 db6_11_19

/-- A part of `db6_11`. -/
def db6_11_21 : Bank ℕ :=
  .fork db6_11_17 db6_11_20

/-- A part of `db6_11`. -/
def db6_11_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8) (.leaf 0x21b381ce04d)) (.fork
      (.leaf 0x5894bf1) (.leaf 0x3b80dbb3600d7635b0d6231acc4a3120c062f9cbb72e98a6324747f71f200a3)))
      (.fork (.fork (.leaf 0x20cc7ed) (.leaf 0x4e040c1)) (.leaf 0x1b7154c54d7))) (.fork (.fork
      (.fork (.leaf 0x6ce5b37) (.leaf 0x81e206e8190ebf2bf09bc)) (.fork (.leaf 0x7734d6d)
      (.leaf 0x8bf1dde3b44daf357cc7a31c48aa))) (.fork (.fork (.leaf 0x1b3f26fc997)
      (.leaf 0xead2ec49b3)) (.leaf 0x22eb689da17)))) (.fork (.fork (.fork (.fork (.leaf 0x36ecdb9)
      (.leaf 0x54014f653b14e22f8c826)) (.fork (.leaf 0x7c2cc4d) (.leaf 0x8262090822))) (.fork
      (.fork (.leaf 0x72e48b9) (.leaf 0x6318ecd302cba72ba4ae22b809b3248c855))
      (.leaf 0x1cbf5ef5763))) (.fork (.fork (.fork (.leaf 0x117704e4087)
      (.leaf 0x243d81c58bd3b34ebf36ecdb031c4bb7298c85a)) (.leaf 0x1dcb3b34ead)) (.fork (.fork
      (.leaf 0x18cf) (.leaf 0x62f18b0628989e5df57595888d7f3588c062edcae12ae49ab))
      (.leaf 0x7cfddf7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ac4aaf)
      (.leaf 0x5dd163453d0eb435d09b3)) (.fork (.leaf 0x67bcc0f) (.leaf 0x2e980a3))) (.fork (.fork
      (.leaf 0x174b212c837) (.leaf 0x20567c59dd67258c53)) (.leaf 0x1ca3599d623))) (.fork (.fork
      (.fork (.leaf 0x81a6067) (.leaf 0x243e90d0ecd)) (.leaf 0x5374ea1)) (.fork (.fork
      (.leaf 0xff52bd4a7d) (.leaf 0x167a5998aae)) (.leaf 0x7c8dca9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x588d61f) (.leaf 0x4a792944a28d0f2a48952)) (.fork (.leaf 0x53c4d73)
      (.leaf 0x1f2d3b44daf360c7f7))) (.fork (.fork (.leaf 0x53749a1)
      (.leaf 0x1dc43b34c182edcae229749b3)) (.leaf 0x1dcf634d8af))) (.fork (.fork (.fork
      (.leaf 0x1b53044c0d7) (.leaf
      (words [0x9a21047f01fb47d2, 0xc493018c022eb48, 0x8e98a46270c6a319, 0x27789cb66de9b706,
      0x81d20708189f2]))) (.leaf 0x243f45f515f)) (.fork (.fork (.leaf 0xda731acbad)
      (.leaf 0xdbf306caac263498a248c10703040a3)) (.leaf 0x8155f0f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x22ac8a5) (.leaf 0x136048810e03e80827)) (.fork (.leaf 0x17a931a4bfd)
      (.leaf
      (words [0xf71f9c7cf03040a3, 0x8982260089c21507, 0x8be82bb0ae3298, 0x36a8d7331e8c163,
      0x60454e0fd23a88ea, 0x818c262e98b05d11, 0x77d9b3a6c71a0267, 0x206177f9dfc])))) (.fork (.fork
      (.leaf 0x4d9c829) (.leaf 0x7294125)) (.leaf 0x5475509))) (.fork (.fork (.fork
      (.leaf 0x77a5de5) (.leaf 0x7d)) (.fork (.leaf 0x817cd83) (.leaf 0x3b44ea136bc8aa))) (.fork
      (.fork (.leaf 0x81349c3) (.leaf 0x6ce8ecd36fcbb7)) (.leaf 0x1f276d9db35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ad52b3) (.leaf 0x8151f147751c94314c894)) (.fork (.leaf 0x21bb31ecc49)
      (.leaf 0x31f8c603068c062ff0923))) (.fork (.fork (.leaf 0x22fc8ab) (.leaf
      (words [0xa227009b3268491d, 0xcc652f90b002baca, 0x398ed13af4da435f, 0x458a962654914f85,
      0x4a7c9967a59c163, 0x243690ce2fd8baa]))) (.leaf 0x677d89f))) (.fork (.fork (.fork
      (.leaf 0x167104c40af) (.leaf
      (words [0xb6270099422f885a, 0x8c7a31c8c6e3054b, 0xcb9b2462e8ec031f, 0x877d9cb66de5b646,
      0x207681ca06]))) (.leaf 0x81f4ec3)) (.fork (.fork (.leaf 0x72dcae5) (.leaf
      (words [0x94211884420a07d3, 0xae226ac89e22708, 0x38ba72bfcaf62bb, 0x131f8c603168c173,
      0x77d3b30eb236a8d6, 0x6d718c862f1]))) (.leaf 0x22eb778ddd5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3124c47) (.leaf 0x6ca99ea62a8eaa35a8ae9)) (.fork (.leaf 0x1b7931e4c15)
      (.leaf 0x20568151b536cf18ba3b44ec23b00ebe306c7d8))) (.fork (.fork (.leaf 0x18f922e4841)
      (.leaf 0x1f0c3b34c4a3018be82edcafe2b88a6322a88a622287d8)) (.leaf 0x19f95ddd74f))) (.fork
      (.fork (.fork (.leaf 0x2a54091) (.leaf 0x36fcbb72e98a63)) (.leaf 0x6784ea1)) (.fork (.fork
      (.leaf 0x16292ba4aad) (.leaf 0x81f577b31a8c4c2fa09ab)) (.leaf 0x22f372d5c95)))) (.fork (.fork
      (.fork (.fork (.leaf 0x18b862d98b462c98b0) (.leaf 0x90fa2fe86f8db9)) (.fork (.leaf 0x67c4d73)
      (.leaf
      (words [0xa735acc532bb09ac, 0xed13b24eab36bcd, 0xcb1dfe77f1dde725, 0xc86fa1bc8151f2e7,
      0x90ca42a90a22f])))) (.fork (.fork (.leaf 0x189d2694981) (.leaf 0x81cd7b05eb9781))
      (.leaf 0x6c7d9df))) (.fork (.fork (.fork (.leaf 0x20c47cf) (.leaf 0x67e19f667c99f0))
      (.leaf 0x5e0d4fb)) (.fork (.fork (.leaf 0x4f64c5d) (.leaf 0x7f702dc0a3))
      (.leaf 0x22ff7cf5f0f))))))

/-- A part of `db6_11`. -/
def db6_11_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c841) (.leaf 0x243f81de05f)) (.fork
      (.leaf 0x5d74bfd) (.leaf 0x90d21bc81d1f3c7c35df3773dcb43b24eb636bcc712bd89b6))) (.fork (.fork
      (.leaf 0xedd22847f7) (.leaf 0x5dec0b9)) (.leaf 0x1dcf54454eb))) (.fork (.fork (.fork
      (.leaf 0x727dc9d) (.leaf 0xe4e3438a8e2538091)) (.fork (.leaf 0x7c64d73)
      (.leaf 0x1dde3b44daf31c48aa))) (.fork (.fork (.leaf 0x72e499f)
      (.leaf 0x17b031f8c603130c0c2edca5d22c484320a0822)) (.leaf 0x1cb76dfdb21)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3b54ed1) (.leaf 0x62f98b462a98a03014842)) (.fork (.leaf 0x8134c4b)
      (.leaf 0x179a5e41786))) (.fork (.fork (.leaf 0x811488d) (.leaf 0x26cc7ce))
      (.leaf 0x1f335ecd779))) (.fork (.fork (.fork (.leaf 0x2b40a3)
      (.leaf 0x81c4ebf298c9b321687ce)) (.leaf 0x7ca4eb7)) (.fork (.fork (.leaf 0x6cdcaf7) (.leaf
      (words [0x3920c08261f200a3, 0xaa9298c8a721588, 0x5f8d623018c032ff, 0xc6ce97b05e4975b3,
      0x1de67791b4]))) (.leaf 0x81fddff))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f9cbe3)
      (.leaf 0x215884c21087d9)) (.fork (.leaf 0x6c9cc1b) (.leaf 0x14db))) (.fork (.fork
      (.leaf 0x17b922e4837) (.leaf 0x36f8daa)) (.leaf 0x5975649))) (.fork (.fork (.fork
      (.leaf 0x8bd62f3) (.leaf 0x8bce07f81ca0568151dd872c9c947248ecd3aa4dbb36acc713148ae822c8894))
      (.leaf 0x5d74ea5)) (.fork (.fork (.leaf 0x14dd2b7caa9) (.leaf 0x17b05e9966654e0db82af4aa2))
      (.leaf 0x81fdcb7)))) (.fork (.fork (.fork (.fork (.leaf 0x176e5db176a5da1766)
      (.leaf 0x7771dd27720d6b2ba89aa)) (.fork (.leaf 0x5d9cd6b) (.leaf 0xbb1))) (.fork (.fork
      (.leaf 0x59049c1) (.leaf 0x5e1965c5470ed03b18bf72ad88a022307f1)) (.leaf 0x1f3963e58b3)))
      (.fork (.fork (.fork (.leaf 0x3f40f3) (.leaf 0xed43b48ed0)) (.leaf 0x588d4dd)) (.fork (.fork
      (.leaf 0x4014c49) (.leaf 0x2ff0be82f98aac247482802dc0a3)) (.leaf 0x21b57ccdf05)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x268499f) (.leaf 0x2fe0bee2f9091d)) (.fork
      (.leaf 0x62ecc03) (.leaf 0xee11fdc0a3))) (.fork (.fork (.leaf 0x15212284825)
      (.leaf 0x5db962e53b89a9)) (.leaf 0x19e3588d611))) (.fork (.fork (.fork
      (.leaf 0x1f2a7ca1f267c91f22) (.leaf 0x204f)) (.fork (.leaf 0x90dcdbb) (.leaf 0x21a9))) (.fork
      (.fork (.leaf 0xbf72adca5d) (.leaf 0xab02ab8aac)) (.leaf 0x21b56dc5b4d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53dd4f3) (.leaf 0x81c1f3077c1cb031cc8b0)) (.fork (.leaf 0x402cd01)
      (.leaf 0x81c1f223b44ec236bcd8335d4c7131987f7))) (.fork (.fork (.leaf 0x35dc9b7)
      (.leaf 0x1b3a6c99b1c6298ee135a8c182edc9b3)) (.leaf 0x6d4d8d3))) (.fork (.fork (.fork
      (.leaf 0x18bb03f40c3) (.leaf 0x18cc3b30c463064c0d21347ce)) (.leaf 0x14f53fe4fa9)) (.fork
      (.fork (.leaf 0x8174aff) (.leaf 0x91c1f2012503540c1)) (.leaf 0x243377cdddf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3428d083418d04) (.leaf 0x6dd1a3463d0db4)) (.fork
      (.leaf 0x7714c47) (.leaf 0xee13b44ec23b00c7231247f7))) (.fork (.fork (.leaf 0x1b4d2234857)
      (.leaf
      (words [0x2bf89c026f8894, 0xcd6c3150c532e9cb, 0x260ed13af4d8035f, 0x88111f047731dc47,
      0x2fd8baa07a81c206, 0x243690ce]))) (.leaf 0x1b7f5eed75b))) (.fork (.fork (.fork
      (.leaf 0x21407b) (.leaf 0x20713afcd832fb0b022c000af)) (.leaf 0x1c893b34ea5)) (.fork (.fork
      (.leaf 0x177d2bf4ab7) (.leaf 0x3060c143018c002fa0be62aa4a63)) (.leaf 0x72ddcb1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x67dd9f3) (.leaf 0x63e98f06398982)) (.fork (.leaf 0x725cd63)
      (.leaf
      (words [0xec26f09aa24747c8, 0xcd6431c4c5d3134a, 0x271c8c7210ea435a, 0xe7ca9dfa77d9dde7,
      0x43f90ce2fd86fa05, 0x2])))) (.fork (.fork (.leaf 0x19e726ac98b) (.leaf 0x3aacc182ed89b3))
      (.leaf 0x1dfd68f59ed))) (.fork (.fork (.fork (.leaf 0x2bf47d3) (.leaf 0x4014109))
      (.leaf 0x18c954354c7)) (.fork (.fork (.leaf 0x540cbe7)
      (.leaf 0x90fa1be72a1c8a3b34e9f36ecd612b889a2)) (.leaf 0x243d7cddf21))))))

/-- A part of `db6_11`. -/
def db6_11_24 : Bank ℕ :=
  .fork db6_11_22 db6_11_23

/-- A part of `db6_11`. -/
def db6_11_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fdc7f1) (.leaf 0x22ff81fe053)) (.fork
      (.leaf 0x1667319cbef) (.leaf 0xdba31a8c032f9cbad1fdc7e71f3c0a3))) (.fork (.fork
      (.leaf 0x38fc7f7) (.leaf 0x54c40a5)) (.leaf 0x1cab54a54e3))) (.fork (.fork (.fork
      (.leaf 0x6dc5b6f) (.leaf 0x90fa43490a8edb)) (.fork (.leaf 0x1ded36c4d69) (.leaf
      (words [0xf82e989c022b88aa, 0x4d5f31ecc713120b, 0xee579b3a84da435d, 0xa77e9dde72b9c9c5,
      0x6e818a0608171f3, 0xee07e81f207a81ca, 0x90d62ff8bce2e586, 0x90f6436])))) (.fork (.fork
      (.leaf 0x270c9a5) (.leaf 0x1b273068c18)) (.leaf 0x6d05b1d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ad4eb3) (.leaf 0x5df97745da97602fdc838)) (.fork (.leaf 0x7cacc69)
      (.leaf 0x6dd57b1))) (.fork (.fork (.leaf 0x7c24889) (.leaf 0x21b486ca073817cdaf))
      (.leaf 0x1df55ecd76d))) (.fork (.fork (.fork (.leaf 0x12b704e4091)
      (.leaf 0xc7b31c4bb1297091c)) (.leaf 0x77f4ead)) (.fork (.fork (.leaf 0x6804b03)
      (.leaf 0x8181c9c5e0177d35fcd5f3018bb72c00afc2b90ade26ac842)) (.leaf 0x8185de1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2be0af62bd0af2) (.leaf 0x5e496525448ed2)) (.fork
      (.leaf 0x1a2b31acc0d) (.leaf 0x1235))) (.fork (.fork (.leaf 0x5df4837) (.leaf 0x13d84f10d1d))
      (.leaf 0x1dfd59fd62d))) (.fork (.fork (.fork (.leaf 0x81fe07d)
      (.leaf 0x90f21bc7cf5f0a36ecd752bd89b6)) (.leaf 0x5874ea5)) (.fork (.fork
      (.leaf 0x13692aa4a9b) (.leaf 0x2ff4be82f88abc2ae8a6320f07d3)) (.leaf 0x8135c8d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x59d5671) (.leaf 0x6881a166830990)) (.fork (.leaf 0x58c4d73)
      (.leaf 0x36bc7f7))) (.fork (.fork (.leaf 0x150f)
      (.leaf 0x7731dc63b34dab3180c4a3018be82edc8421f987cf)) (.leaf 0x1f0b63358b7))) (.fork (.fork
      (.fork (.leaf 0x1ca3049c0df) (.leaf 0xa882a18a84)) (.leaf 0x14c74e0d369)) (.fork (.fork
      (.leaf 0x3b04bb7) (.leaf 0xdbf306898a24707f71f3c0d5)) (.leaf 0x81edf37)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x248c91d) (.leaf 0x13d84a61158406089f)) (.fork
      (.leaf 0x6294c05) (.leaf 0x207036c8dae3584c6e))) (.fork (.fork (.leaf 0x14d7215c825)
      (.leaf 0x7c9c127)) (.leaf 0x5ee5679))) (.fork (.fork (.fork (.leaf 0x7c2df07)
      (.leaf 0x8be22ee8ba4ed4)) (.fork (.leaf 0x207736e4d83) (.leaf 0x36acc6a3170bad))) (.fork
      (.fork (.leaf 0x21a7) (.leaf 0xee03b20ec636fcc0b2ec4a6322f085a215084d20f08361f64107))
      (.leaf 0x205f6d75b3b)))) (.fork (.fork (.fork (.fork (.leaf 0x533d4cb)
      (.leaf 0x81a1f2877a1ca831948a8)) (.fork (.leaf 0x31ecc67) (.leaf 0xed13b34daf360c7f7)))
      (.fork (.fork (.leaf 0xc07260c923) (.leaf 0x6ce9b2662c18a63b84d6a3060bb72e989b32684987))
      (.leaf 0x6cad8ab))) (.fork (.fork (.fork (.leaf 0x179b046c0b7) (.leaf 0x3060c16302ca5d))
      (.leaf 0x90fcedf)) (.fork (.fork (.leaf 0x7c3caf3) (.leaf 0x243290ba2ee86fa1bc3b24daf))
      (.leaf 0x22fd77fddd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a4c65)
      (.leaf 0x6d01a006300ec03600aff)) (.fork (.leaf 0x7284c5f)
      (.leaf 0x243290ba2fc86fa1bc3b24daf22e88a122507f7))) (.fork (.fork (.leaf 0x6c7c855) (.leaf
      (words [0xfe2bd89be26d88a8, 0xea236acd7f3194a, 0xb34ec03af0eb63ab, 0x681d20707761dc43,
      0x22ff81ea07]))) (.leaf 0x1b2d5db575b))) (.fork (.fork (.fork (.leaf 0x31d4131)
      (.leaf 0x81c4ecd3afcdb031c47ec)) (.leaf 0x6cd4eb5)) (.fork (.fork (.leaf 0x5d4cabd)
      (.leaf 0x207b6cf18f06398ebf3018b0321180c1)) (.leaf 0x243f72edc99)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18ea63a18e663918e2) (.leaf 0x31e8c703198bb7)) (.fork (.leaf 0x6cecd83) (.leaf
      (words [0xe22b80a5d266c84e, 0xcc532e98b022ba8a, 0x5d8d6b357cc71316, 0x93a84daf369cd833,
      0xdfc72f1b5a3b44ec, 0x8a05c8131f2e77f9, 0x8bfa2fc86fa1bc86, 0x243290aa428])))) (.fork (.fork
      (.leaf 0x18bb26fc981) (.leaf 0xeab35f8bb62b949b3)) (.leaf 0x1c8568259df))) (.fork (.fork
      (.fork (.leaf 0x2a247d9) (.leaf 0x7cd1f327cb9f2c)) (.leaf 0x18af53b54c5)) (.fork (.fork
      (.leaf 0x5374be9) (.leaf 0x2ab07f71f200a3)) (.leaf 0x24337cb5f1b))))))

/-- A part of `db6_11`. -/
def db6_11_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x222c887) (.leaf 0x90d61b5)) (.fork
      (.leaf 0x5decbfd) (.leaf 0x86f1f2e7cb1f267c91f227c2cec9))) (.fork (.fork (.leaf 0x453488b)
      (.leaf 0x68ec13b)) (.leaf 0x204954254ff))) (.fork (.fork (.fork (.leaf 0x1dcc7729dc87719dc4)
      (.leaf 0x3b40c502240113)) (.fork (.leaf 0x1f3b36ecd75) (.leaf 0xed33b40ea136c0c71))) (.fork
      (.fork (.leaf 0x26f49b3) (.leaf 0x1c933b34dbf2edc7d9)) (.leaf 0x1ddd6d6db27)))) (.fork (.fork
      (.fork (.fork (.leaf 0x10e843990e443890e0) (.leaf 0x6d01b366cb1b22305c858)) (.fork
      (.leaf 0x81dcc79) (.leaf 0x5e097805df977a))) (.fork (.fork (.leaf 0x21bb22ec889)
      (.leaf 0x7731dc63b34dab3180c4a3018be82edc8aa1fb47d3)) (.leaf 0x20715ed5783))) (.fork (.fork
      (.fork (.leaf 0x152504940a3) (.leaf 0x207e7cf5f1977a1dd772f8ecd3aacc7b2bb07ce))
      (.leaf 0x20593b84ebd)) (.fork (.fork (.leaf 0x7214ae1)
      (.leaf 0x20616ce9b246c89b1c63716303b84c162bd4a6326ac91d21680c102e40a3))
      (.leaf 0x21af77cddc5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3014c01)
      (.leaf 0x585160a5800aad)) (.fork (.leaf 0x1b4d3134c17)
      (.leaf 0x86adb5363a8986228089c22308541fdc7d9))) (.fork (.fork (.leaf 0x62d4843)
      (.leaf 0x3978d1e2a7895e)) (.leaf 0x18bf5e0d747))) (.fork (.fork (.fork (.leaf 0x21440cd)
      (.leaf 0x81fe0713b34ebf36c0c7122c0131)) (.leaf 0x5e4ced3)) (.fork (.fork
      (.leaf 0x14ff2c0caa9) (.leaf
      (words [0x5a211883c20a07d8, 0x91c22c88aa22308, 0x16cbb12bb0ae5297, 0x28189df63ad8c673,
      0x243]))) (.leaf 0x21ab72a5c8b)))) (.fork (.fork (.fork (.fork (.leaf 0x17a05e7979c5e69798)
      (.leaf 0x81820568130d7d2c089c2)) (.fork (.leaf 0x629cd69) (.leaf 0xdab31e8bad))) (.fork
      (.fork (.leaf 0x5db49ad) (.leaf 0x1f3a3128bb72c00aec2b88aa929889b3)) (.leaf 0x206f63c58bb)))
      (.fork (.fork (.fork (.leaf 0x206d04c40fd) (.leaf 0x5d197445d09740)) (.leaf 0x5d8d4dd))
      (.fork (.fork (.leaf 0x4894be5) (.leaf 0x2ab07f71f240c102dc0a3)) (.leaf 0x22eb7c8df11))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9c1) (.leaf 0x5d616185360997)) (.fork
      (.leaf 0x18eb31acc03) (.leaf 0xed12fa0bb71fdc0a3))) (.fork (.fork (.leaf 0x589c833)
      (.leaf 0x1b526348ed2)) (.leaf 0x1b2d58b5619))) (.fork (.fork (.fork
      (.leaf 0x204c812a048811a044) (.leaf 0x9af)) (.fork (.leaf 0x396ce47) (.leaf 0x7cf))) (.fork
      (.fork (.leaf 0x3594ae3) (.leaf 0x175c53709a3)) (.leaf 0x77bdcaf)))) (.fork (.fork (.fork
      (.fork (.leaf 0x54c552f) (.leaf 0x228089622307e71f607ce)) (.fork (.leaf 0x13b335ccd19)
      (.leaf 0x81c0ed136bcc7c31c47f7))) (.fork (.fork (.leaf 0x256c947)
      (.leaf 0x7c85f157c297aa5e9167a599153a3b74ecd36acd753198bfb2f8cbb72bd89b3))
      (.leaf 0x1c93634d8a1))) (.fork (.fork (.fork (.leaf 0x1a0904240cd)
      (.leaf 0x207126cc98b1fc07ce)) (.leaf 0x1507451d0e3)) (.fork (.fork (.leaf 0x33ecba7)
      (.leaf 0xc183058c042ec091c21180c1)) (.leaf 0x77e5de3))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35dcd73) (.leaf 0x35f0d7235a0d5e2eb47e6)) (.fork (.leaf 0x77a4c69)
      (.leaf 0xed1360cc7131247f7))) (.fork (.fork (.leaf 0x1b7922e4855)
      (.leaf 0x86f8c7b31bcc4c31288be22c48aa228089a1fdc7ed)) (.leaf 0x1c955e4d75d))) (.fork (.fork
      (.fork (.leaf 0x103704ec07b) (.leaf 0x243681f605f)) (.leaf 0x72d4ea3)) (.fork (.fork
      (.leaf 0x6274ae5) (.leaf 0x6d09b406ce99f267798ac5dbd759590d4da3ab0d6c3034aeb265c84a))
      (.leaf 0x7c85dd9)))) (.fork (.fork (.fork (.fork (.leaf 0x1a3468c9a3068b9a2c)
      (.leaf 0x77f9df477a8ea92bb89ae)) (.fork (.leaf 0x1cab369cd65)
      (.leaf 0x6ce1b30679d8c03a84c162e98aff2974856))) (.fork (.fork (.leaf 0x1b2926a4995)
      (.leaf 0xad)) (.leaf 0x1f3f68f59f7))) (.fork (.fork (.fork (.leaf 0x312c88b)
      (.leaf 0x45dc139)) (.leaf 0x19f953dd4cf)) (.fork (.fork (.leaf 0x152931acbe7) (.leaf
      (words [0xb426a491d20900a3, 0x8d5e2f8cae226f89, 0x3d14ee3b18d6c358, 0xe58b162258794fe5,
      0xc9872517ae597162, 0x22fd72a1ca07279]))) (.leaf 0x814e045))))))

/-- A part of `db6_11`. -/
def db6_11_27 : Bank ℕ :=
  .fork db6_11_25 db6_11_26

/-- A part of `db6_11`. -/
def db6_11_28 : Bank ℕ :=
  .fork db6_11_24 db6_11_27

/-- A part of `db6_11`. -/
def db6_11_29 : Bank ℕ :=
  .fork db6_11_21 db6_11_28

/-- A part of `db6_11`. -/
def db6_11_30 : Bank ℕ :=
  .fork db6_11_14 db6_11_29

/-- A part of `db6_11`. -/
def db6_11_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x8176049)) (.fork
      (.leaf 0x153531c4be9) (.leaf
      (words [0x1d21107e71f200a3, 0x4be32eb4a63261c9, 0x99d65c36ecc6b2fc, 0xc6d71a1c63e58c65,
      0x7c71dd])))) (.fork (.fork (.leaf 0x31ac8a9) (.leaf 0x494c0d5)) (.leaf 0x1b2953a54d5)))
      (.fork (.fork (.fork (.leaf 0x1b2e6cb1b2a6ca1b26) (.leaf 0x7cf1f327ca0eb32bd89b6)) (.fork
      (.leaf 0x1cbb36ecd61) (.leaf 0x8bf1f3e7cb1f247c89b786d699fe3b44db831e8bf72e98b012bd88aa)))
      (.fork (.fork (.leaf 0x1b2f26ac99b) (.leaf 0x10ef)) (.leaf 0x206968ada01)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3604d7f) (.leaf 0x3ff0ff23fa0fde)) (.fork (.leaf 0x77d4c73)
      (.leaf 0x3b44ecd3b08daf360cc71316c8941fdc7c9))) (.fork (.fork (.leaf 0x721c887)
      (.leaf 0x26cc7f01fb07ce)) (.leaf 0x1caf5ec575d))) (.fork (.fork (.fork (.leaf 0x10ff0304087)
      (.leaf 0x243d81c4ecd3afcdbb36c0c712edcba72bd4a6326cc85a)) (.leaf 0x72f4ea5)) (.fork (.fork
      (.leaf 0x62b4aed) (.leaf 0x5e0177d35fcc0726ac0c1)) (.leaf 0x7ca5de3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2a50a922a40a8e) (.leaf 0x5d7961e5378e9e35789a1)) (.fork
      (.leaf 0x18fb31ecc03) (.leaf 0x3b44d81314cbb71fdc0a3))) (.fork (.fork (.leaf 0x165b226c82d)
      (.leaf 0x3b08ea42edc7f6)) (.leaf 0x1b3f590d61b))) (.fork (.fork (.fork (.leaf 0x8156051)
      (.leaf 0x1dd3)) (.fork (.leaf 0x12913b44e4f) (.leaf 0x8b3))) (.fork (.fork (.leaf 0x3ab4aed)
      (.leaf 0x9bc26a099e24747c8)) (.leaf 0x7c35c8d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x581d601) (.leaf 0x3170c523120bad)) (.fork (.leaf 0x14cd)
      (.leaf 0x1f2c7c88eb43ac8d72))) (.fork (.fork (.leaf 0x13b526d495b)
      (.leaf 0x21b27ccdf217c54dab)) (.leaf 0x62c58a7))) (.fork (.fork (.fork (.leaf 0x1b1f037c0d5)
      (.leaf 0x6270c0429749b3215c84b1fdc7ce)) (.leaf 0x453d14b)) (.fork (.fork (.leaf 0x3044bad)
      (.leaf 0x5468c1b2ab091d213811b03040b7)) (.leaf 0x77fdded)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2254891) (.leaf 0x90de2fd)) (.fork (.leaf 0x178d3124bfd)
      (.leaf 0x22f386d60738178d7f2c009c0))) (.fork (.fork (.leaf 0x489c829) (.leaf 0x6cd40d7))
      (.leaf 0x2061547d501))) (.fork (.fork (.fork (.leaf 0x775ddd1) (.leaf 0x582098f)) (.fork
      (.leaf 0x8134d81) (.leaf 0x1de67778ed13a84dbf36bcc6f319cc61))) (.fork (.fork
      (.leaf 0x7c8c9b3) (.leaf 0x1a1c3b34dbf31f8c173034bb72e9c89d2240843)) (.leaf 0x1ded6dc5b2f))))
      (.fork (.fork (.fork (.fork (.leaf 0x457d15b) (.leaf 0x8131f0c7731c8c311c88c)) (.fork
      (.leaf 0x3144c47) (.leaf 0x163c53f0ebc35f09bd))) (.fork (.fork (.leaf 0x22ff22fc893) (.leaf
      (words [0x5a20f08321f9c7d2, 0x48be22a08a0222c8, 0xedcba62a889b3268, 0x43128c062fa0be42,
      0xecd35d8d623180c5, 0xf14f853994de531c, 0x5899604549150653, 0x5c58f963a58d162a,
      0x17ba5ec179c5de96, 0xd71b5268718ea639, 0x206a8189f2a6]))) (.leaf 0x22f35ecd795))) (.fork
      (.fork (.fork (.leaf 0x161d037c0af) (.leaf 0x20713aa0bb0298c9b321687ce)) (.leaf 0x818cebf))
      (.fork (.fork (.leaf 0x7264ae5) (.leaf
      (words [0xba22a888c20f07f7, 0xae52aa4a5c26ac8, 0x1cbf02f90af62bb, 0xe35f0c7e3180c173,
      0x51a3b84ebe36a8d7, 0x718da62f189e59ed, 0x7c218f863]))) (.leaf 0x21b577cddcb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x303cc0b) (.leaf 0x5d697505d18ab7)) (.fork
      (.leaf 0x1b57314cc1b) (.leaf
      (words [0xe226d899b22e87d8, 0xc7931ccc1b2bd8a, 0xb84ebf36fcd83360, 0x781da0587cf9f223,
      0x242])))) (.fork (.fork (.leaf 0x18c92224843) (.leaf 0x3af8d7e2bf89be))
      (.leaf 0x18f95ee5741))) (.fork (.fork (.fork (.leaf 0x22d4131)
      (.leaf 0x81fe0715d9975c3afcdbf36c0c7131a0c482ff0bb020887ed)) (.leaf 0x62a4ea9)) (.fork (.fork
      (.leaf 0x54c4aa5) (.leaf 0x174e5d2960a53694d82a9498b)) (.leaf 0x21b572cdc8b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x90aa2ea86a8da7)) (.fork (.leaf 0x62ecd83)
      (.leaf 0x90aa4288bfa2fc86fa1bc72cdc9e3b44ec9369cd5f2b889a2))) (.fork (.fork (.leaf 0x5dec9c3)
      (.leaf 0x7731dc63b34dab3180c4a3018be82edcaa91fb47cf)) (.leaf 0x207b63ed8bf))) (.fork (.fork
      (.fork (.leaf 0x21b904e4107) (.leaf 0x5ed17b25ec17ae)) (.leaf 0x5db54e7)) (.fork (.fork
      (.leaf 0x4a64c5b) (.leaf 0xbfc2fa0aac247483c02dc0a3)) (.leaf 0x22e97ca5f17))))))

/-- A part of `db6_11`. -/
def db6_11_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20bc82d) (.leaf 0x2427818e05f)) (.fork
      (.leaf 0x1743300cbf9) (.leaf 0x62b18a63ab0d7e35b0afe26ac987))) (.fork (.fork
      (.leaf 0x20f47f7) (.leaf 0x58ec0af)) (.leaf 0x53ed4e7))) (.fork (.fork (.fork
      (.leaf 0x1c8c7229c887219c84)
      (.leaf 0x63f18f263a18de63518ca63018b662b18a25d11604531138449111043f100c1)) (.fork
      (.leaf 0x1dff36fcd6b) (.leaf
      (words [0xa024748ae1f487c8, 0x8aec2b889c026889, 0x180bf82fb0ba62bd, 0xe35d4d6b31ecc6a3,
      0xc8672116243a84d7, 0xe9c9e7271c987231, 0x7ce9f1c77e9dde72, 0x6081720588122046,
      0xa07c81ea07281ba0, 0xd62ff8bce2e581f, 0x90f64369])))) (.fork (.fork (.leaf 0x725c9a5)
      (.leaf 0x6cecee136fc9b3)) (.leaf 0x1c856d1db25)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b0cebd) (.leaf 0x5e097785db97642ff483c)) (.fork (.leaf 0x7cdcc7b)
      (.leaf 0x17b85eb97a4))) (.fork (.fork (.leaf 0x7c848a1) (.leaf 0x30689b31fc07ce))
      (.leaf 0x1f075e1d773))) (.fork (.fork (.fork (.leaf 0x139f037c099)
      (.leaf 0x81d9df672d8c7d31c0bb1)) (.leaf 0x1f0f3b4ceb3)) (.fork (.fork (.leaf 0x1a2d)
      (.leaf 0x5e0177d35fcd623010bb726ac0c1)) (.leaf 0x81adde3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c04afd) (.leaf 0x5e996665498da6)) (.fork (.leaf 0x6c74c15) (.leaf 0xab7)))
      (.fork (.fork (.leaf 0x1793224c839) (.leaf 0x1ddc7720d6b2ba89aa)) (.leaf 0x2045591d63f)))
      (.fork (.fork (.fork (.leaf 0x86d61af)
      (.leaf 0x81fe07181258d262a17ae3afcc713068c102ff0bf62fc8ae8298c8b3)) (.leaf 0x58d4eb5)) (.fork
      (.fork (.leaf 0x4fd4a9f) (.leaf 0x17b85d19744586160a54c152636e0ab6260c8b9215482d))
      (.leaf 0x819dca7)))) (.fork (.fork (.fork (.fork (.leaf 0x17505d3974c5d29748)
      (.leaf 0x7281c967230d5f2b909a4)) (.fork (.leaf 0x590cd83) (.leaf 0xc7222a87f7))) (.fork
      (.fork (.leaf 0x58749a1) (.leaf 0x1de27731b2f6c70ebe35acc182edcae9298c9c326cc91d))
      (.leaf 0x1f1d636d8b1))) (.fork (.fork (.fork (.leaf 0x1dc5041c0eb) (.leaf 0xc7231c0c6e))
      (.leaf 0x1c954f553a5)) (.fork (.fork (.leaf 0xedd3184bb7) (.leaf 0x262891d1fdc0d702dc0a3))
      (.leaf 0x7c75f09)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x260c981)
      (.leaf 0x13ec4ab116c40b08b3)) (.fork (.leaf 0x62bcc05) (.leaf
      (words [0x5a21188281f3c0a3, 0x89ac24708b222508, 0x14cba72b78a6326d, 0x35f8d763588c6e3,
      0x4f63b84ec936fcd8, 0x8111f087289])))) (.fork (.fork (.leaf 0x53bc829) (.leaf 0x81dc13b))
      (.leaf 0x18af58b5605))) (.fork (.fork (.fork (.leaf 0x7c55f11) (.leaf 0x100f)) (.fork
      (.leaf 0x868cdab) (.leaf 0x86fa1bc86c8c7e31c4c6a3180c06298c8bb))) (.fork (.fork
      (.leaf 0x2423) (.leaf 0x5e80eda36fcc0a300ca63266c89c21688541f6411b)) (.leaf 0x206b6da5b41))))
      (.fork (.fork (.fork (.fork (.leaf 0x538d4e1) (.leaf 0x20627c89de27288c69)) (.fork
      (.leaf 0x3a7cd5f) (.leaf 0x1f2c3b34dae35d4c7222c08a41fdc7ed))) (.fork (.fork
      (.leaf 0x26b4923) (.leaf 0x6ce9b266c718a63b84d6a3060bb726cc7e6)) (.leaf 0x6ced8bb))) (.fork
      (.fork (.fork (.leaf 0x17bb04ec0b9) (.leaf 0x1b4668198be62a98a03b34c4c3118c183058c062108107))
      (.leaf 0x48a4fa9)) (.fork (.fork (.leaf 0x7cb4af3) (.leaf
      (words [0xb12254889215c7e7, 0x8c162e98a8825208, 0x5acd1c33f8c72312, 0xc3948e4838f8d733,
      0xfa23e80ee13b44e5, 0x8936049591163e98, 0x86cd513535d3664d, 0x22f5])))
      (.leaf 0x2427778dddb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ccc6f)
      (.leaf 0x6d31a0c6330ecc)) (.fork (.leaf 0x72acc69) (.leaf 0x3b84ed13b08d8331247f7))) (.fork
      (.fork (.leaf 0x6c9c85b) (.leaf
      (words [0x8821188281fdc7ce, 0xaa926cc89422288, 0x194ba72c00af62bb, 0x43b34dbb36acd7f3,
      0xdc47291c8653f0ed, 0xf60648119dec7789, 0x90]))) (.leaf 0x1b3b5df575b))) (.fork (.fork (.fork
      (.leaf 0x36ac127) (.leaf
      (words [0x5a21508421fc47ed, 0x8bb72bf8ae2298c8, 0x31cecd3aa8c74301, 0xa63a98be62f18ba5,
      0x20446cf9b2]))) (.leaf 0x6d84ee1)) (.fork (.fork (.leaf 0x17672bacab7) (.leaf 0x9c026f87ce))
      (.leaf 0x243f72edca1)))) (.fork (.fork (.fork (.fork (.leaf 0x18fe63f18fa63e18f6)
      (.leaf 0x4af12b24aa0e512a48952)) (.fork (.leaf 0x35d4d61) (.leaf
      (words [0xe226f091d22987c8, 0xcc713174c532bb0a, 0xee57b135acd5f31e, 0x472b9c9e7271c8a5,
      0xf177c51dde7729cb, 0xce07c81ca05e8151, 0x90f62ff8b])))) (.fork (.fork (.leaf 0x6324983)
      (.leaf 0x18f15ec14c736c0c712ed88be22807cf)) (.leaf 0x1cb168d59e5))) (.fork (.fork (.fork
      (.leaf 0xaa920947d9) (.leaf 0x22ea8ba22e4)) (.leaf 0x18b753dd4c5)) (.fork (.fork
      (.leaf 0x539cbe9) (.leaf 0x59a8c7b3068c062fb0be8298c8a822207d31f3c0a3))
      (.leaf 0x24337ccdf21))))))

/-- A part of `db6_11`. -/
def db6_11_33 : Bank ℕ :=
  .fork db6_11_31 db6_11_32

/-- A part of `db6_11`. -/
def db6_11_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x498124) (.leaf 0x816e051)) (.fork
      (.leaf 0x58c4bef) (.leaf 0x36fcc032168854))) (.fork (.fork (.leaf 0x222c7ed)
      (.leaf 0x4fe4139)) (.leaf 0x54054dd))) (.fork (.fork (.fork (.leaf 0x6d2db47)
      (.leaf 0x81ea0708198ec32bf89be)) (.fork (.leaf 0x7764d6b) (.leaf
      (words [0xbc24748aa22987c8, 0x8c603018aec2b889, 0x690d7535acc7e319, 0x672117a45e6cea13,
      0xdde72d9c9f7231c8, 0xce1bb86adf2a77a9, 0x243d90d62ff8b])))) (.fork (.fork (.leaf 0x6d3499b)
      (.leaf 0x2ec49b3)) (.leaf 0x243f68f5a1f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3950e523940e4e) (.leaf 0x14fa53c14e65370be7)) (.fork (.leaf 0x7c64c5d)
      (.leaf 0x5e6c11b))) (.fork (.fork (.leaf 0x778c8a5) (.leaf 0xc183058ba7)) (.leaf 0x5df5767)))
      (.fork (.fork (.fork (.leaf 0x123f0304091) (.leaf 0x13ed)) (.leaf 0x1ddf3b84ead)) (.fork
      (.fork (.leaf 0x678cae5) (.leaf 0x1b1d306899a)) (.leaf 0x8135dcd))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2b90ae22b80ade) (.leaf 0x5de163853e0eb835e09b5)) (.fork
      (.leaf 0x680cc0f) (.leaf 0xbe9))) (.fork (.fork (.leaf 0x5d7483b) (.leaf 0x81c1cb031cc8b0))
      (.leaf 0x58f5627))) (.fork (.fork (.fork (.leaf 0x81ce06f)
      (.leaf 0x7cd5dcd72f9cb672c0ecd3afcea931f0c712c088bc22e88b01f64131)) (.leaf 0x53c4eb5)) (.fork
      (.fork (.leaf 0x2a3ca85) (.leaf 0xc4b22f88aa228085a20f0828)) (.leaf 0x7cd5cb5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x163858d963458c9630) (.leaf 0x54715125420aa4)) (.fork
      (.leaf 0x549cda7) (.leaf 0xed11fdc7d9))) (.fork (.fork (.leaf 0x53bc9ad) (.leaf
      (words [0xb629749b3262c983, 0x94d83ab0d6c2fc8a, 0x8f962c5449508540, 0xf628d76e5db17445,
      0x81759fd67c58a]))) (.leaf 0x1ded63bd8ab))) (.fork (.fork (.fork (.leaf 0x1b7904e40d5)
      (.leaf 0x1b646890dab31a8c642eb48a82298841)) (.leaf 0x4a6d285)) (.fork (.fork
      (.leaf 0xdbf31ecbad) (.leaf 0x3b347f71f987c8)) (.leaf 0x819df23)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22cc8af) (.leaf 0x4e592564458fd63058857)) (.fork
      (.leaf 0x17bb31ecbf9) (.leaf
      (words [0xbc227088c1fb00a3, 0x4ae2297498722f88, 0xfa0bb72bf8af62bb, 0xa6cd1a265e98d7f2,
      0xdfa7799c9c6d21b3, 0x207c8181f3e7cf1])))) (.fork (.fork (.leaf 0x4ff48bd) (.leaf 0x777411d))
      (.leaf 0x243f54ed521))) (.fork (.fork (.fork (.leaf 0x77d5def) (.leaf 0xd0b)) (.fork
      (.leaf 0x206736acd83) (.leaf 0x3b40dbf31e0ba6))) (.fork (.fork (.leaf 0x819c9bf)
      (.leaf 0x21bb6de1b4c6d19a1c63718d236fc99b222c85a21507cf)) (.leaf 0x1f3f6de5b31)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4ead3a9) (.leaf 0x8179f1e7779c9e316c89e)) (.fork
      (.leaf 0x22ef31bcc51) (.leaf 0xed13b34d8331c47f7))) (.fork (.fork (.leaf 0x2ba49a9)
      (.leaf 0x6390ee035a4c602edcaec2b889b326840d7)) (.leaf 0x67c58b9))) (.fork (.fork (.fork
      (.leaf 0x175d037c0b9) (.leaf 0x20716d31b3b5ed15023a94c192edcba72b889b3210c7ce))
      (.leaf 0x86ccecd)) (.fork (.fork (.leaf 0x773cae9) (.leaf
      (words [0x5a2138844210883c, 0x48be22a88a022308, 0xfa0ba62c00aec297, 0x53694d85338c172,
      0x1b1c67c18b]))) (.leaf 0x22f377cddd5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3154c51) (.leaf 0x6c999e66298aed)) (.fork (.leaf 0x722cc4b)
      (.leaf 0x3b84ed1360cc4922807f7))) (.fork (.fork (.leaf 0x677c84b) (.leaf
      (words [0xaa21188281fdc7ce, 0xcaec2ba09b322c48, 0x6acd6a319cc482e9, 0x27771dc47218dbb3,
      0x86f21b28119de]))) (.leaf 0x1a0d5e2d74f))) (.fork (.fork (.fork (.leaf 0x2fa40a5)
      (.leaf 0x1a13)) (.leaf 0x6834ecd)) (.fork (.fork (.leaf 0x16312bccab3)
      (.leaf 0x6dc4c713068c18266091d21180c1)) (.leaf 0x22fd72f5c97)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63058bd) (.leaf 0x22e88b022987f1)) (.fork (.leaf 0x68ecdbb)
      (.leaf 0x24288689de97779dc87719dc4369cd6b2bb09ac))) (.fork (.fork (.leaf 0x18ab26ac983)
      (.leaf 0x1ca27210eab36acd6b31f8bb72eb4ae926f89b4)) (.leaf 0x6cc59f9))) (.fork (.fork (.fork
      (.leaf 0x99521547c9) (.leaf 0x68f9a3c68e9a38)) (.leaf 0x536d4c7)) (.fork (.fork
      (.leaf 0x14c7301cbe5) (.leaf 0x123443d0bfc2fe8be920c07c9)) (.leaf 0x22ff7cddf15))))))

/-- A part of `db6_11`. -/
def db6_11_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213c84b) (.leaf 0x81de065)) (.fork
      (.leaf 0x5db4bfd) (.leaf 0x1dde7761b2a63698bc62c18ae6278ee13ab0d6c3004af72bb09b5262c840)))
      (.fork (.fork (.leaf 0x3e9c829) (.leaf 0x62ac0c3)) (.leaf 0x53ed4f5))) (.fork (.fork (.fork
      (.leaf 0x1cb472c9cb072b9cac) (.leaf 0x301898621180c1)) (.fork (.leaf 0x1f27369cd75)
      (.leaf 0x8bf0ed136fcdaf31c48aa))) (.fork (.fork (.leaf 0x77249ab)
      (.leaf 0x1b7b63e0db831f8c7c305cc0b)) (.leaf 0x6ccdb29)))) (.fork (.fork (.fork (.fork
      (.leaf 0xfc63f10fc23f00fbe) (.leaf 0x67f99f467a99e0303484c)) (.fork (.leaf 0x817cc5f)
      (.leaf 0x540950053f94fc))) (.fork (.fork (.leaf 0x81948a5)
      (.leaf 0x16265398ec33a80bb72b889be26cc9a224740d5)) (.leaf 0x20535e5d783))) (.fork (.fork
      (.fork (.leaf 0x14eb03ac0a5) (.leaf 0x86f1f3d7c85f0a36ecd752bd89b6)) (.leaf 0x7cdceb3))
      (.fork (.fork (.leaf 0x6d0cb01)
      (.leaf 0x8bf205281118da5e2164853fceda3604c793004ba7297098022a888c216883c))
      (.leaf 0x7765dc7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fc4bed)
      (.leaf 0x3060c0e3010a5d)) (.fork (.leaf 0x6cc4c1b) (.leaf 0xbb72e987f7))) (.fork (.fork
      (.leaf 0x215c843) (.leaf 0x77f9df477a8eab)) (.leaf 0x243f59ed661))) (.fork (.fork (.fork
      (.leaf 0x243490ca43090ba42c) (.leaf
      (words [0xbb22bc8a0225088a, 0x8ae2298c9c026888, 0x1c4c6a2edcb002bc, 0x23b34ea936ecdab3,
      0xdd872d5cb272a1ca, 0xca056812a0447cd1, 0x207f81]))) (.leaf 0x5dc4eb3)) (.fork (.fork
      (.leaf 0x14ed2bb4aa9) (.leaf 0x1f3f7c99b656ce1b366cc0dbf35d8c69)) (.leaf 0x7265c85)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5ddd775) (.leaf 0x7c79f147c28d732bd89b6)) (.fork
      (.leaf 0x5decd81) (.leaf 0xec1))) (.fork (.fork (.leaf 0x5d14987) (.leaf
      (words [0xb72aa09b326a8838, 0xc062fdcbe82f94b, 0x5d8d623174c4a306, 0x93af8dbe3600d7e3,
      0x63c54714f953d14e, 0x717745da97605901, 0x6cb9b2a6c99b226c, 0xcc7719ca07211b36, 0x77b1d])))
      (.leaf 0x2053634d8bf))) (.fork (.fork (.fork (.leaf 0x1f2304940f5) (.leaf 0x14d053394ca))
      (.leaf 0x58cd4f3)) (.fork (.fork (.leaf 0x43acbed)
      (.leaf 0x6ce950831a8c4c3058c0d3014bb12ab0a5d261c85a1fdc7c803040b7))
      (.leaf 0x21b57ccdf0b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49a9)
      (.leaf 0x48e122e4890e503440951)) (.fork (.leaf 0x18c93124c03)
      (.leaf 0x8bf22e87cb9f177765c953b44ea036ecd6131c4ae22b808b222b80a3))) (.fork (.fork
      (.leaf 0x153922e4823) (.leaf 0x2668986)) (.leaf 0x19f958dd60f))) (.fork (.fork (.fork
      (.leaf 0x1f347cc9f307cb9f2c) (.leaf 0x1135)) (.fork (.leaf 0x36e4daf) (.leaf 0xdbb))) (.fork
      (.fork (.leaf 0x2b8ca63) (.leaf 0x5924109)) (.leaf 0x6dedb67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x540d501) (.leaf 0x81e9f3a77e9cba31ec8ba)) (.fork (.leaf 0x4514d07)
      (.leaf 0xed136bcd8331c47f7))) (.fork (.fork (.leaf 0x3adc9b7)
      (.leaf 0x7ce9f387224ecd36f8c7e31ecae22b80139)) (.leaf 0x62dd89d))) (.fork (.fork (.fork
      (.leaf 0x18e504940c1) (.leaf 0x2071303c9b3262c8bb1f3811b)) (.leaf 0x21b340cd00b)) (.fork
      (.fork (.leaf 0x81ecaff) (.leaf 0x306c7c804e412503540c1)) (.leaf 0x243d77f5ddf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3594d5f) (.leaf 0x9c026d89ac268891d)) (.fork
      (.leaf 0x773cc53) (.leaf 0x7c88ee13b44c7231247f7))) (.fork (.fork (.leaf 0x1b5b226c855)
      (.leaf 0x207277f9df93aa4c6f2e9c9b31fc07ce)) (.leaf 0x5de5765))) (.fork (.fork (.fork
      (.leaf 0xfc1030407b) (.leaf 0x1a00678975058c54ef533cc0d262c84e)) (.leaf 0x1c9d3b74ea1))
      (.fork (.fork (.leaf 0x17832bfcabd) (.leaf 0x17805df4ebf30189ab)) (.leaf 0x7c35dc5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x68059ff) (.leaf 0x72e1cae7290e9f2b7899e)) (.fork
      (.leaf 0x7264d65) (.leaf
      (words [0x7b31c4c5d314c8a6, 0x17b95ec57935d74c, 0x151dfc77c9de0775, 0x38bf607c81ca0608,
      0x243])))) (.fork (.fork (.leaf 0x19fd26f498b) (.leaf
      (words [0xa426888541f647cf, 0x4c022ed8ae22b809, 0x4d14e335a4d6531a, 0x36dc1a3a63e58e45,
      0x1ca]))) (.leaf 0x1f0b68259f1))) (.fork (.fork (.fork (.leaf 0x2fa4827) (.leaf 0x43bc0af))
      (.leaf 0x18fd54f54c7)) (.fork (.fork (.leaf 0x150b312cbe9) (.leaf
      (words [0x6326b09a22294888, 0x4c6b3150c4a3120a, 0xa80dbb3690d6b358, 0xc7210ecd3aacea23,
      0xddc7769dd87731c8, 0x21f0877e9df877d9, 0x24288ba21be81]))) (.leaf 0x7ce5f23))))))

/-- A part of `db6_11`. -/
def db6_11_36 : Bank ℕ :=
  .fork db6_11_34 db6_11_35

/-- A part of `db6_11`. -/
def db6_11_37 : Bank ℕ :=
  .fork db6_11_33 db6_11_36

/-- A part of `db6_11`. -/
def db6_11_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x21b381d604b)) (.fork
      (.leaf 0x161b306cbef) (.leaf 0x90fe42886f1dfa77e1df677a1dca3b74eab36ecd6b2bb09ac))) (.fork
      (.fork (.leaf 0x34747ed) (.leaf 0x4d8c0a3)) (.leaf 0x1b5d54754d7))) (.fork (.fork (.fork
      (.leaf 0x6cddb35) (.leaf 0x81f207281a0ebd2c009c0)) (.fork (.leaf 0x7714d6b)
      (.leaf 0x22fc8179dde3b44daf357cc7a31c48aa))) (.fork (.fork (.leaf 0x1b3d26f4995)
      (.leaf 0x162b)) (.leaf 0x21bb68eda09)))) (.fork (.fork (.fork (.fork (.leaf 0x36c4daf)
      (.leaf 0x53f14f253a14de2f8c822)) (.fork (.leaf 0x7c14c49) (.leaf 0x20e47d9))) (.fork (.fork
      (.leaf 0x72dc8bb) (.leaf 0x1a3a319cc483068c0229749b31fc07ce)) (.leaf 0x1cbd5ef5763))) (.fork
      (.fork (.fork (.leaf 0x115d0474087) (.leaf 0x164259015025400ec23b00d8236009bd))
      (.leaf 0x1dc93b24eab)) (.fork (.fork (.leaf 0x6304b03) (.leaf 0x163e58f0bf1))
      (.leaf 0x7ce5df9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2abcaad)
      (.leaf 0x5db962e53b8eae35b89ab)) (.fork (.leaf 0x679cc0d) (.leaf 0xbb71fdc0a3))) (.fork
      (.fork (.leaf 0x1743210c839) (.leaf 0x1a0267e19ee6790c0d)) (.leaf 0x1c995975623))) (.fork
      (.fork (.fork (.leaf 0x819e065) (.leaf 0x22f37cc1f2e7cb1f15)) (.leaf 0x14c1)) (.fork (.fork
      (.leaf 0x3f14a81) (.leaf 0x1f1a7c41f0635ccaf2)) (.leaf 0x7c85ca1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x16245889620587961c) (.leaf 0x45711524520d072a18946)) (.fork (.leaf 0x539cd6d)
      (.leaf 0x77f9df477a8eac))) (.fork (.fork (.leaf 0x536499b)
      (.leaf 0x176e58e962c539cea935f8bb72eb4a6326cc91d)) (.leaf 0x62fd8ab))) (.fork (.fork (.fork
      (.leaf 0x1b47041c0d5) (.leaf 0xec236f8dbc35b0c052edcba729749b3262c98721047f71f380c1))
      (.leaf 0x22e945a5157)) (.fork (.fork (.leaf 0x317cbad) (.leaf 0x125046c10703540c102dc0a3))
      (.leaf 0x8145f11)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x229c8a5)
      (.leaf 0x2a78a942a28a8029887d9)) (.fork (.leaf 0x17a7319cbf9) (.leaf
      (words [0x7e2bd8ae829747d2, 0x4ec93af8eb636bcd, 0x289c8c7221c843b4, 0xc7c39f0472a9ca67,
      0x447cf1f3a7cb9f2, 0xca1be86ee04c812a, 0x24328bf22f98b])))) (.fork (.fork (.leaf 0x4afc8bd)
      (.leaf 0x726c11b)) (.leaf 0x207d54f5503))) (.fork (.fork (.fork (.leaf 0x1dea77a1de67791de2)
      (.leaf 0x8bb0ed5)) (.fork (.leaf 0x8184d81)
      (.leaf 0x20688189ca87289c8c7219c8436acd7f3580bad))) (.fork (.fork (.leaf 0x81149c1)
      (.leaf 0x1a3930288b9)) (.leaf 0x1f0f6d5db33)))) (.fork (.fork (.fork (.fork (.leaf 0x4a5d295)
      (.leaf 0x8141f107741c90314c890)) (.fork (.leaf 0x21b531c4c4d)
      (.leaf 0x1ca77210ea531ecc6a3060bfc24747e61f3c125))) (.fork (.fork (.leaf 0x22bc8a5)
      (.leaf 0x90ca42881a204a3b74ecd3af4dbb36bcd7f2c009c0)) (.leaf 0x5efd7ab))) (.fork (.fork
      (.fork (.leaf 0x165d04740af) (.leaf 0x81c49b3216c7ce)) (.leaf 0x81fcec1)) (.fork (.fork
      (.leaf 0x72dcadf) (.leaf 0x21bb6d70edc36a8c7e3170c173038ba724748aa22400d7))
      (.leaf 0x22e977a5dd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x306cc19)
      (.leaf 0x6c899e26288ea23588ae1)) (.fork (.leaf 0x1b6f31bcc15)
      (.leaf 0x8ba60688151f287c51deb319cc5322a0894))) (.fork (.fork (.leaf 0x18f122c4843)
      (.leaf 0xc7c31c8bb622f88b0)) (.leaf 0x19ed5dbd74f))) (.fork (.fork (.fork (.leaf 0x26e40f5)
      (.leaf 0xdbf22f87f01fb47d2)) (.leaf 0x6344ed1)) (.fork (.fork (.leaf 0x16212b84aaf)
      (.leaf 0x177b27009be)) (.leaf 0x22ef72bdc91)))) (.fork (.fork (.fork (.fork (.leaf 0x62b58ab)
      (.leaf 0x90b22ec86b0db3)) (.fork (.leaf 0x6794d65) (.leaf
      (words [0xe229748b222900d5, 0xcc71319cc162bfca, 0x69cd8335d8d6b357, 0x56ce0ed13b24ea13,
      0xdfe7779cbc7279b6, 0xfa1bc81ca0647cf9, 0x90aa4288bfa2fc86])))) (.fork (.fork
      (.leaf 0x262c981) (.leaf
      (words [0xe82edcba62aa49b3, 0xc4c3128c483018b, 0x5f8d763588c7e315, 0xa5490eab36f8d803,
      0xdc67291ca25d9967, 0xfe0647cd9dea7791, 0x90]))) (.leaf 0x63bd8e5))) (.fork (.fork (.fork
      (.leaf 0x254c7cf) (.leaf 0x67919e267819de)) (.leaf 0x5dfd4ff)) (.fork (.fork
      (.leaf 0x4e54c15) (.leaf 0x2ab07f702dc0a3)) (.leaf 0x22f57ccdf15))))))

/-- A part of `db6_11`. -/
def db6_11_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210c841) (.leaf 0x243d81f605f)) (.fork
      (.leaf 0x5d8cbfb) (.leaf
      (words [0x1c22707f71f3c0b9, 0xbe32e9cade298c9, 0x1e8c7931c4c6e317, 0xa3600d7e35d8d6d3,
      0xee13b00eb63ab0db, 0x18ba62d98b05468, 0x72e1ca272698da63, 0x78816a04477f1dd8,
      0x22fc86f20])))) (.fork (.fork (.leaf 0xed122447f1) (.leaf 0x5dd40b9))
      (.leaf 0x1dcd541d4e7))) (.fork (.fork (.fork (.leaf 0x727dc9b) (.leaf 0xe3c33f0a7c24f007b))
      (.fork (.leaf 0x7c54d77) (.leaf 0x8bf5dfd7741dce))) (.fork (.fork (.leaf 0x72c49a1)
      (.leaf 0x6de1b566d31a3a67c0dbf31e4c0c26a498d)) (.leaf 0x1cb36dc5b1d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b58ed43b48ed0) (.leaf 0x63098b862b98a4300c846)) (.fork (.leaf 0x812cc4b)
      (.leaf 0x6cfd783))) (.fork (.fork (.leaf 0x7cfc8bf) (.leaf 0x6ce9b263068c1926840d5))
      (.leaf 0x1f335ecd777))) (.fork (.fork (.fork (.leaf 0x13f704ec099)
      (.leaf 0x20713b34ebf298c9b321687ce)) (.leaf 0x7c8ceb3)) (.fork (.fork (.leaf 0x6cbcaed)
      (.leaf 0x5e0177d35fc9ab)) (.leaf 0x81f5df7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2fa0be62f90be2) (.leaf 0x215884c21087d3)) (.fork (.leaf 0x6cb4c19) (.leaf 0x999)))
      (.fork (.fork (.leaf 0x17b122c4839) (.leaf 0xc7e31a8bb12988922)) (.leaf 0x207159d5643)))
      (.fork (.fork (.fork (.leaf 0x8bce2ef)
      (.leaf 0x22f281c9f1c77f9ddc72c8ecd3aa4dbb36acd823600c713174af22ba08b2)) (.leaf 0x1757))
      (.fork (.fork (.leaf 0x5364aa9)
      (.leaf 0x24326de1b4c31f8c0a300cbad29748b8228085521348431fc47d2)) (.leaf 0x81edcbb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5d8d75f) (.leaf 0x7781dd67730d692bb89ae)) (.fork
      (.leaf 0x5d74d65) (.leaf 0xe9f))) (.fork (.fork (.leaf 0x58dc9b7)
      (.leaf 0x1b3a6cbdb1c3aacd6b3060bb72ba49b3)) (.leaf 0x1f3363d58b7))) (.fork (.fork (.fork
      (.leaf 0x1df704e40eb) (.leaf 0xeac3aa8ea8)) (.leaf 0x587d4df)) (.fork (.fork
      (.leaf 0x3f4cc17) (.leaf 0x91d1fdc0c102dc0a3)) (.leaf 0x21b37cd5f05)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x266c997) (.leaf 0xabc2ac8aa8)) (.fork (.leaf 0x62dcc07)
      (.leaf 0x165a592151a5420ee13b40bb7298c89e227088c20dc0b9))) (.fork (.fork
      (.leaf 0x15152254827) (.leaf 0x13f44ad117440d08b1)) (.leaf 0x19df587d60b))) (.fork (.fork
      (.fork (.leaf 0x7c85f1d) (.leaf 0x13bd)) (.fork (.leaf 0x90d4db3) (.leaf 0x127))) (.fork
      (.fork (.leaf 0xbed2ab4a5d) (.leaf 0x83020b882c)) (.leaf 0x6d75b49)))) (.fork (.fork (.fork
      (.fork (.leaf 0x14f853d94f453c94f0) (.leaf 0x81d1f3477d1cb431c48b4)) (.fork
      (.leaf 0xfeb35accfd) (.leaf
      (words [0xb6247489a22507f7, 0xcda7360cd752bc89, 0x9754e63b44eab36b, 0x97c89f207c41dfc5,
      0x2fc86f1f2e7cb1f2, 0x2])))) (.fork (.fork (.leaf 0x35949a3)
      (.leaf 0x90fd7b05e997925e2153e54e15205468ab8)) (.leaf 0x6d0d8c3))) (.fork (.fork (.fork
      (.leaf 0x18b503d40c3) (.leaf 0x1a096330ecc3130c463064c0d)) (.leaf 0x14d73f5cfa5)) (.fork
      (.fork (.leaf 0x814caff) (.leaf 0x36ac91c1f987c803540c1)) (.leaf 0x243377b5ddb))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31fcc7d) (.leaf 0x6da9a2a63a8daa)) (.fork
      (.leaf 0x72f4c7f) (.leaf 0x3b84ed13b08ec031c4c4930687f7))) (.fork (.fork (.leaf 0x6cec85b)
      (.leaf
      (words [0xa72bf89be22507f0, 0xd7f35b0c54314cb, 0xaf8ebc3ac8ea8360, 0xc7711c983b34ec03,
      0x81720447c11dc]))) (.leaf 0x1b715ed575b))) (.fork (.fork (.fork (.leaf 0x3b5c113)
      (.leaf 0x6cf1b3a62f98bc3afcb03)) (.leaf 0x1c8d3b34ea1)) (.fork (.fork (.leaf 0x17772bdcabd)
      (.leaf
      (words [0xfa2f98b002bf09c0, 0x8c603068c062ff0b, 0xafcd8035fcd6831f, 0x45e01648591963c3,
      0x817a05a7761dc]))) (.leaf 0x72fdcab)))) (.fork (.fork (.fork (.fork (.leaf 0x67bd9ed)
      (.leaf 0x5ef97b45ea8abc)) (.fork (.leaf 0x722cd65)
      (.leaf 0x243386ee1af7cb1f2a7c7df0a7c21f04))) (.fork (.fork (.leaf 0x19df267c98b)
      (.leaf 0xeab2ed8af626cc7e7)) (.leaf 0x1dc568259e9))) (.fork (.fork (.fork (.leaf 0x21647d9)
      (.leaf 0x3eac0af)) (.leaf 0x18c154054c7)) (.fork (.fork (.leaf 0x53ecbe5)
      (.leaf 0x243f90a21bc86d1ca87228edd3a7cdbb36bcd612b889a2)) (.leaf 0x243f7cddf1f))))))

/-- A part of `db6_11`. -/
def db6_11_40 : Bank ℕ :=
  .fork db6_11_38 db6_11_39

/-- A part of `db6_11`. -/
def db6_11_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fb47e7) (.leaf 0x22f581ce055)) (.fork
      (.leaf 0x16613184bef) (.leaf 0xecd36ecbe82eb4a6324747f71f200a3))) (.fork (.fork
      (.leaf 0xdbb22fc7ed) (.leaf 0x53ec0a5)) (.leaf 0x1ca354954e1))) (.fork (.fork (.fork
      (.leaf 0x6d9db65) (.leaf 0x8bda2ec8b88ed5)) (.fork (.leaf 0x1deb36acd6b) (.leaf
      (words [0x1d22c08ae22307c8, 0x8c482fe09c026f09, 0xa84d7531c4c6b312, 0xc72f1cae7291c8c3,
      0xdea7779ddc7761dc, 0x19f2a7c89f1e7c71, 0x81ba064818a04881, 0x3d8bce1bb86ae072, 0x24]))))
      (.fork (.fork (.leaf 0x26d49a1) (.leaf 0xc1826cc85b)) (.leaf 0x6cc5b1f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3ab4eab) (.leaf 0x58f963458a96202fc482e)) (.fork (.leaf 0x7ca4c69)
      (.leaf 0x2ab0aa2))) (.fork (.fork (.leaf 0x77ec8bb) (.leaf 0xc64306c9b31fc07ce))
      (.leaf 0x1deb5e95767))) (.fork (.fork (.fork (.leaf 0x129d0474091) (.leaf 0x31f8c6f31a8bb7))
      (.leaf 0x77dcea9)) (.fork (.fork (.leaf 0x67e4af7)
      (.leaf 0x62c176a58f14fc53e94f03af8d7f2edcb002b88ae02aa49ab261c7f7)) (.leaf 0x817ddd9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bb4ae9) (.leaf 0x5e196465418ec6)) (.fork
      (.leaf 0x1a253194c0b) (.leaf 0x14eb))) (.fork (.fork (.leaf 0x5dc483d)
      (.leaf 0x4a812964a30d0f)) (.leaf 0x1de75995627))) (.fork (.fork (.fork (.leaf 0x81fe079)
      (.leaf 0x20715eb978331c4bfc2fd8aa8298c8b3)) (.leaf 0x15ff)) (.fork (.fork (.leaf 0x4a14a91)
      (.leaf
      (words [0x3c1fc07d804e40d5, 0xc89c216485421288, 0x98c99422f08b1229, 0xb300cbfd2ec4abd2,
      0xeda36e0daf31e8c5, 0x6153e54994d852f8, 0x63217585d0d66658, 0x1c68218f9636d8d2,
      0x9b7c6dc5b606d69b, 0x90c]))) (.leaf 0x8125c89)))) (.fork (.fork (.fork (.fork
      (.leaf 0x166a59a16665991662) (.leaf 0x63718d26320982)) (.fork (.leaf 0x589cd69)
      (.leaf 0x8191f3e7cf1f2a7c89de47290c7131a8c6826d891c22907f7))) (.fork (.fork (.leaf 0x540c9c1)
      (.leaf 0xd8035f8d6235807e7)) (.leaf 0x1f05631d8b5))) (.fork (.fork (.fork
      (.leaf 0x1c9904740df) (.leaf 0x9ac26a89a8)) (.leaf 0x22f54acd28f)) (.fork (.fork
      (.leaf 0x3ab4bb7) (.leaf 0x91d03540c102dc0a3)) (.leaf 0x81ddf3f)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22fc8bd) (.leaf 0x13ce4a3914e4038895)) (.fork (.leaf 0x6274c03)
      (.leaf 0x1b3a62f150053e8d8035f8d632b789ac26889a01f600a3))) (.fork (.fork
      (.leaf 0x14d12134829) (.leaf 0x7c7411d)) (.leaf 0x5ddd631))) (.fork (.fork (.fork
      (.leaf 0x1f0c7c29f087c19f04) (.leaf 0xd15)) (.fork (.leaf 0x207b36ecd7f)
      (.leaf 0xed136a88aa))) (.fork (.fork (.leaf 0x81dc9c1) (.leaf 0x1b3a3b34dbf212c7d9))
      (.leaf 0x20576d4db43)))) (.fork (.fork (.fork (.fork (.leaf 0x531d4c5)
      (.leaf 0x8191f247791ca431948a4)) (.fork (.leaf 0x243f31ecc61)
      (.leaf 0x8bf607c8151f3c7c51dfc77e9df831ecc5322f0894))) (.fork (.fork (.leaf 0xc01260491d)
      (.leaf 0x22fc86f207e81e20768124ee131a8c603178c543130c062fa0bb7)) (.leaf 0x6c9d8a9))) (.fork
      (.fork (.fork (.leaf 0x178904240b9) (.leaf 0x3b34c4c3118c183058bb7)) (.leaf 0x90ccee1))
      (.fork (.fork (.leaf 0x7c1caf3)
      (.leaf 0x541d3664d89360453114a45210e643910e02aa4a9f2a48a8829f8a7a)) (.leaf 0x22ff77f5dcf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a8c683198c64) (.leaf 0x6cf19fc62f0ebc35f0aff))
      (.fork (.leaf 0x727cc5f) (.leaf 0x81ca06a819a06277d9cb27288eaa36fcc7131a47f7))) (.fork (.fork
      (.leaf 0x1a3922e484b) (.leaf 0x22ff81ea07681d20708170ecd3b0cd7f2bf89be))
      (.leaf 0x1b2f5db5759))) (.fork (.fork (.fork (.leaf 0x318411d)
      (.leaf 0x207162e8ecd36c0c713128c0629748b12168854)) (.leaf 0x6caceab)) (.fork (.fork
      (.leaf 0x5d4cab9) (.leaf 0x1cbf5dec9ab)) (.leaf 0x243372cdca1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x18e063798dc63698d8) (.leaf 0x31f8c7431a8bb12988922)) (.fork (.leaf 0x6cccd73) (.leaf
      (words [0x22e48aa22a088c, 0xcc71319cc612e98b, 0x6fcdaf35d8d6b357, 0xc6d1ced13b24ea13,
      0x687cb9dc87711cb, 0x243290a2])))) (.fork (.fork (.leaf 0x18b726dc987)
      (.leaf 0x1f3a77d9cb635f8c7d2ed89b3)) (.leaf 0x67c59df))) (.fork (.fork (.fork
      (.leaf 0x22e47c9) (.leaf 0x77d1df277b9dec)) (.leaf 0x18ad53bd4c5)) (.fork (.fork
      (.leaf 0x538cbe7) (.leaf 0xab71fdc7ed1f200a3)) (.leaf 0x24357ccdf19))))))

/-- A part of `db6_11`. -/
def db6_11_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x223088a2220886) (.leaf 0x8be61b9))
      (.fork (.leaf 0x5e04bfb) (.leaf 0x6cd99f662d8eb635d8af6))) (.fork (.fork (.leaf 0x4464859)
      (.leaf 0x687411d)) (.leaf 0x1f3554c54f9))) (.fork (.fork (.fork (.leaf 0x72fdcb9)
      (.leaf 0xec23608b0227080fd)) (.fork (.leaf 0x1f3736e4d75)
      (.leaf 0x1c926ce8ed036fcbf82e989c0))) (.fork (.fork (.leaf 0x77e49a9) (.leaf
      (words [0x7e26808be22e8843, 0xcc0a301cae02a70a, 0x448d0833f8cfa305, 0xc3ad8dbf3470d183,
      0x21bb4a7115]))) (.leaf 0x1dd76d4db2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x102a40a10264091022) (.leaf 0x6cf1b326ca1b1e305c854)) (.fork (.leaf 0x81ccc73)
      (.leaf 0x5db976c5da9768))) (.fork (.fork (.leaf 0x21af22bc887) (.leaf 0x21087e61f487c8))
      (.leaf 0x20735ecd781))) (.fork (.fork (.fork (.leaf 0x151b046c0a3)
      (.leaf 0x86f207c7cf1f3a7ce1f367c65dd772f0dbb31e48bc)) (.leaf 0x20513b44ebd)) (.fork (.fork
      (.leaf 0x2c0cae5) (.leaf 0x8185b3a6c91b226c718dc6368edc3b68c1830589b526ac85a046c0d5))
      (.leaf 0x21a977a5dcd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3018c043008c00)
      (.leaf 0x53694d05318aa5)) (.fork (.leaf 0x1b47311cc15) (.leaf 0x3124a6220ec7f7))) (.fork
      (.fork (.leaf 0x62bc847) (.leaf 0x3938d0e2a3894e)) (.leaf 0x18bf5dfd743))) (.fork (.fork
      (.fork (.leaf 0x20f40b9) (.leaf
      (words [0x6322cc8282088131, 0xbfc2fd8bf22c08a, 0x6c0c7131a8c1a304, 0x162a98a85eb8ebf3,
      0x207]))) (.leaf 0x5e24ec9)) (.fork (.fork (.leaf 0x14fb2bf4aa9)
      (.leaf 0x1b3662e5776583d4c53ad8d762bcc9b5)) (.leaf 0x21ab72adc89)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17965e517925e4178e) (.leaf 0x81720528120d7d2bf89be)) (.fork (.leaf 0x6284d61)
      (.leaf 0x895))) (.fork (.fork (.leaf 0x5d9c9a9)
      (.leaf 0x6cb9b266c70eab35acc182edcae92aa09b3)) (.leaf 0x206963ad8c1))) (.fork (.fork (.fork
      (.leaf 0x205b046c0fd) (.leaf 0x593164a5921646)) (.leaf 0x5d7d4dd)) (.fork (.fork
      (.leaf 0x45dcc79) (.leaf 0x3068bfc2eb4abd248c83c20e80a3)) (.leaf 0x22e57c95f11)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bd) (.leaf 0x5d616185360995)) (.fork
      (.leaf 0x18df317cc07) (.leaf 0x7781dd67730d6c))) (.fork (.fork (.leaf 0x587c82d)
      (.leaf 0x6ce19f862e0af5)) (.leaf 0x1b23588d61b))) (.fork (.fork (.fork (.leaf 0x7cf5f3b)
      (.leaf 0x1c8f)) (.fork (.leaf 0x40cce41) (.leaf 0x8aa))) (.fork (.fork (.leaf 0x358cae3)
      (.leaf 0x10f84390e463418947)) (.leaf 0x776dc9b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x549d525) (.leaf 0x227089222207e7)) (.fork (.leaf 0x4d94d1b)
      (.leaf 0x86f21ab81d5f2e7cb1de372ccec9311c88a))) (.fork (.fork (.leaf 0x40dc93f)
      (.leaf 0x8110ee03ad4d6b3584c48305cbac2b889b3)) (.leaf 0x630d8a5))) (.fork (.fork (.fork
      (.leaf 0x19f503d40cd) (.leaf
      (words [0x5a215c8461fdc7ed, 0xc8be22c48a022688, 0xf94bb12ae8a5d270, 0x62fe8bf22fc0be82,
      0xc663130c493068c0, 0x953436c0c7e31a8, 0x86fa07168318cc5e]))) (.leaf 0x4f4514f)) (.fork
      (.fork (.leaf 0x243b) (.leaf 0x6ce98e4305891c22f88bb2168858215084e211013904940d5))
      (.leaf 0x77bdde5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35e0d7635d0d72)
      (.leaf 0xd7e35d0d6a3580ba7)) (.fork (.leaf 0x778cc65)
      (.leaf 0x86f8c7231c0c6631308be228089a1fdc7ed))) (.fork (.fork (.leaf 0x1b6f22bc855)
      (.leaf 0x207231c09b31fc07ce)) (.leaf 0x1c855e1d761))) (.fork (.fork (.fork
      (.leaf 0x1023049c07b) (.leaf 0x177c5de17665d796263ad8d762fdc9c026cc9a22474836))
      (.leaf 0x72a4ea5)) (.fork (.fork (.leaf 0x5efcabd) (.leaf 0x63e0db831e498a2128139))
      (.leaf 0x7c6dddb)))) (.fork (.fork (.fork (.fork (.leaf 0x689da25)
      (.leaf 0x77e1dee7790ea92ba09a8)) (.fork (.leaf 0x1ca3369cd65) (.leaf 0x20556304ed1))) (.fork
      (.fork (.leaf 0x1b25268499b) (.leaf
      (words [0xb12bd89b322f08ba, 0xd7f35d4c7031a0b, 0xe994e65370ec036c, 0x277f1dfa5ec17ae5,
      0x7881b9f3c7cd9f3, 0x2]))) (.leaf 0x1f3d68f59f7))) (.fork (.fork (.fork (.leaf 0x306485b)
      (.leaf 0x457411d)) (.leaf 0x19f153e54cf)) (.fork (.fork (.leaf 0x1527319cbe5)
      (.leaf 0x590163858d962e58b16245888dbb35acc6b2fe4be32eb4a6324747e71f200a3))
      (.leaf 0x7cddf33))))))

/-- A part of `db6_11`. -/
def db6_11_43 : Bank ℕ :=
  .fork db6_11_41 db6_11_42

/-- A part of `db6_11`. -/
def db6_11_44 : Bank ℕ :=
  .fork db6_11_40 db6_11_43

/-- A part of `db6_11`. -/
def db6_11_45 : Bank ℕ :=
  .fork db6_11_37 db6_11_44

/-- A part of `db6_11`. -/
def db6_11_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2e00b6) (.leaf 0x21ab81a604b)) (.fork
      (.leaf 0x2fdcbed) (.leaf 0x204a8119cb67229c8672116493ab0dbb3584bf12eb4aad298c91d1fb07c8)))
      (.fork (.fork (.leaf 0x1fc47e7) (.leaf 0x4a7411d)) (.leaf 0x1b3f53fd4d7))) (.fork (.fork
      (.fork (.leaf 0x6cbdb2d) (.leaf 0x7cf9f347ca8eb52be09b8)) (.fork (.leaf 0x1cbf36ecd65)
      (.leaf 0x242a90a20698154da7))) (.fork (.fork (.leaf 0x1b3126d499b) (.leaf 0x1671))
      (.leaf 0x6845a07)))) (.fork (.fork (.fork (.fork (.leaf 0x369cda5) (.leaf 0x49f927449a9260))
      (.fork (.leaf 0x77f4c7d) (.leaf 0x1f3677b1de26de5b385ee4ed13b08ec03af8eb63a88d832bf87f7)))
      (.fork (.fork (.leaf 0x72648a1) (.leaf 0x77e5b266298eac31a4ae826b09a8))
      (.leaf 0x1cb35ed5763))) (.fork (.fork (.fork (.leaf 0x113503d4087)
      (.leaf 0x243d81c4ecd3afcdbb36c0c712edcaf2298c85a)) (.leaf 0x1dc53b34ea9)) (.fork (.fork
      (.leaf 0x62e4af7) (.leaf 0x18a55d897605d717433588d60)) (.leaf 0x7ccdded))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2a94aa3) (.leaf 0x5db162c53b0eac35b09a9)) (.fork
      (.leaf 0x3054c0b) (.leaf 0x22fc8baa2e886f207c7c3dde1727ced136ecc7e31f08bc))) (.fork (.fork
      (.leaf 0x1667229c82f) (.leaf 0x4ec93a8)) (.leaf 0x58c5623))) (.fork (.fork (.fork
      (.leaf 0x818605b) (.leaf 0x89c2248888)) (.leaf 0x13d13b44e59)) (.fork (.fork
      (.leaf 0x2a44a7d) (.leaf 0x16305898bf1)) (.leaf 0x7c65c99)))) (.fork (.fork (.fork (.fork
      (.leaf 0x161a58616165851612) (.leaf 0xee03b58ecc)) (.fork (.leaf 0x5374d65)
      (.leaf 0xed131c47f7))) (.fork (.fork (.leaf 0x52fc981)
      (.leaf 0x243c8bce1bc7cf1f175ea97a45ddd67a54e8c662edcaf626d8890)) (.leaf 0x62c58ab))) (.fork
      (.fork (.fork (.leaf 0x1b3103d40d5) (.leaf 0x29709b326288571fc07ce)) (.leaf 0x21b345d5145))
      (.fork (.fork (.leaf 0x35dcbad) (.leaf 0x6798c1b2ab098a248c7c903040a3))
      (.leaf 0x8115f0b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x227c89b)
      (.leaf 0x90be425)) (.fork (.leaf 0x179b316cbf7)
      (.leaf 0x8be62f386ee1a97cf1f3a7c51f0e7c34eb52bd89b6))) (.fork (.fork (.leaf 0x4a3c893)
      (.leaf 0x6dc40d7)) (.leaf 0x207154c54ff))) (.fork (.fork (.fork (.leaf 0x777dddb)
      (.leaf 0x8688da9)) (.fork (.leaf 0x815cd81) (.leaf 0x22fc3b44ea136bc8aa))) (.fork (.fork
      (.leaf 0x7ce49b3) (.leaf 0x1b3a3b34dbf2edca62)) (.leaf 0x1df96de5b29)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4915241) (.leaf 0x20447c11dc47210c4b)) (.fork (.leaf 0x21ab31acc49) (.leaf
      (words [0x8c216884620f07d8, 0xc98324708b222a88, 0xa94a6326d49a2266, 0x7316cbb12b78aad2,
      0xeb635d8d6231c0c6, 0x719f05dd97625d70, 0x6cd9b306c89b1e6c, 0x90ca06277d9ca2])))) (.fork
      (.fork (.leaf 0x242f22bc89b) (.leaf
      (words [0xf62a889b3261c8ae, 0x8d7531acc542f8ca, 0x4915063ad8dbe35d, 0x45ee979c59e965c5,
      0xb7a6d71a3a68718e, 0x9df1c7c61f0c7c29, 0x86fa1bc86c9f367c, 0x242a])))
      (.leaf 0x24275ead7a1))) (.fork (.fork (.fork (.leaf 0x163d03f40ad)
      (.leaf 0x773db60637099a216c843)) (.leaf 0x81ccec1)) (.fork (.fork (.leaf 0x728cae3) (.leaf
      (words [0xf62b8892322c889b, 0x8d733584c7131b8a, 0x721dc672d1c9e36c, 0x28165f2c7c81f1e7,
      0x22ee86ce07]))) (.leaf 0x21bb77fddcd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3064c15) (.leaf 0x6c799de6278e9e3578adf)) (.fork (.leaf 0x1b653194c15)
      (.leaf 0x86d61a981a5f3e7cd8daf369cd8231ccc673124bad22a888a))) (.fork (.fork
      (.leaf 0x18db226c841) (.leaf 0xecd31a8c603130c4a3018bf22fa0bb7)) (.leaf 0x19e35d8d751)))
      (.fork (.fork (.fork (.leaf 0x261c0c3) (.leaf 0x81fe0715eb8ecd3afcdbb36acc712edcba722c87f0))
      (.leaf 0x62ecec1)) (.fork (.fork (.leaf 0x2adcaad) (.leaf 0x67a19e653b54cf))
      (.leaf 0x7265c93)))) (.fork (.fork (.fork (.fork (.leaf 0x18a462898a0627989c)
      (.leaf 0x90ca2f286c8daf)) (.fork (.leaf 0x63acdab) (.leaf
      (words [0xa0262c8ba2298836, 0xcbf72b889ac26889, 0x5b0d6231e4c71319, 0xe36bcda7360cd763,
      0x7433b84ed13b24eb, 0xd98b462918a26271, 0x72619e663e58b862, 0xe67779dc472e1c9e,
      0x21a281ea0787c99d, 0x9e2fe8bf21be86f, 0x242a9])))) (.fork (.fork (.leaf 0x1799) (.leaf
      (words [0xe92b94aa926cc91d, 0xcbe42edcbad2c00a, 0x3e14e63a90d6b31e, 0xc7789dcc72e1c9b5,
      0x90fdde]))) (.leaf 0x21af63bd8c7))) (.fork (.fork (.fork (.leaf 0x4ec127)
      (.leaf 0x63818de63718da)) (.leaf 0x5ded4fd)) (.fork (.fork (.leaf 0x4d84be5)
      (.leaf 0x2ab48a720c07d302dc0a3)) (.leaf 0x22ef7cb5f15))))))

/-- A part of `db6_11`. -/
def db6_11_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20f4837) (.leaf 0x243581ce05f)) (.fork
      (.leaf 0x175b306cbf9) (.leaf
      (words [0xba22707f71f3c0a3, 0xcba72b78a6324708, 0x1e4c7131b8c5c2f8, 0xc36a8d8035b0d623,
      0x51a3b84ec03ad8ea, 0xc18ac62998a26271, 0x68218c062e98b662, 0x447761c9a7211b48,
      0x2062816a0])))) (.fork (.fork (.leaf 0x3af47f1) (.leaf 0x5d740b9)) (.leaf 0x53ed4e9)))
      (.fork (.fork (.fork (.leaf 0x7255c91) (.leaf 0x29887d8)) (.fork (.leaf 0x7c2cd77)
      (.leaf 0x8bf605e777979b3b74ea136bcd82357cc71))) (.fork (.fork (.leaf 0x728c99f)
      (.leaf 0x9b3)) (.leaf 0x1c996d6db25)))) (.fork (.fork (.fork (.fork (.leaf 0x3b30eca3b20ec6)
      (.leaf 0x63098b862b98a43004846)) (.fork (.leaf 0x7cfcc7d) (.leaf 0x16045310983))) (.fork
      (.fork (.leaf 0x7cb48af) (.leaf 0x36acc6a31a0bb02eb491c)) (.leaf 0x1f2b5e95771))) (.fork
      (.fork (.fork (.leaf 0x13d90474099) (.leaf 0x6cb9b286c98c062fc8be8298c85a20f08381f9c7ce))
      (.leaf 0x1f1b3b6ceb3)) (.fork (.fork (.leaf 0x6c74ae5)
      (.leaf 0x62e98a662714c730148aa223085a211883c)) (.leaf 0x81d5ded))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2eb0ba6) (.leaf 0x5ee967a54e8dba)) (.fork (.leaf 0x6c74c1b)
      (.leaf 0x1753))) (.fork (.fork (.leaf 0x17a1227483d) (.leaf 0x1f1c7c20d752bd09b4))
      (.leaf 0x2057595d63f))) (.fork (.fork (.fork (.leaf 0x8ba62e5)
      (.leaf 0x31f0c722ed88be22d08b0)) (.leaf 0x5934ecd)) (.fork (.fork (.leaf 0x52fcaa5)
      (.leaf 0x19e762e5622588161a5814c032fbcae22b80aad2110830)) (.leaf 0x81c5cb1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x175a5d617565d51752) (.leaf 0x7261c8e7210d63)) (.fork (.leaf 0x173f)
      (.leaf 0xbb6))) (.fork (.fork (.leaf 0x58b49ad)
      (.leaf 0x5db97642ff0bfa2c08af52af4a6320f0839)) (.leaf 0x1f1f63858b7))) (.fork (.fork (.fork
      (.leaf 0x1ddd04740eb) (.leaf 0xd7635d0d72)) (.leaf 0x22e94fad3d5)) (.fork (.fork
      (.leaf 0x31f4bb7) (.leaf 0xc162ab091d1fdc0c102dc0a3)) (.leaf 0x21ab7ca5f0b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x263498b) (.leaf 0x20e883020987c9)) (.fork
      (.leaf 0x62c4c03) (.leaf 0x3b247f71f200a3))) (.fork (.fork (.leaf 0x53ec829)
      (.leaf 0x4ea8fea)) (.leaf 0x18b758c5607))) (.fork (.fork (.fork (.leaf 0x7c75f1b)
      (.leaf 0x24358bc8ecd)) (.fork (.leaf 0x8bb4daf) (.leaf 0x8be22a8839))) (.fork (.fork
      (.leaf 0x2a64a5d) (.leaf 0x153e2aa08b1229c829)) (.leaf 0x20716dc5b3f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x53b54e9) (.leaf 0x81c9f3277c9cb231bc8b2)) (.fork (.leaf 0x3414cfb)
      (.leaf 0x1f367cb1f2277b1cb65ebcec03ab0c7c31c0bfa20d87f7))) (.fork (.fork (.leaf 0x316c91d)
      (.leaf 0x5e9966654e0daa3698c672fa0be62a888ae)) (.leaf 0x6cf58bb))) (.fork (.fork (.fork
      (.leaf 0x189d037c0c3) (.leaf 0x1f1a6c9cecd3184c0d261c85721347c9)) (.leaf 0x4da4fa9)) (.fork
      (.fork (.leaf 0x7cdcaf7) (.leaf
      (words [0x48229c889215c7e7, 0xc4a3058ba62a209, 0x8f8d7335accfe31a, 0x63e88fa03b84e523,
      0x296495914f4458fa, 0x593d44d993624d81, 0x8bae1a9544d4d74f]))) (.leaf 0x243377d5dd9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31ecc79) (.leaf 0x6d71a1c6370edc)) (.fork
      (.leaf 0x72dcc79) (.leaf 0xee13b44d8331247f7))) (.fork (.fork (.leaf 0x6ce485b) (.leaf
      (words [0x8821188281fdc7ce, 0xaa926cc89422288, 0x194ba72c00af62bb, 0x73b50ecd36ecdab3,
      0x76a58a953153f14c, 0x11ca472198ae6299, 0x819204677b1de277, 0x243d])))
      (.leaf 0x1b435dfd75b))) (.fork (.fork (.fork (.leaf 0x3954091) (.leaf 0x7c81f167c30d76))
      (.leaf 0x3b0cea5)) (.fork (.fork (.leaf 0x176f2bacabd) (.leaf 0x177d3afcc0626ac0c0))
      (.leaf 0x72f5ca3)))) (.fork (.fork (.fork (.fork (.leaf 0x67959df) (.leaf 0x59e96705998aae))
      (.fork (.leaf 0x7214d61) (.leaf 0x8bf2066817a0588151dde3b44ea136bcd7e3590c7b31c49c0))) (.fork
      (.fork (.leaf 0x63ac987) (.leaf 0x7cf1f283aacdaf2ed8af626cc7e7)) (.leaf 0x67c59ef))) (.fork
      (.fork (.fork (.leaf 0xab920f47d9) (.leaf 0x243490ca42e)) (.leaf 0x18c154054c5)) (.fork
      (.fork (.leaf 0x53dcbe7) (.leaf 0x5d9962653b8d6c2fecbe320880a3)) (.leaf 0x243f7cfdf1d))))))

/-- A part of `db6_11`. -/
def db6_11_48 : Bank ℕ :=
  .fork db6_11_46 db6_11_47

/-- A part of `db6_11`. -/
def db6_11_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f3c7c9) (.leaf 0x22eb819e057)) (.fork
      (.leaf 0x590cbf1) (.leaf 0x77a9de83aacc732bb09ac))) (.fork (.fork (.leaf 0xda722ac7ed)
      (.leaf 0x53ac0a5)) (.leaf 0x1c8d54354e1))) (.fork (.fork (.fork (.leaf 0x6d5db53)
      (.leaf 0x8be22ee8b90ed1)) (.fork (.leaf 0x1de336acd69) (.leaf 0x22fc8179dde3b44daf31c48aa)))
      (.fork (.fork (.leaf 0x6dac99b) (.leaf 0x3aac9c326cc85a1f987d9)) (.leaf 0x6cb5b1d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3a94ea3) (.leaf 0x58f963458a96202fbc82e)) (.fork
      (.leaf 0x7c84c5f) (.leaf 0x54ec13b))) (.fork (.fork (.leaf 0x77ac8ab)
      (.leaf 0x7cf5a3a68e19f7)) (.leaf 0x1dc95e1d767))) (.fork (.fork (.fork (.leaf 0x127503d4091)
      (.leaf 0x20527248892)) (.leaf 0x77acead)) (.fork (.fork (.leaf 0x67b4aed) (.leaf
      (words [0xe22b8498722307ec, 0xbf02f98bb72c00a, 0x5a8d603018c042ff, 0x628176a5d98d823,
      0x1b2068018b]))) (.leaf 0x815ddd7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b94ae1)
      (.leaf 0x5e096425408ec236089bd)) (.fork (.leaf 0x1a1b316cc0b) (.leaf 0x1531))) (.fork (.fork
      (.leaf 0x5dbc83d) (.leaf 0x3b80ecc)) (.leaf 0x590d62f))) (.fork (.fork (.fork
      (.leaf 0x207e81f207a81e2076) (.leaf 0x81fe0717735cb43b34ebf3aa4db036acc71))
      (.leaf 0x53f4ebd)) (.fork (.fork (.leaf 0x4514a87) (.leaf 0x59e566631e482c))
      (.leaf 0x7cedcbb)))) (.fork (.fork (.fork (.fork (.leaf 0x590563f) (.leaf 0x5e697905e18ab6))
      (.fork (.leaf 0x1603) (.leaf 0x20627288d7535a4c7b31c8bb1))) (.fork (.fork (.leaf 0x53ec9bf)
      (.leaf 0x1b3a6c99b1c3aa4c182edc9b3)) (.leaf 0x62f58b3))) (.fork (.fork (.fork
      (.leaf 0x3fc0e1) (.leaf 0x8b222c08ae)) (.leaf 0x21b34acd28d)) (.fork (.fork (.leaf 0x3004bb1)
      (.leaf 0x2ab098d24707c8041c0d503040a3)) (.leaf 0x81c5f2d)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x22f48b9) (.leaf 0x4f2928a452900a3128889)) (.fork (.leaf 0x302cc01)
      (.leaf 0x16485420ee13b40c4c22300b9))) (.fork (.fork (.leaf 0x14bf210c827) (.leaf 0x77ec13b))
      (.leaf 0x5d7d61f))) (.fork (.fork (.fork (.leaf 0x77f5df9) (.leaf 0x8f)) (.fork
      (.leaf 0x207536c4d83) (.leaf 0x36a8ba7248c8aa))) (.fork (.fork (.leaf 0x81c49bf)
      (.leaf 0x1b3a3b34dbf3180c0a)) (.leaf 0x1f376de5b39)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13ea4fa13e64f913e2) (.leaf 0x8179f1e7779c9e317489e)) (.fork (.leaf 0x242b31acc5d)
      (.leaf 0xed13b34ec236bcd831fdc7ed))) (.fork (.fork (.leaf 0x256491d) (.leaf
      (words [0xac22f88bc1f9c7d2, 0x8be82edcaec26cc9, 0x178c5c3150c49301, 0xb35fcd7631a8c603,
      0xc8a7221c843b70ea, 0x79c9a7261c947249, 0x7c21cba72e1cb672, 0x62816a04c7cf9f36,
      0xe07e81e207681aa0, 0x243f8bf21bc86a]))) (.leaf 0x68e58f9))) (.fork (.fork (.fork
      (.leaf 0x177503d40b9) (.leaf 0x81b9b3b3180afe29749be26f0996265092321688421f240d5))
      (.leaf 0x8bb4ed1)) (.fork (.fork (.leaf 0x778caeb)
      (.leaf 0x13da4a812984a3928c4a2914c45291484068eb53168af52a78a62254889b))
      (.leaf 0x22f377cddd7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x317cc5b)
      (.leaf 0x6cd99f662d8eb635d8af5)) (.fork (.leaf 0x725cc55) (.leaf 0xee13b44c4922807f7)))
      (.fork (.fork (.leaf 0x1a09222484d) (.leaf 0x8bf62ea81a20553b44ebd2c009c0))
      (.leaf 0x1b235d8d75b))) (.fork (.fork (.fork (.leaf 0x30440cd) (.leaf 0x19f5))
      (.leaf 0x6c84ea1)) (.fork (.fork (.leaf 0x591caad)
      (.leaf 0x729dc843a94c7b31a8c182ff0be824747e61f3c125)) (.leaf 0x243572d5c9d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x632d8c7) (.leaf 0x22e88b022987f7)) (.fork (.leaf 0x6c7cd5f) (.leaf
      (words [0xa62b88a5d26508ba, 0x8d6c3588c793058b, 0xb24daf369cd8335d, 0x862a98a63b84ed13,
      0xdde7711c9e6de1b3, 0xfa1bc868a07a81e1, 0x242a8bfa2fc86])))) (.fork (.fork
      (.leaf 0x18b326cc981) (.leaf 0x3aacd6b3060bb72ba4ae52aa49b3)) (.leaf 0x6cf59fd))) (.fork
      (.fork (.fork (.leaf 0x26f47c9) (.leaf 0x6df9b7c6de9b78)) (.leaf 0x18a153954c7)) (.fork
      (.fork (.leaf 0x14d13034be9) (.leaf 0x5eed53d2f9cbe42ab091d2098824))
      (.leaf 0x24277c95f19))))))

/-- A part of `db6_11`. -/
def db6_11_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2164855) (.leaf 0x81e606f)) (.fork
      (.leaf 0x5de4bfb) (.leaf 0x242a90a21a27291ca272798a6369cd7635b0d612bb4ae226889a0))) (.fork
      (.fork (.leaf 0x4054895) (.leaf 0x62ec0c3)) (.leaf 0x1f2754954f1))) (.fork (.fork (.fork
      (.leaf 0x72cdcb1) (.leaf 0xea43590ae426900df)) (.fork (.leaf 0x1f2f36bcd73) (.leaf
      (words [0x7126f091d22307c8, 0x4ea136bcd75357cc, 0x711caa7278ed13b3, 0xa77f1df277bddd07,
      0x66817a058814204, 0x90d22fd81ba])))) (.fork (.fork (.leaf 0x778c9a9)
      (.leaf 0xc172138844210c7d3)) (.leaf 0x6cfdb2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3facfe9) (.leaf 0x6cf1b326ca1b1e3054854)) (.fork (.leaf 0x818cc6b)
      (.leaf 0x16065318983))) (.fork (.fork (.leaf 0x81e48b9) (.leaf 0x7c71f1a3b84c603168bb7))
      (.leaf 0x20675ead783))) (.fork (.fork (.fork (.leaf 0x14fb03f40a5)
      (.leaf 0x21bc7cf5f0a36ecd752bd89b3)) (.leaf 0x20493b24ebf)) (.fork (.fork (.leaf 0x1b77)
      (.leaf
      (words [0xba22a888c20f07f7, 0xba72bc8aec26b08, 0x578c7931c4c6e317, 0xe3ab0dbf35f0d773,
      0x8f86294edc3b00eb, 0x11de072d1b666899, 0x812a0447c61f087c, 0x243290a204c])))
      (.leaf 0x21a977a5dcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fecbf7)
      (.leaf 0x4e5138a4e00e583460a9b)) (.fork (.leaf 0x6d04c19) (.leaf 0x2edc7f7))) (.fork (.fork
      (.leaf 0x6274847) (.leaf 0x8be22a88a0223085a211883c20c8828)) (.leaf 0x18a55d95743))) (.fork
      (.fork (.fork (.leaf 0x243e90f243a90e2436) (.leaf 0x81c4ec22c089c2)) (.leaf 0x5decec1))
      (.fork (.fork (.leaf 0x14f72bdcaa9) (.leaf 0x1b3662e577658154cf3ad8d762bd49b5))
      (.leaf 0x7265c87)))) (.fork (.fork (.fork (.fork (.leaf 0x5e0577f)
      (.leaf 0x7c79f147c28d752bd89b6)) (.fork (.leaf 0x5ebcdaf) (.leaf 0x7ec))) (.fork (.fork
      (.leaf 0x5d6499b) (.leaf
      (words [0x2bb0a5d26cc9a4, 0x8c062ff0bf22fa0b, 0x2e0dbf35d8c4c306, 0x67c81f1c7c61f087,
      0x43f81ea07881d9f3, 0x2]))) (.leaf 0x206163858bf))) (.fork (.fork (.fork
      (.leaf 0x1f3b04ec0f5) (.leaf 0x54a95285499524)) (.leaf 0x59e5539)) (.fork (.fork
      (.leaf 0x453cc51) (.leaf 0x14d6531cc172ab0aa920f00b7)) (.leaf 0x7c75f0f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x26dc9b3) (.leaf 0x5d2960a532898b)) (.fork
      (.leaf 0x18d3314cc03)
      (.leaf 0x22fc81f205e7cf1f1e77d9ddc36bcda631f8c7c3194c5d2f8cba722f00a3))) (.fork (.fork
      (.leaf 0x1601210482d) (.leaf 0x1b2a62a8eaa35a8aeb)) (.leaf 0x1a01590560f))) (.fork (.fork
      (.fork (.leaf 0x1f3e7cf1f3a7ce1f36) (.leaf 0xde)) (.fork (.leaf 0x3f5ce3d) (.leaf 0x17ae)))
      (.fork (.fork (.leaf 0x311ca5d) (.leaf 0x122a43a8831)) (.leaf 0x7735c85)))) (.fork (.fork
      (.fork (.fork (.leaf 0x545d513) (.leaf 0x81e1f3877e1cb831f48b8)) (.fork (.leaf 0x12613584d11)
      (.leaf 0x206f7c91ca45e9576e5d70eac36bcd723578c652fd88a41fdc7e6))) (.fork (.fork
      (.leaf 0xfc7261c93d) (.leaf 0x5da97685d98bfb)) (.leaf 0x630589d))) (.fork (.fork (.fork
      (.leaf 0x18fb04ec0c3)
      (.leaf 0x8189f227789b656d09b386cd98b0629989c36acc6a3190c173008bb12168858)) (.leaf 0x488d0e3))
      (.fork (.fork (.leaf 0x21ad) (.leaf 0xc1a24747e703540c1)) (.leaf 0x243d77f5de1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35b8d6c35a8d68) (.leaf 0xb002bd8aec2b88a5d)) (.fork
      (.leaf 0x7764c5d) (.leaf 0x3b84ed131247f7))) (.fork (.fork (.leaf 0x1b61227485b)
      (.leaf 0x81e1df87788c7c31c0bb126cc7ce)) (.leaf 0x5dfd761))) (.fork (.fork (.fork
      (.leaf 0x1005042407b) (.leaf 0x20718191f3a77e9a2a3afcc7b2b84a63262c8ba))
      (.leaf 0x1ca13b74ea5)) (.fork (.fork (.leaf 0x5e94ab7) (.leaf
      (words [0x6326ac89c20a07e6, 0xcb002bf0ade2ae4a, 0x5fcc1a2f98be42e9, 0x85390ee13aa4daa3,
      0x8f8630d7805df564, 0x6c81]))) (.leaf 0x7c55dcf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a166851a126841a0e) (.leaf 0x72e9cb07298ea12b809a0)) (.fork (.leaf 0x1ca7369cd61)
      (.leaf
      (words [0x5f31ecc7127009bc, 0x9c8a5e4cea136bcd, 0x7c9de07751cba727, 0x681820547c21dfc7,
      0x2f58b9607c81ca06, 0x24338bf6])))) (.fork (.fork (.leaf 0x68e498b)
      (.leaf 0x81e1df67788eb63aa8db82ec49b3229485a20e47e7)) (.leaf 0x1f1f68759f1))) (.fork (.fork
      (.fork (.leaf 0x3014845) (.leaf 0x444c0d5)) (.leaf 0x19ed53bd4cf)) (.fork (.fork
      (.leaf 0x15213184be5) (.leaf
      (words [0xaa22988901f9c0a3, 0xbb72e98a6326888, 0x588c6a3194bfb2fa, 0x63b34dbb3600d6b3,
      0xdd87729c8a721162, 0x2a04477e9df67771, 0x21b481]))) (.leaf 0x7cfdf2b))))))

/-- A part of `db6_11`. -/
def db6_11_51 : Bank ℕ :=
  .fork db6_11_49 db6_11_50

/-- A part of `db6_11`. -/
def db6_11_52 : Bank ℕ :=
  .fork db6_11_48 db6_11_51

/-- A part of `db6_11`. -/
def db6_11_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x21bb81f6045)) (.fork
      (.leaf 0x589cbef) (.leaf
      (words [0x7b2ec4aec1f9c0a3, 0xcd8035f8d763588c, 0x4e54e45388ecd36e, 0x47cc9df277a16265,
      0x6881920628111f3, 0x2])))) (.fork (.fork (.leaf 0x211c7ed) (.leaf 0x4f6411d))
      (.leaf 0x53ad4dd))) (.fork (.fork (.fork (.leaf 0x6cfdb3d) (.leaf 0x81f207281a0ebf2c009c0))
      (.fork (.leaf 0x773cd6b) (.leaf 0x22fc8179dde72e9c9e72619e45890ed13a84daf3608c7a31c4ae2)))
      (.fork (.fork (.leaf 0x1b3b26fc99b) (.leaf 0x17b03aa8c182ec49b3)) (.leaf 0x22ff68eda17))))
      (.fork (.fork (.fork (.fork (.leaf 0x36fcdb9) (.leaf 0x53f14f253a14de2f94822)) (.fork
      (.leaf 0x7c3cc51) (.leaf 0x5d09740))) (.fork (.fork (.leaf 0x773488d)
      (.leaf 0xc643008ba72ba09b31fc07ce)) (.leaf 0x5ddd767))) (.fork (.fork (.fork
      (.leaf 0x1221028c091) (.leaf
      (words [0x1d22f083820d8832, 0xc9c026f09ac26849, 0xfe0be82edcafc298, 0xc3588c713018bfa2,
      0x61e3afcdaf35d8d6, 0xf176e5d796425889, 0x8bfe0718191f2a5d, 0x243d]))) (.leaf 0x1dd13b44ea9))
      (.fork (.fork (.leaf 0x18e3) (.leaf 0x62f18b0628989e5df575935fcd623018bb72b849ab))
      (.leaf 0x811ddc5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ae4ab7)
      (.leaf 0x5de163853e0eb835e09b3)) (.fork (.leaf 0x67c4c0d) (.leaf 0xa4))) (.fork (.fork
      (.leaf 0x175b216c839) (.leaf 0x81c1cb031bc8b0)) (.leaf 0x58e5627))) (.fork (.fork (.fork
      (.leaf 0x81ae069) (.leaf 0x77d9dec3ab48be22d08b0)) (.leaf 0x537ce9f)) (.fork (.fork
      (.leaf 0x404ca7d) (.leaf 0x31f8c6a3180c4c3068c062ff0be8)) (.leaf 0x7c95ca3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x588d621) (.leaf 0x4a712924a20d112a40950)) (.fork (.leaf 0x53ecd7d)
      (.leaf 0xed136bcc5b24707f7))) (.fork (.fork (.leaf 0x538c9a5) (.leaf
      (words [0xe229749b326508a0, 0x8ee12edcb002bd8a, 0x2e1cb66d69b26679, 0x7cd9f207c61cbc7,
      0x206]))) (.leaf 0x1de1636d8a7))) (.fork (.fork (.fork (.leaf 0x1b5d04740d7)
      (.leaf 0x20796de9a3a62ecdae)) (.leaf 0x18d34a3d241)) (.fork (.fork (.leaf 0xdab319cbad)
      (.leaf 0x36fcaac263498a24707f7041c0d503040a3)) (.leaf 0x817df19)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22ac8a7) (.leaf 0x137448d10f43ed083b)) (.fork
      (.leaf 0x17b131c4bf9) (.leaf 0x242a8bf21be86a607c8178ed13b24ebd369cd7f2c009c0))) (.fork
      (.fork (.leaf 0x4e64859) (.leaf 0x72e4139)) (.leaf 0x21bb54ed509))) (.fork (.fork (.fork
      (.leaf 0x77a5de7) (.leaf 0x85)) (.fork (.leaf 0x206336acd7f)
      (.leaf 0x8bce0467779dd07218edd3a80daf36acc6f))) (.fork (.fork (.leaf 0x815c9c3)
      (.leaf 0xc7d22ec139)) (.leaf 0x1f2f6dbdb33)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13684d993644d89360) (.leaf 0x204e7c39dce7238c55)) (.fork (.leaf 0x21bf31ecc4d)
      (.leaf 0xecd36c8dae360cc711fdc7ed))) (.fork (.fork (.leaf 0x297491d)
      (.leaf 0x177a58f95243690c653004bb02e989c124748be228083c20c87cf035c0af)) (.leaf 0x679d8af)))
      (.fork (.fork (.fork (.leaf 0x174103040b7) (.leaf
      (words [0x9d21688431f480d5, 0x9ab265098622e08, 0x130c183058a5d270, 0xe6c99b243b00c6a3,
      0x7272d9b6a6d31b2, 0x81da]))) (.leaf 0x3b84ecd)) (.fork (.fork (.leaf 0x2bccae9)
      (.leaf 0x5df4ebe35f8d61298c9ab)) (.leaf 0x22e977a5dd7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3134c49) (.leaf 0x6cb99ee62b8eae35b8ae9)) (.fork (.leaf 0x1b7d31f4c1b)
      (.leaf 0x3b84ed13124c1b22807f7))) (.fork (.fork (.leaf 0x18fd22f4845)
      (.leaf 0xa5d26cc8571fc07ce)) (.leaf 0x19f75ddd751))) (.fork (.fork (.fork (.leaf 0x2acc0af)
      (.leaf 0xcc)) (.leaf 0x67c4eb3)) (.fork (.fork (.leaf 0x16272ba4ab3)
      (.leaf 0x81ea07872a9ca23afcc6b2bf8afc26f89bc)) (.leaf 0x22f372cdc97)))) (.fork (.fork (.fork
      (.fork (.leaf 0x62e58b3) (.leaf 0x90fa2fe86f8dbb)) (.fork (.leaf 0x67fcd7f) (.leaf
      (words [0xff2b808b922c88a4, 0xcc71319cc532e98a, 0x6bcd8335d8d6b357, 0xe72f0ed13a84dbf3,
      0x647cb9dfe77f1dd, 0x22fe81ca])))) (.fork (.fork (.leaf 0x189d2684987)
      (.leaf 0x90fdcb97289c845380eab35acd622edcbad2ba4ae22aa49b3)) (.leaf 0x6cad9e7))) (.fork
      (.fork (.fork (.leaf 0x98121047c9) (.leaf 0x6831a0a6821a06)) (.leaf 0x5e25509)) (.fork (.fork
      (.leaf 0x4fdcc7b) (.leaf 0xbe8248c7cf02dc0a3)) (.leaf 0x22fd7cddf11))))))

/-- A part of `db6_11`. -/
def db6_11_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c843) (.leaf 0x243f81ee061)) (.fork
      (.leaf 0x5d9cbf7) (.leaf 0x243281c9f0d77c9dee77b1dcf72c8daf31c48b2))) (.fork (.fork
      (.leaf 0x22a47f7) (.leaf 0x5ec40b9)) (.leaf 0x1ded54c54e9))) (.fork (.fork (.fork
      (.leaf 0x1caa72a1ca67291ca2) (.leaf 0xe5e3478a9e2578099)) (.fork (.leaf 0x7c7cd77)
      (.leaf 0x22fc77d1ddf36c0dab35acbad))) (.fork (.fork (.leaf 0x72dc9a5)
      (.leaf 0x21bb68eda1c63e0dbf)) (.leaf 0x1cbd6df5b25)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b74edb) (.leaf 0x67f19f267a19de302c84a)) (.fork (.leaf 0x815cc55)
      (.leaf 0x177a5d70bfb))) (.fork (.fork (.leaf 0x8144891) (.leaf
      (words [0xb729749b32684139, 0x8db835d4c613060b, 0xcc19e66298ee13af, 0x87279c9a6de1b5a6,
      0x816a0587c99f0]))) (.leaf 0x204b5e2d781))) (.fork (.fork (.fork (.leaf 0x14d503540a3)
      (.leaf 0x1c85687189e3a78d5e2b7c98021547c9)) (.leaf 0x7cb4eb3)) (.fork (.fork
      (.leaf 0x6cecafd) (.leaf 0x812a0447289c843b34ea236acd7635b0d6131f8c603018bfc2fa0bb72ba49ab))
      (.leaf 0x7745dc7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be5)
      (.leaf 0x9962630982)) (.fork (.leaf 0x6cc4c15) (.leaf 0x634d793))) (.fork (.fork
      (.leaf 0x17bf22fc839) (.leaf 0x1a3e68d1a2a)) (.leaf 0x21bb59ed649))) (.fork (.fork (.fork
      (.leaf 0x8bf62f9) (.leaf
      (words [0xa72bc8ae822c8894, 0x4dbb36acc713174b, 0x2d5cb27248ecd3aa, 0x2815a0447c71ddc7,
      0x81fe07]))) (.leaf 0x5d94ea5)) (.fork (.fork (.leaf 0x14e12b94aa9)
      (.leaf 0xecc3180c5e3130c0d2630922)) (.leaf 0x724dc85)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5db576b) (.leaf 0x7781dd67730d6b2bb89ae)) (.fork (.leaf 0x5dc4d75) (.leaf 0xc1b)))
      (.fork (.fork (.leaf 0x590c9c1) (.leaf
      (words [0x5d3134af626cc8a0, 0x4dbb36bcd7635d4c, 0x281c8c7210ed13b3, 0x88181f3677d1dec7,
      0x90a22e]))) (.leaf 0x1f3d63fd8b7))) (.fork (.fork (.fork (.leaf 0x1f0904240f5)
      (.leaf 0x4559154454114e)) (.leaf 0x589d4ed)) (.fork (.fork (.leaf 0x408cc67)
      (.leaf 0x2ff0be62ab091d20e082802dc0a3)) (.leaf 0x21b57cb5f07)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x269499f) (.leaf 0x2ff0bf22fa0bb62eb091d)) (.fork
      (.leaf 0x630cc05) (.leaf 0x3b84dbf29740a3))) (.fork (.fork (.leaf 0x1527229c825)
      (.leaf 0x5de163853e09b3)) (.leaf 0x19e758b5611))) (.fork (.fork (.fork (.leaf 0x7cadf25)
      (.leaf 0x9b9)) (.fork (.leaf 0x90f4dbf) (.leaf 0x8a7))) (.fork (.fork (.leaf 0xbfd2ae4a63)
      (.leaf 0x5891622588161e)) (.leaf 0x22ff6dfdb53)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53e54f7) (.leaf 0x81e9f3a77e9cba31e48ba)) (.fork (.leaf 0x1027369ccfd)
      (.leaf 0x20707c88ed13b08daf360cc7131987f7))) (.fork (.fork (.leaf 0x360c9c1)
      (.leaf 0xdbf3120aa92974826)) (.leaf 0x6d9d8e7))) (.fork (.fork (.fork (.leaf 0x18c904240c3)
      (.leaf 0x81c4c0d26cc7ce)) (.leaf 0x189d3f84fc5)) (.fork (.fork (.leaf 0x8194afd)
      (.leaf 0x6898c7b303884f)) (.leaf 0x243577b5ddf))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3478d1c3468d18) (.leaf 0x6de9a3a63e8dba)) (.fork (.leaf 0x772cc4b)
      (.leaf 0x22fc8bae0547cd5de372cced1314c894))) (.fork (.fork (.leaf 0x1b4d222485b)
      (.leaf 0x207072c08b0)) (.leaf 0x5d9d761))) (.fork (.fork (.fork (.leaf 0x26c07d)
      (.leaf 0x5e0177c5d8975e539cbf720e8836)) (.leaf 0x1c913b44e9f)) (.fork (.fork
      (.leaf 0x177f2bfcab9) (.leaf 0x204a5df4ebf3584bf02f98bad298c9ab)) (.leaf 0x7c15dcb)))) (.fork
      (.fork (.fork (.fork (.leaf 0x67e59f7) (.leaf 0x68e9a30689898c)) (.fork (.leaf 0x7264d5f)
      (.leaf
      (words [0x712e98a63270091d, 0x4ea135f8d6431f8c, 0x7d9dde729179b3b7, 0x4817a0587c89dfa7,
      0x4338bf61be819a06, 0x90fe])))) (.fork (.fork (.leaf 0x19e726a498d) (.leaf 0xbb626cc7e6))
      (.leaf 0x67fd9f1))) (.fork (.fork (.fork (.leaf 0x22847d9) (.leaf 0x406c11b))
      (.leaf 0x18df547d4c7)) (.fork (.fork (.leaf 0x5404be9)
      (.leaf 0x90fe42886d1ca87231c8a7210edd3b34ea23a80dbb36bcd612b889a2)) (.leaf 0x243f7cedf21))))))

/-- A part of `db6_11`. -/
def db6_11_55 : Bank ℕ :=
  .fork db6_11_53 db6_11_54

/-- A part of `db6_11`. -/
def db6_11_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a4823) (.leaf 0x22fd81fe055)) (.fork
      (.leaf 0x167131c4bef) (.leaf 0x2fa0a6324747f71f200a3))) (.fork (.fork (.leaf 0x394c7f7)
      (.leaf 0x589c0ad)) (.leaf 0x53dd4e7))) (.fork (.fork (.fork (.leaf 0x1b7e6df1b7a6de1b76)
      (.leaf 0x90fa43490a8edd)) (.fork (.leaf 0x1ded36bcd6b) (.leaf
      (words [0xe226f091d22c87c8, 0x8c603150c062bb0a, 0x57cc7e31c4c6a319, 0x672117b135d4d6b3,
      0xc9e7271c987231c8, 0xd9f107779cb472b9, 0x86be0728151f3a7c, 0x358bfe2f38b961bb, 0x24]))))
      (.fork (.fork (.leaf 0x72249a1) (.leaf 0x30609b3)) (.leaf 0x6cfdb21)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3adceb5) (.leaf 0x5e097785db97642fdc83c)) (.fork (.leaf 0x7cb4c71)
      (.leaf 0x6d5d793))) (.fork (.fork (.leaf 0x7c3c891) (.leaf
      (words [0x152bb099422787ce, 0x4daf35acc603178c, 0xd198d23b74ecd3a9, 0xe7cdddf57729cb56,
      0x2428818205]))) (.leaf 0x1df95ee5769))) (.fork (.fork (.fork (.leaf 0x1363028c099)
      (.leaf 0x81da07277d9dea72d8ea93a80c7d31c4bb6297091c)) (.leaf 0x3af4eb3)) (.fork (.fork
      (.leaf 0x1a05) (.leaf 0x17805df4d7f3588c042edcb0026ac9871fb40c1)) (.leaf 0x818dde9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bdcaf3) (.leaf 0x5e6965a5468eda)) (.fork
      (.leaf 0x1a3531ccc0f) (.leaf 0x1771))) (.fork (.fork (.leaf 0x5dec83b) (.leaf 0x1a206859a0c))
      (.leaf 0x5905631))) (.fork (.fork (.fork (.leaf 0x86ae1a3) (.leaf
      (words [0xfc2e9caf2298c8b3, 0xd7235a0d5e31c4b, 0x400ebf3ac8db436c, 0xe5e0177a5d9975c5,
      0x81c57a]))) (.leaf 0x5894ea5)) (.fork (.fork (.leaf 0x4e14a9f)
      (.leaf 0x3b30dbf3028c03298c99b2168854)) (.leaf 0x817dc99)))) (.fork (.fork (.fork (.fork
      (.leaf 0x59ed679) (.leaf 0x6d71b526d20996)) (.fork (.leaf 0x58d4d75)
      (.leaf 0x31e8c71229c7f7))) (.fork (.fork (.leaf 0x1523) (.leaf 0x6ca0d743068c181f9c0d5))
      (.leaf 0x1f0f63558b5))) (.fork (.fork (.fork (.leaf 0x1cad04c40df) (.leaf 0xaec2ba8ae8))
      (.leaf 0x14f54ee5369)) (.fork (.fork (.leaf 0xec93134bb7) (.leaf 0xaac262891c1fdc0d503040a3))
      (.leaf 0x81fdf37)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25289482518944)
      (.leaf 0x13e24a8916240888a9)) (.fork (.leaf 0x628cc07) (.leaf
      (words [0xf626d88bf22c8893, 0x4eb636bcc7931c4a, 0x73dcb872c9c893b2, 0x27cf1f387c35dec7,
      0x1be86f207881d207, 0x24328bf2])))) (.fork (.fork (.leaf 0x5374825) (.leaf 0x7cec13b))
      (.leaf 0x586d607))) (.fork (.fork (.fork (.leaf 0x7c2df09) (.leaf 0x112)) (.fork
      (.leaf 0x207b36fcd83) (.leaf 0x90fcdab31c4c5c31308aa))) (.fork (.fork (.leaf 0x21b7)
      (.leaf 0x6ce8ecd36fc7d9)) (.leaf 0x205f6d7db43)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53454cf) (.leaf 0x8191f247791ca4319c8a4)) (.fork (.leaf 0x31e4c6f)
      (.leaf 0x5ebd7723b34eb531f0c7231c0bfa26d47f7))) (.fork (.fork (.leaf 0xc15265491d)
      (.leaf 0x3b84bb72e9c9b31f980d7)) (.leaf 0x6cbd8a7))) (.fork (.fork (.fork
      (.leaf 0x17a504940b7) (.leaf 0xc18297484b2110842)) (.leaf 0x90f4ee1)) (.fork (.fork
      (.leaf 0x7c74af5) (.leaf
      (words [0x4822c489b224c857, 0x8a6226b098725489, 0xfa0aff2bb0aa92a7, 0xc3150c163018bfc2,
      0xe5236bcda73584d1, 0x88fa03b30eca3aac, 0x408901a3ef8fa63e, 0x8a453114a45210f8,
      0x93624d812984a312, 0xcc54f5535d3da4d9, 0xc86f20547cb9f2c6, 0x90fe2f])))
      (.leaf 0x22ff77f5dd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31acc67)
      (.leaf 0x6cf19fc62f0ebc35f0b03)) (.fork (.leaf 0x728cc67)
      (.leaf 0xee13b44ec23b00da7360cc7231247f7))) (.fork (.fork (.leaf 0x6c74859)
      (.leaf 0x1dd87710ea835b49a8)) (.leaf 0x1b375de5759))) (.fork (.fork (.fork (.leaf 0x342c087)
      (.leaf 0xc11)) (.leaf 0x6cfcebf)) (.fork (.fork (.leaf 0x17612b84ab9)
      (.leaf 0xbe82f98ba62aa48241fb47c8)) (.leaf 0x243d72f5c9f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63a58e5) (.leaf 0xdb836b8da4)) (.fork (.leaf 0x6d94da5) (.leaf 0xc162fe0ba7)))
      (.fork (.fork (.leaf 0x18c3270c983) (.leaf 0xec13608b02)) (.leaf 0x1c9d68759e1))) (.fork
      (.fork (.fork (.leaf 0x2a747d9) (.leaf 0x81d207281c206e)) (.leaf 0x18ab539d4c7)) (.fork
      (.fork (.leaf 0x539cbe3) (.leaf 0xbe82ab0a631f240b9)) (.leaf 0x24337cd5f1f))))))

/-- A part of `db6_11`. -/
def db6_11_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x222c889) (.leaf 0x86fe1ab)) (.fork
      (.leaf 0x1787311cbf7) (.leaf
      (words [0x4421088261f9c7d2, 0x4980227889b211c8, 0x8be82bb4aa9297, 0x635b0d623124c063,
      0xea236bcda73600d7, 0x2151a3b84eb63ab0, 0x62c18a6627978859, 0x1c68218da62f18b8,
      0x9c9e7269c986d49b, 0xcb1f227c79dc8728, 0xc868a05e816a0587, 0x242a8bf21b])))) (.fork (.fork
      (.leaf 0x4554895) (.leaf 0x6c740d7)) (.leaf 0x20495435503))) (.fork (.fork (.fork
      (.leaf 0x772ddc9) (.leaf 0x36a8c6a22a8125)) (.fork (.leaf 0x1f3736ecd77)
      (.leaf 0x163e588082e))) (.fork (.fork (.leaf 0x7c249b5) (.leaf 0x1c923b34bac2bb0ae22b807d8))
      (.leaf 0x1de56d95b29)))) (.fork (.fork (.fork (.fork (.leaf 0x114c45291484519144)
      (.leaf 0x1b3a6cc1b266c70c19)) (.fork (.leaf 0x81dcc7f) (.leaf 0x5424109))) (.fork (.fork
      (.leaf 0x22e52294891) (.leaf
      (words [0xa435d8d752bd89b3, 0x167a59715273ad8d, 0xc71f187c297ba5e7, 0x786f21b27cd9f287,
      0x90a242]))) (.leaf 0x5e75789))) (.fork (.fork (.fork (.leaf 0x153104c40a5)
      (.leaf 0x22fd81ea07881da055)) (.leaf 0x205d3b74ebf)) (.fork (.fork (.leaf 0x7214ae5)
      (.leaf 0x63718da59ed51a31f8c603170c072fc0be42aa491d)) (.leaf 0x21af77bddc7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x301cc03) (.leaf 0x58696105818aad)) (.fork (.leaf 0x1b4d312cc19)
      (.leaf 0x90aa4288689b53312489c22307f71f9c11b))) (.fork (.fork (.leaf 0x62f4841)
      (.leaf 0x3a80d602b809a0)) (.leaf 0x18d35e4d743))) (.fork (.fork (.fork (.leaf 0x2234109)
      (.leaf 0x130)) (.leaf 0x5e84ee1)) (.fork (.fork (.leaf 0x541caa3) (.leaf
      (words [0x5a211883c20a07d8, 0xc91c22c88aa22308, 0x98c9b5268899b260, 0x12b78abd2ab4aa52,
      0xd6231c0c67316cbb, 0x8975e5d70eb635d8, 0x6c79b1c67c17765d, 0xf67289b366cc1b22,
      0x24328189d]))) (.leaf 0x21ab729dc8d)))) (.fork (.fork (.fork (.fork (.leaf 0x5e8579d)
      (.leaf 0x81720528120d7f2bf89be)) (.fork (.leaf 0x62acd6b)
      (.leaf 0x1b3867c18ba6270ea935d8c183054a5d21500d5))) (.fork (.fork (.leaf 0x5dc49b3)
      (.leaf 0x8111dd83b80c542eb0ae52aa49b3)) (.leaf 0x207363c58bb))) (.fork (.fork (.fork
      (.leaf 0x207904e40fd) (.leaf 0x175a5d61752)) (.leaf 0x5d954e5)) (.fork (.fork
      (.leaf 0x4924c0b) (.leaf 0x1fdc0c102dc0a3)) (.leaf 0x22e97cadf15)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x298ca5d) (.leaf 0x5d496125348999)) (.fork (.leaf 0x18ef31bcc01)
      (.leaf 0x63098b862c98b062b94f653c8d753010c0221180a3))) (.fork (.fork (.leaf 0x58f482d)
      (.leaf 0x1b7468d18f4)) (.leaf 0x1b2f58b5619))) (.fork (.fork (.fork (.leaf 0x812e049)
      (.leaf 0xd6f)) (.fork (.leaf 0x11513b44e45) (.leaf 0xc6b))) (.fork (.fork (.leaf 0x3604b03)
      (.leaf 0x177453d0eb435d09b5)) (.leaf 0x77edcb7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x153e54f153a54e1536) (.leaf 0x227089222207ed)) (.fork (.leaf 0x4f54d1f)
      (.leaf 0x3b4498b24887f7))) (.fork (.fork (.leaf 0x453c945)
      (.leaf 0x3b80ebf3aa4d6b305cbb72eb0a6326cc9ac)) (.leaf 0x1ca163858a1))) (.fork (.fork (.fork
      (.leaf 0x1a1d04740cd) (.leaf 0x207126cc7ce)) (.leaf 0x189d4485101)) (.fork (.fork
      (.leaf 0x2fa4bad) (.leaf 0x81c205277398ef6344c72305cc01)) (.leaf 0x77ddde5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3608d8035f8d7c) (.leaf 0xebe3ad0eaa3a80bb1)) (.fork
      (.leaf 0x77acc69) (.leaf 0x243290a21be86ca0547cd5df772ccedd36ecdaf314c894))) (.fork (.fork
      (.leaf 0x1b7d22fc859) (.leaf 0x1dfe31c09b31fc07ce)) (.leaf 0x1ca15e6d75d))) (.fork (.fork
      (.fork (.leaf 0x10e1028c087) (.leaf 0x20713b34ebf36c0c712edca6322c485a)) (.leaf 0x72dcea1))
      (.fork (.fork (.leaf 0x628cae5) (.leaf 0x18a2588d6195844ea23588ae1)) (.leaf 0x7c8dde9))))
      (.fork (.fork (.fork (.fork (.leaf 0x68eda39) (.leaf 0x77f1df277a0eab2bb09ac)) (.fork
      (.leaf 0x1cb136c4d61) (.leaf 0x8bf207a77a1de07779c9e6320ed13a84daf357cc7a31c4aec26508aa)))
      (.fork (.fork (.leaf 0x1b2f26b4999) (.leaf 0x833)) (.leaf 0x205d68759ff))) (.fork (.fork
      (.fork (.leaf 0x313488b) (.leaf 0x48bc0af)) (.leaf 0x1a0354054cf)) (.fork (.fork
      (.leaf 0x152731acbe9) (.leaf 0x22fd72c9ca87251c923b44e9f2b889a2)) (.leaf 0x816e045))))))

/-- A part of `db6_11`. -/
def db6_11_58 : Bank ℕ :=
  .fork db6_11_56 db6_11_57

/-- A part of `db6_11`. -/
def db6_11_59 : Bank ℕ :=
  .fork db6_11_55 db6_11_58

/-- A part of `db6_11`. -/
def db6_11_60 : Bank ℕ :=
  .fork db6_11_52 db6_11_59

/-- A part of `db6_11`. -/
def db6_11_61 : Bank ℕ :=
  .fork db6_11_45 db6_11_60

/-- A part of `db6_11`. -/
def db6_11_62 : Bank ℕ :=
  .fork db6_11_30 db6_11_61

/-- A part of `db6_11`. -/
def db6_11_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0x8166047)) (.fork
      (.leaf 0x153131c4be5) (.leaf 0x90f64278bce2e577a1de67789de17738eab2bb09ac))) (.fork (.fork
      (.leaf 0x31a48ab) (.leaf 0x48fc0c1)) (.leaf 0x1b2153854d7))) (.fork (.fork (.fork
      (.leaf 0x6c8db21) (.leaf 0x7ce9f307c98eb32bd09b4)) (.fork (.leaf 0x1cb736fcd61)
      (.leaf 0x22fc8179dde7278ed13a84daf357cc7a31c48aa))) (.fork (.fork (.leaf 0x1b2d26b499b)
      (.leaf 0xfab)) (.leaf 0x206968a5a01)))) (.fork (.fork (.fork (.fork (.leaf 0x360cd7d)
      (.leaf 0x3b08eb83ab8ea42edc7f6)) (.fork (.leaf 0x77ccc73) (.leaf 0x31247f7))) (.fork (.fork
      (.leaf 0x721488d) (.leaf 0xc7f31909b31fc07ce)) (.leaf 0x1cab5ead761))) (.fork (.fork (.fork
      (.leaf 0x10f902e4087) (.leaf
      (words [0xf62edca6322c08a6, 0x153a3afcd7d31c4b, 0x2f98bc5eb978c5dc, 0xf8bce2e581c5b3a6,
      0x909e2f]))) (.leaf 0x72dcea5)) (.fork (.fork (.leaf 0x629caeb)
      (.leaf 0x62897635d617443a88d622b84ab9)) (.leaf 0x7c9dde3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2a28a882a18a84) (.leaf 0x5d896225388ea2358899f)) (.fork (.leaf 0x18f931e4c01)
      (.leaf 0x22f381c9f177755c9531c48b2))) (.fork (.fork (.leaf 0x16572254831)
      (.leaf 0x3608d642eb47ec)) (.leaf 0x1b3958dd619))) (.fork (.fork (.fork (.leaf 0x814e051)
      (.leaf 0x126b)) (.fork (.leaf 0x12853b1ce51) (.leaf 0x8b1))) (.fork (.fork (.leaf 0x3a94ae3)
      (.leaf 0x17b054c0db0)) (.leaf 0x7c2dc85)))) (.fork (.fork (.fork (.fork (.leaf 0x5815601)
      (.leaf 0x3178c543128ba7)) (.fork (.leaf 0x14c3) (.leaf 0x206322a08a4))) (.fork (.fork
      (.leaf 0x1387261c95b) (.leaf 0x6ce8ea935acc182edca6326cc9ac)) (.leaf 0x1cbf63ed8a5))) (.fork
      (.fork (.fork (.leaf 0x1a3b04ec0cd) (.leaf 0x1b386cd9b346270c643124c1a3010c0226cc8471fdc7ce))
      (.leaf 0x4555145)) (.fork (.fork (.leaf 0x301cbad) (.leaf 0x262884f)) (.leaf 0x77edded))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224c891) (.leaf 0x90be2ef)) (.fork
      (.leaf 0x178b3134bfb) (.leaf 0x243490a21bc86a21a281f205e3b24ec23b00daf369cd7f2c009c0)))
      (.fork (.fork (.leaf 0x45fc8bd) (.leaf 0x6cc40d5)) (.leaf 0x205d54754ff))) (.fork (.fork
      (.fork (.leaf 0x1dd67751dd27741dce) (.leaf 0x52f8985)) (.fork (.leaf 0x812cd81)
      (.leaf 0x1dfe7779c9e3b44ea136fcdaf360cc6f2bfc9be))) (.fork (.fork (.leaf 0x7c649b5)
      (.leaf 0x6d4d8dc6348ecd36fcc7e305cc0d2edc89d)) (.leaf 0x1ded6dc5b2d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x455d155) (.leaf 0x8129f0a7729c8a311c88a)) (.fork (.leaf 0x81fcc7d)
      (.leaf 0x5de4af5))) (.fork (.fork (.leaf 0x22f922e4891) (.leaf
      (words [0x1d22a08861f9c7d2, 0x8be42edcba626cc9, 0x3f14f85378d762fd, 0x85e957745d9d51b5,
      0x22e57ca9f2]))) (.leaf 0x22e55e95791))) (.fork (.fork (.fork (.leaf 0x2dc0ad)
      (.leaf 0x81c4eab35a4bb0298c9b321687ce)) (.leaf 0x20613b74ec3)) (.fork (.fork
      (.leaf 0x7274ae1) (.leaf
      (words [0x8c216884620f0828, 0x89ab22c88aa22508, 0x16cba72bd8aec26d, 0xc35ccd623584c6e3,
      0xebe3aacdbf35f8d7, 0xe18dc63698bf3b68, 0x7269c846d99a2663, 0x288169f2072d1ca2, 0x90ca4])))
      (.leaf 0x21b577b5dcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3034c0b)
      (.leaf 0x5d6174e5d10ab7)) (.fork (.leaf 0x1b53314cc17)
      (.leaf 0x207e81d206a3b44ec23b00ebe360c7d8))) (.fork (.fork (.leaf 0x18c7221c841)
      (.leaf 0x3ac8d722bc89b2)) (.leaf 0x18f15ec5743))) (.fork (.fork (.fork (.leaf 0x22ac127)
      (.leaf 0x1f31)) (.leaf 0x629ceab)) (.fork (.fork (.leaf 0x5494aa3)
      (.leaf 0x174e586160b31f8c6a3180c4c3034c062fe8bf82fc0be8)) (.leaf 0x21b372cdc8b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17b45ec97b05eb97ac) (.leaf 0x90a22e886a0da7)) (.fork
      (.leaf 0x62ecd7d) (.leaf 0x90a22fe86f21a872cdc9e3b44ec9369cd5f2b889a2))) (.fork (.fork
      (.leaf 0x5dec9bd) (.leaf 0x86ae06981220447221c843b34c603128c062fa0bb7))
      (.leaf 0x207963ed8bb))) (.fork (.fork (.fork (.leaf 0x21af04bc107) (.leaf 0x5ea97a85e997a4))
      (.leaf 0x5da54e7)) (.fork (.fork (.leaf 0x4a3cc51) (.leaf 0xc102dc0a3))
      (.leaf 0x22e97c8df17))))))

/-- A part of `db6_11`. -/
def db6_11_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c883020b882c) (.leaf 0x2427819e05d))
      (.fork (.leaf 0x167f31fcbef) (.leaf
      (words [0xba22707f71f3c0a3, 0xcba72b78a6324708, 0x5dcc793170c4a2f8, 0x13b00eac36a8d7e3,
      0x8ba628989c5468ee, 0x20446301])))) (.fork (.fork (.leaf 0x20cc7f7) (.leaf 0x58f40ad))
      (.leaf 0x53c54ef))) (.fork (.fork (.fork (.leaf 0x6df5b7b)
      (.leaf 0x31f8c7431a8c603158c4c3068c103018bfc2fc8be8)) (.fork (.leaf 0x1dfb36ecd6b) (.leaf
      (words [0x5f31ecc7127008aa, 0x179b3a84daf3608d, 0x18205c7c41dde727, 0xf81fa07c81ca0628,
      0x90f62f38b961a])))) (.fork (.fork (.leaf 0x724c9a1) (.leaf 0x1b3b2eb49b3))
      (.leaf 0x1c8d6d2db23)))) (.fork (.fork (.fork (.fork (.leaf 0x3b04ebd)
      (.leaf 0x177a5dc17665d70bfb)) (.fork (.leaf 0x7cdcc79) (.leaf 0x5e1c107))) (.fork (.fork
      (.leaf 0x7c7489d) (.leaf 0xc1a300c9b31fc07ce)) (.leaf 0x1f095e1d771))) (.fork (.fork (.fork
      (.leaf 0x13890334099) (.leaf 0x81c9f3877d9dec7298ebf31f0c7831c8bb1298c9c026b08b822a08a6))
      (.leaf 0x1f0d3b34eb5)) (.fork (.fork (.leaf 0x1a23) (.leaf 0x177d35fcc062edc9ab26180c1))
      (.leaf 0x81a5de3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2bfcafd)
      (.leaf 0x5e916645490da4)) (.fork (.leaf 0x1a3d31f4c0f) (.leaf 0xabc))) (.fork (.fork
      (.leaf 0x178d222483d) (.leaf 0x7781dd67730d69)) (.leaf 0x1f3959ed631))) (.fork (.fork (.fork
      (.leaf 0x86ce1af) (.leaf 0x207f81c5cb85eb8ecd3afcdb03578c713128bb726908b322c0131))
      (.leaf 0x58c4eb3)) (.fork (.fork (.leaf 0x4f4ca9b)
      (.leaf 0x679d8b9590963c58dd6285860bef2ab482c)) (.leaf 0x8195ca3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17465d117425d0173e) (.leaf 0x7279c947228d5f2b889a2)) (.fork (.leaf 0x58fcd7f)
      (.leaf 0x31f0c7222a87f7))) (.fork (.fork (.leaf 0x586499b)
      (.leaf 0x6cd18d262d0ec63600d6c3588c483060ba72bd49b3)) (.leaf 0x1f17634d8b9))) (.fork (.fork
      (.fork (.leaf 0x3fc0eb) (.leaf 0xc543148c50)) (.leaf 0x1b314ecd397)) (.fork (.fork
      (.leaf 0xedb316cbb1) (.leaf 0xc043008bb1)) (.leaf 0x7c65f07)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x26189842608980) (.leaf 0x4fd12b445d103431d08b1)) (.fork
      (.leaf 0x62b4c05) (.leaf
      (words [0xf71f987d81f3c0a3, 0x889c225084620a07, 0xe9cafc2b788ba227, 0x13b24daa3124c022,
      0x50053e94e25370ee, 0x21dc872116665921, 0x20447c])))) (.fork (.fork (.leaf 0x539c829)
      (.leaf 0x8194125)) (.leaf 0x18a3588d607))) (.fork (.fork (.fork (.leaf 0x1f167c51f127c41f0e)
      (.leaf 0xed7)) (.fork (.leaf 0x868cda7) (.leaf 0xee13b448aa))) (.fork (.fork (.leaf 0x22f7)
      (.leaf 0x6ce8dbf302cc032168854)) (.leaf 0x20676d9db3f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x538d4df) (.leaf 0x81a9f2a77a9caa319c8aa)) (.fork (.leaf 0x393cd0f)
      (.leaf 0xedd3b34daf3608c71314c7f7))) (.fork (.fork (.leaf 0x268c923)
      (.leaf 0x3b84c182edcba726cc7e6)) (.leaf 0x6ccd8b1))) (.fork (.fork (.fork
      (.leaf 0x17b904e40b7)
      (.leaf 0x8185c926d45a1c6280ec03afcd803170c4c3060c162bf4a5d26ac996262c842)) (.leaf 0x4894fa5))
      (.fork (.fork (.leaf 0x7c8caf5) (.leaf
      (words [0x4822c4889215c7e7, 0x8c4a3058ba62a209, 0x8f8d7335accfe31c, 0x23e80ee13b44e523,
      0x15444590113e98fa, 0x812964a512564559, 0x4f593d44d993624d, 0x8bd61b3544d4d7])))
      (.leaf 0x24257795ddb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31c4c6f)
      (.leaf 0x6d21a086320ec8)) (.fork (.leaf 0x72a4c6b) (.leaf 0xee13b44ec2360cc4930687f7)))
      (.fork (.fork (.leaf 0x6cac857) (.leaf 0x243d8bce1af77b1de87731dca7721dc43aacd692bb09ac))
      (.leaf 0x1b415e05759))) (.fork (.fork (.fork (.leaf 0x35e40f5)
      (.leaf 0x7c31f0431d0c062edcbad2bf8ae2298c85a21507ed)) (.leaf 0x6d34ecd)) (.fork (.fork
      (.leaf 0x17652b84abd) (.leaf 0x177d3afcbad2c089ab1fb47cf)) (.leaf 0x243d72f5ca1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x63cd8f1) (.leaf 0x45f117245a0e472a20948)) (.fork
      (.leaf 0x35a4d5f) (.leaf 0x90d62f38151f147779dd47729cb472b9c9e7271c9835acc532bb09bc24747c8)))
      (.fork (.fork (.leaf 0x18c326fc987) (.leaf 0x1f373ad89b6)) (.leaf 0x1ca3689d9e5))) (.fork
      (.fork (.fork (.leaf 0xaa7209c7d9) (.leaf 0x86fa1bc86ea1b8)) (.leaf 0x18af53ad4c7)) (.fork
      (.fork (.leaf 0x53bcbe7) (.leaf 0x2ab00a3)) (.leaf 0x24337cb5f21))))))

/-- A part of `db6_11`. -/
def db6_11_65 : Bank ℕ :=
  .fork db6_11_63 db6_11_64

/-- A part of `db6_11`. -/
def db6_11_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0x21bb81fe04d)) (.fork
      (.leaf 0x58c4bed) (.leaf 0x54a152436f8dba36b88bc20e482f1f9c0a3))) (.fork (.fork
      (.leaf 0x35f47e7) (.leaf 0x4fdc13b)) (.leaf 0x53e54e5))) (.fork (.fork (.fork
      (.leaf 0x1b4c6d29b486d19b44) (.leaf 0x81e206e8190ec32bf09bc)) (.fork (.leaf 0x7764d69)
      (.leaf 0x81ea07881da06e8190ea135f89bc))) (.fork (.fork (.leaf 0x6d24997)
      (.leaf 0xeaa2ec49b3)) (.leaf 0x243d68fda1f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3928e483918e44) (.leaf 0x54094f853b94e42f94828)) (.fork (.leaf 0x7c64c5b)
      (.leaf 0x5ee4139))) (.fork (.fork (.leaf 0x77848a1) (.leaf 0xc6430089b31fc07ce))
      (.leaf 0x5dc576f))) (.fork (.fork (.fork (.leaf 0x123902e4091) (.leaf 0x102d))
      (.leaf 0x1de13b84eab)) (.fork (.fork (.leaf 0x678cae3) (.leaf 0x586160e5810ab0))
      (.leaf 0x8135dc5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2af4abb)
      (.leaf 0x5dd963653d8eb635d89b5)) (.fork (.leaf 0x6804c0f) (.leaf 0xaa9))) (.fork (.fork
      (.leaf 0x5d74839) (.leaf 0x1f2c77b0c73)) (.leaf 0x58ed627))) (.fork (.fork (.fork
      (.leaf 0x81c606f) (.leaf
      (words [0x22aa0a631f987d9, 0x8c7c2ff0bf22ec0b, 0x6fcd8035b0d62357, 0x4588161c3b08ea93,
      0x175c58f963]))) (.leaf 0x53a4ea9)) (.fork (.fork (.leaf 0x40dca81)
      (.leaf 0x3b34c6a3180c4c3128c062fa0bb7)) (.leaf 0x7cb5caf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x58bd62d) (.leaf 0x54695105418aa2)) (.fork (.leaf 0x540cd83) (.leaf 0xbf82fd883b)))
      (.fork (.fork (.leaf 0x53b49ad) (.leaf
      (words [0x5820e08321fc47d2, 0x49b3268898b22408, 0xfa0b002bf8ab6297, 0xa3054c062ff0bf22,
      0xc603178c5c3150c1, 0xfcd7e35b0d60319c, 0x3b08ebf3ab0ea036, 0x1854c152654494d8,
      0xd670599965258916, 0xdd17645d7975c5d6, 0x262f17be5ee17765, 0xa2667c58f063998c,
      0xd9b2e6c91b1e6c71, 0x72fdb786cf1b3a6c, 0x20788121f26]))) (.leaf 0x1de563958a9))) (.fork
      (.fork (.fork (.leaf 0x1b7104c40d7) (.leaf 0x18a6301ca5d26cc98b1fc07ce)) (.leaf 0x4a3d28b))
      (.fork (.fork (.leaf 0xdbb31fcbad) (.leaf 0x306caac247484e03040b7)) (.leaf 0x818df2b))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c48af) (.leaf 0x138849211083f2084f))
      (.fork (.leaf 0x17b931e4bf7) (.leaf
      (words [0x2bd89c026d889c, 0xcd7f35d8c5e3170b, 0xb24ec03af8daf369, 0xc68f9a3b6874ee13,
      0xf2c7c91f227771c9, 0x8a07c818205a7cb9, 0x90aa2fc86fa1bc86])))) (.fork (.fork
      (.leaf 0x4f6489b) (.leaf 0x776411b)) (.leaf 0x243f54f551f))) (.fork (.fork (.fork
      (.leaf 0x77cddef) (.leaf 0xa8b)) (.fork (.leaf 0x2063369cd83) (.leaf 0xed136bc8aa))) (.fork
      (.fork (.leaf 0x81649c3) (.leaf 0xec6316cc18300cbb121688541f3c107)) (.leaf 0x1f3d6de5b31))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e3538b) (.leaf 0x8171f1c7771c9c316c89c)) (.fork
      (.leaf 0x22eb31acc53) (.leaf 0x81c9f327cb9df73b74ecd36bcd8331c4c5d314c8b22278894))) (.fork
      (.fork (.leaf 0x2b7c99f) (.leaf
      (words [0x8720f0832035c0af, 0x88b222a08a022208, 0xbb0aa226cc9a122f, 0x62fa0be42edcba62,
      0xc603174c543128c0, 0xacd7f35d8d753198, 0x53994e45378ee03a, 0x74589952454194f8,
      0x58e45ee97b05e717, 0x1ca0723]))) (.leaf 0x67c58b7))) (.fork (.fork (.fork
      (.leaf 0x175f037c0b7) (.leaf 0x206e3afcc7f2bf09bc1fb47c9)) (.leaf 0x86a4ecd)) (.fork (.fork
      (.leaf 0x7714aeb) (.leaf 0x1b266298d682bb49a8)) (.leaf 0x22f577cddcf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x314cc51) (.leaf 0x6cb99ee62b8eae35b8aeb)) (.fork
      (.leaf 0x7214c4d) (.leaf 0x242a86fa1a9819e054814a04a7cb5de67791de27718ec9369cc492228886)))
      (.fork (.fork (.leaf 0x215484b) (.leaf 0x8119dcc7218d6c35a8d62311cba72bb09b3248c886))
      (.leaf 0x1a0b5e2d74f))) (.fork (.fork (.fork (.leaf 0x2be40f5) (.leaf 0x1389))
      (.leaf 0x6824ec9)) (.fork (.fork (.leaf 0x16312bccaaf)
      (.leaf 0x17465d115303198c182edca63049c0b7)) (.leaf 0x22ff72f5c95)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18c263018be62f18ba) (.leaf 0x22e08ae22907f11f487c8)) (.fork (.leaf 0x68acdab)
      (.leaf 0x3b44daf360cc7a31c4bad22a88a6))) (.fork (.fork (.leaf 0x18a726ac981)
      (.leaf 0x77a9dc47210eab36acc7e31a8bb72eb4ae926f89b4)) (.leaf 0x6cc59f7))) (.fork (.fork
      (.fork (.leaf 0x98b212c7c9) (.leaf 0x1a3468c9a2e)) (.leaf 0x5eed53b)) (.fork (.fork
      (.leaf 0x2ff4be9) (.leaf 0x2ab0831)) (.leaf 0x22fd7cfdf15))))))

/-- A part of `db6_11`. -/
def db6_11_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213484b) (.leaf 0x81e6063)) (.fork
      (.leaf 0x5dbcbfb) (.leaf 0xbe8298c7f71f200a3))) (.fork (.fork (.leaf 0x3e84829)
      (.leaf 0x629c0c1)) (.leaf 0x53f54f3))) (.fork (.fork (.fork (.leaf 0x72adca9)
      (.leaf 0x2ff0abc20f00b7)) (.fork (.leaf 0x1f2336acd75) (.leaf 0x22fc777ced13a84daf3608c71)))
      (.fork (.fork (.leaf 0x77149a9) (.leaf 0x3b34dbf1fc07ed)) (.leaf 0x6ce5b27)))) (.fork (.fork
      (.fork (.fork (.leaf 0xfa83e98fa43e88fa0) (.leaf 0x67f19f267a19de303484a)) (.fork
      (.leaf 0x8164c61) (.leaf 0x5de89c1))) (.fork (.fork (.leaf 0x818c8ab)
      (.leaf 0x67998a63af8d753594c182edcbad26cc9a124700d5)) (.leaf 0x20535e4d77f))) (.fork (.fork
      (.fork (.leaf 0x14e703ac0a3)
      (.leaf 0x86f207c8181f367c81f0a7729cbc7280dbb35d4d6931ecc5b298c9b322f07ce)) (.leaf 0x7cd4eb7))
      (.fork (.fork (.leaf 0x6d04b03) (.leaf 0x18cc3b30c4d305cc0d)) (.leaf 0x777ddc5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2fbcbed) (.leaf 0x3058c0c3008a5d)) (.fork
      (.leaf 0x6ce4c19) (.leaf 0x3124bb72e987f7))) (.fork (.fork (.leaf 0x212c841)
      (.leaf 0x1dfa7798eab2ba89aa)) (.leaf 0x243f59fd65d))) (.fork (.fork (.fork
      (.leaf 0x242a90a24269092422) (.leaf
      (words [0xf22ba09c022c8894, 0xcc713120ba72c00a, 0x248ecd3aa4dbb36a, 0xc7761cb572c9c987,
      0x4a8111f3f7c71dd, 0x81fe072815a]))) (.leaf 0x5daceab)) (.fork (.fork (.leaf 0x14e72bacaa9)
      (.leaf 0x6c998a631f8c7c31e8c712ec4af6248c8bc22e88b8229c139)) (.leaf 0x7245c87)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5ddd773) (.leaf 0x7c71f127c20d732bd09b4)) (.fork
      (.leaf 0x5decd7f) (.leaf 0xeb7))) (.fork (.fork (.leaf 0x1677) (.leaf
      (words [0xb72aa09b326a899b, 0xc062fdcbe82f94b, 0x5d8d623174c4a306, 0x93af8dbe3600d7e3,
      0x63c54714f953d14e, 0x89b1c5e017745901, 0x6cd9b2e6ca9b266c, 0xec7731dc67281c84, 0x1d])))
      (.leaf 0x204563258c1))) (.fork (.fork (.fork (.leaf 0x1f1d04740f5) (.leaf 0x14c653114be))
      (.leaf 0x58c54f5)) (.fork (.fork (.leaf 0x4394be5) (.leaf 0x6d21a085e25743))
      (.leaf 0x21b57cb5f0b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26ac9a9)
      (.leaf 0x43e10ee4390e463418947)) (.fork (.leaf 0x18c7311cc01) (.leaf 0x2edca5d1fc00a3)))
      (.fork (.fork (.leaf 0x153522c4829) (.leaf 0x3500c0)) (.leaf 0x19f758dd60f))) (.fork (.fork
      (.fork (.leaf 0x7cadf29) (.leaf 0xeb9)) (.fork (.leaf 0x36fcdab) (.leaf 0x21aa))) (.fork
      (.fork (.leaf 0x3064a63) (.leaf 0x590964058f963c)) (.leaf 0x243f6dedb61)))) (.fork (.fork
      (.fork (.fork (.leaf 0x54054ff) (.leaf 0x81e1f3877e1cb831ec8b8)) (.fork (.leaf 0x11213584d07)
      (.leaf 0xed136bcc71319c7f7))) (.fork (.fork (.leaf 0x3ab49ad) (.leaf 0xee035a4bac2aa49b3))
      (.leaf 0x62cd89d))) (.fork (.fork (.fork (.leaf 0x18dd04740c3)
      (.leaf 0x1de07779b2c67b0ecd3ab0ea835a4c022bb0aeb29749ac)) (.leaf 0x21a940a500b)) (.fork
      (.fork (.leaf 0x81d4b03) (.leaf 0xc7e31e0c1a3060c0e1fdc7e61f2013903540c1))
      (.leaf 0x243f77fdddd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3584d5f)
      (.leaf 0x9be26d09aa268091d)) (.fork (.leaf 0x773cc51)
      (.leaf 0x20627c89df677b1de272897a55d80ec03ad8c6a3198bfa2fe0bb12b88ade))) (.fork (.fork
      (.leaf 0x1b57224c85b) (.leaf 0x77e5dd835b4c6f31a889a1fc07d2)) (.leaf 0x5dc5765))) (.fork
      (.fork (.fork (.leaf 0xfab02bc07b) (.leaf
      (words [0xa2267891d20d8832, 0x8bf82fdc9c026f09, 0xad8eac35d8d6c2fe, 0x658914fa53c14dc3,
      0x76b5d9975e590962, 0x177c5db9]))) (.leaf 0x1c993b84ea1)) (.fork (.fork (.leaf 0x177f2c0cabd)
      (.leaf 0x18b05df4ebf35fcd7635b0d622fa09ab)) (.leaf 0x7c2ddc5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x680d9fd) (.leaf 0x6de9b706d98996)) (.fork (.leaf 0x7284d63)
      (.leaf 0x22fd8bd5ca87279c8a3a84d5f2b889a2))) (.fork (.fork (.leaf 0x19f126cc98d) (.leaf
      (words [0x5a20f083220907ec, 0xc98722f88bb22948, 0x578bb12aa4a6326c, 0xa5d70eaa3690d7c3,
      0x177]))) (.leaf 0x1f0768259f1))) (.fork (.fork (.fork (.leaf 0x2f9c829) (.leaf 0x43840a3))
      (.leaf 0x18f154d54c7)) (.fork (.fork (.leaf 0x150b3134be7) (.leaf 0x243d77e9df877d9ddf))
      (.leaf 0x7cb5f29))))))

/-- A part of `db6_11`. -/
def db6_11_68 : Bank ℕ :=
  .fork db6_11_66 db6_11_67

/-- A part of `db6_11`. -/
def db6_11_69 : Bank ℕ :=
  .fork db6_11_65 db6_11_68

/-- A part of `db6_11`. -/
def db6_11_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x21b381ce04b)) (.fork
      (.leaf 0x16153054bed) (.leaf 0x2fecbe42f88bb02e9891d))) (.fork (.fork (.leaf 0x344c7ed)
      (.leaf 0x4d840a5)) (.leaf 0x1b53544d4d7))) (.fork (.fork (.fork (.leaf 0x6cddb33)
      (.leaf 0x81ea0708198ebd2bf89be)) (.fork (.leaf 0x7714d69) (.leaf
      (words [0x712bd8ae829747d2, 0x8eb336bcd7e35d4c, 0x289c8c7220ec93af, 0xc7cb9f1072a9ca67,
      0x6a818a04c812df3, 0x86f21a281d6])))) (.fork (.fork (.leaf 0x1b3b270c995) (.leaf 0x1635))
      (.leaf 0x21b368cda0d)))) (.fork (.fork (.fork (.fork (.leaf 0x36d0db236c0dae)
      (.leaf 0x4f093b84eb93a4)) (.fork (.leaf 0x7c14c47) (.leaf 0xed13b34ec236bcd8331c47f7)))
      (.fork (.fork (.leaf 0x72bc8af) (.leaf 0x68e8c67303484a)) (.leaf 0x1cbb5eed761))) (.fork
      (.fork (.fork (.leaf 0x1159046c087) (.leaf 0x72f8ea53a80d6026909a0)) (.leaf 0x1dc53b34eab))
      (.fork (.fork (.leaf 0x62ecb03) (.leaf
      (words [0xa929887cf035c0a3, 0x8c042edcae12ab4a, 0x80551e535cd7f301, 0x627975958f161e5,
      0x62f18b]))) (.leaf 0x7cdddfd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ac8ab02ab8aac) (.leaf 0x5db162c53b0eac35b09ab)) (.fork (.leaf 0x679cc0b)
      (.leaf 0x3b44bb71fdc0a3))) (.fork (.fork (.leaf 0x167b22ec82f) (.leaf 0x67f99e0303484c))
      (.leaf 0x1c99597561f))) (.fork (.fork (.fork (.leaf 0x206a81a20668192062)
      (.leaf 0x86ecc7c31e8c4d)) (.leaf 0x4fdce5f)) (.fork (.fork (.leaf 0xfa52aa4a81)
      (.leaf 0x1660595964c)) (.leaf 0x7c7dc99)))) (.fork (.fork (.fork (.fork (.leaf 0x586d619)
      (.leaf 0x45811564530d052a2894a)) (.fork (.leaf 0x539cd69)
      (.leaf 0x81a1f2d7c81deb3b44daf360c7f7))) (.fork (.fork (.leaf 0x5314987) (.leaf
      (words [0xa6228089022207f1, 0xaf627009b326508, 0x128c062fa0bb72c0, 0xe35d8c7e3198c603,
      0xecd3afcdbe3600d7, 0xdd67a597153a5470, 0x6ccd7aa5e917865d, 0xe67721ca67221b64,
      0xa0627cfdf187c31d, 0x81a]))) (.leaf 0x62ed8a9))) (.fork (.fork (.fork (.leaf 0x1b3b03f40d7)
      (.leaf
      (words [0x9a216084d1fdc0c1, 0xca5d26308be22808, 0x14bfa2fc0bb72e9, 0xc31f8c6a3130c1a3,
      0x44633150336f8db, 0x8132]))) (.leaf 0x22eb45a514f)) (.fork (.fork (.leaf 0x3154bad)
      (.leaf 0x7738c5e2e9c8912228888)) (.leaf 0x812df05)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x22a88a822988a4) (.leaf 0x90de435)) (.fork (.leaf 0x17a53194bf7)
      (.leaf 0x22f98ba61bb86cdf3c7ce9f0e7c34eb62bd89b6))) (.fork (.fork (.leaf 0x4af48bd)
      (.leaf 0x726411d)) (.leaf 0x207f54e54fb))) (.fork (.fork (.fork (.leaf 0x7785ddf)
      (.leaf 0x8688ecb)) (.fork (.leaf 0x8164d7f) (.leaf
      (words [0x8235f8c6f31749c0, 0x1ca27278ebe36bcd, 0xca1f227779ca8729, 0x881920628181f2a7,
      0x243381ca06])))) (.fork (.fork (.leaf 0x81249bf)
      (.leaf 0x86ee1ab63ed8ea63318c63b20980035c0c1)) (.leaf 0x6cf5b33)))) (.fork (.fork (.fork
      (.fork (.leaf 0x12964a512924a4128e) (.leaf 0x8151f147751c943144894)) (.fork
      (.leaf 0x21af31bcc47) (.leaf 0x7231c843a94c6a2ff0bb72e98a63))) (.fork (.fork
      (.leaf 0x243f22f489f) (.leaf 0x22ff8bce0688154ebd2c009c0)) (.leaf 0x5eed7a7))) (.fork (.fork
      (.fork (.leaf 0x1653044c0af) (.leaf 0x1b2e6c998ba6270c1829749b326ac987)) (.leaf 0x81dcebf))
      (.fork (.fork (.leaf 0x72d4ae5) (.leaf 0x6de8c7b303891d049c0d7)) (.leaf 0x22e57795dd1)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x306cc17) (.leaf 0x6c819e06280ea03580ae1)) (.fork
      (.leaf 0x1b6931a4c1b) (.leaf
      (words [0xb6266c8ba22287d8, 0x8aec2b88aa527009, 0x124c1b2eb4b002bd, 0xf36a8c7931ccc673,
      0xa266890ee13b44da, 0x61f3e7799b716d4d, 0x86aa07881da06281, 0x2427])))) (.fork (.fork
      (.leaf 0x18ef22bc841) (.leaf 0x1df677b0ead22f88b0)) (.leaf 0x19ed5db574f))) (.fork (.fork
      (.fork (.leaf 0x26bc0eb) (.leaf 0xc4b22f88aa228085a214083c20c8828)) (.leaf 0x631cec7)) (.fork
      (.fork (.leaf 0x161f2b7caad) (.leaf 0x6ce9b2e6ca177e5df175b3b0cc7e31a8c603130c062fa0855))
      (.leaf 0x22eb72a5c95)))) (.fork (.fork (.fork (.fork (.leaf 0x62b58a9)
      (.leaf 0x90ca2f286c8db1)) (.fork (.leaf 0x6784d61)
      (.leaf 0xed136bcd8331f8c7a31c4bad22a88a6))) (.fork (.fork (.leaf 0x17b7) (.leaf 0x8114c4a))
      (.leaf 0x243f63f58df))) (.fork (.fork (.fork (.leaf 0x25247cf) (.leaf 0x63f98fc63e98f8))
      (.leaf 0x5df54fb)) (.fork (.fork (.leaf 0x4e4cc17) (.leaf 0xbfc2ab07f702dc0a3))
      (.leaf 0x22f57cb5f15))))))

/-- A part of `db6_11`. -/
def db6_11_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x21188442108840) (.leaf 0x243f81fe05d))
      (.fork (.leaf 0x5d74bf7) (.leaf
      (words [0xb626b08b822c889b, 0xc462e9cade298c9, 0x1c4c6e3170c4c312, 0x35f8d7635b4c7a3,
      0xec03ad8eac36e8d8, 0xe18b662c0ee13b44, 0x7761cb872898c762, 0xbb81e204477f9dfc, 0x8bba1]))))
      (.fork (.fork (.leaf 0xecd22247f7) (.leaf 0x5dc40b7)) (.leaf 0x1dc9541d4e7))) (.fork (.fork
      (.fork (.leaf 0x1ca07279c9c7269c98) (.leaf 0x2ed87f6)) (.fork (.leaf 0x7c3cd75)
      (.leaf 0x8bf5dde5e6cedd3a84daf3608c71))) (.fork (.fork (.leaf 0x72ac9a5)
      (.leaf 0x6d4ced2314cc1a2fe4ba7)) (.leaf 0x1ca36d95b25)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b34ec9) (.leaf 0x63018b662b18a2300c844)) (.fork (.leaf 0x8114c4d)
      (.leaf 0x99a2658994))) (.fork (.fork (.leaf 0x7cec8bb) (.leaf 0x81d20706dc5b3b))
      (.leaf 0x1f235e95779))) (.fork (.fork (.fork (.leaf 0x13ed04c4099)
      (.leaf 0x20727cd1f3277b5caf3b34ebf31f0c7831b8bb1298c9b3229889e22507ce))
      (.leaf 0x1f213b84eb5)) (.fork (.fork (.leaf 0x6cb4aed) (.leaf 0x36fcc063004a632618846))
      (.leaf 0x81eddfb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2edcbb1)
      (.leaf 0x215084a21007f01f987d3)) (.fork (.leaf 0x6c9cc17) (.leaf 0x17bf))) (.fork (.fork
      (.leaf 0x17af22bc837) (.leaf 0x8be22a87f11f607ce)) (.leaf 0x2067599d63f))) (.fork (.fork
      (.fork (.leaf 0x22f48bca2f08bba2ec)
      (.leaf 0x90ce0727c71df57771cb23ac8d823600d6831c4c5d2bc88b2)) (.leaf 0x174d)) (.fork (.fork
      (.leaf 0x533caa9) (.leaf 0xdbf3028c032c00a62266c8b92168855)) (.leaf 0x81e5cb7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17645d897605d7975c) (.leaf 0x7779dd47728d692bb09ac)) (.fork
      (.leaf 0x5d74d61) (.leaf 0x841))) (.fork (.fork (.leaf 0x58c49b5)
      (.leaf 0x5da97602fb8b022bd4aae2aa4a6324748381fb47cf)) (.leaf 0x1f3363cd8b7))) (.fork (.fork
      (.fork (.leaf 0x1df104c40eb) (.leaf 0xe523940e4e)) (.leaf 0x58554d5)) (.fork (.fork
      (.leaf 0x3efcc03) (.leaf 0x305891d1fdc0c102dc0a3)) (.leaf 0x21b37cbdf05)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x266c995) (.leaf 0xab82ab8aa4)) (.fork (.leaf 0x62c4c07)
      (.leaf 0x5e48ed120947f1))) (.fork (.fork (.leaf 0x1513224c825) (.leaf 0x128e4538895))
      (.leaf 0x585560b))) (.fork (.fork (.fork (.leaf 0x7c7df1d) (.leaf 0xffd)) (.fork
      (.leaf 0x90a4dab) (.leaf 0xda5))) (.fork (.fork (.leaf 0xbe92a94a63)
      (.leaf 0x1b4c5d60ecc36fcc7d3068c0d300caba298c98c20e47d3)) (.leaf 0x207d6df5b43)))) (.fork
      (.fork (.fork (.fork (.leaf 0x53bd4ed) (.leaf 0x81c9f3277c9cb231c48b2)) (.fork
      (.leaf 0x3e94cfd) (.leaf 0x18f062c8ed13ad8eac36bcd7531f4af5248c7f7))) (.fork (.fork
      (.leaf 0x358c9a5) (.leaf 0x6cfdb2f6c8d9f1590162458114ec53694d835b0bb72ab4a5d26ac99720c8830))
      (.leaf 0x6d0d8bb))) (.fork (.fork (.fork (.leaf 0x18b103d40c1)
      (.leaf 0x19fe30349a1260898021307c9)) (.leaf 0x14c73f0cfa9)) (.fork (.fork (.leaf 0x8114b03)
      (.leaf 0xc1a261c9231fc47e61f3c0d5)) (.leaf 0x242f77bdddb))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x31fcc7b) (.leaf 0x6d99a266398da6)) (.fork (.leaf 0x72f4c7d)
      (.leaf 0x90a21bc86a2073815a0488111f2377d5dde7740ec9369cd6b314caec26b0890))) (.fork (.fork
      (.leaf 0x6cec859) (.leaf 0x207a81c20693b00ebe2bf89be)) (.leaf 0x1b675ead75b))) (.fork (.fork
      (.fork (.leaf 0x3b34109) (.leaf 0x207153e94e05370db031c4c1a3018bfc2fd8bf2298c923))
      (.leaf 0x1c893b24ea1)) (.fork (.fork (.leaf 0x17752bd4ab9) (.leaf 0x812d6485919641))
      (.leaf 0x72edca7)))) (.fork (.fork (.fork (.fork (.leaf 0x67b59e9) (.leaf 0x5ee97b05e98ab8))
      (.fork (.leaf 0x7214d65) (.leaf 0x22fc81fa066817a058815204a8110ed136bcd7e3590c7b31c49c0)))
      (.fork (.fork (.leaf 0x265498b) (.leaf 0x7cf4eab2ed8af626cc7e7)) (.leaf 0x680d9ef))) (.fork
      (.fork (.fork (.leaf 0x213c7d9) (.leaf 0x3e8c0a3)) (.leaf 0x18bf540d4c7)) (.fork (.fork
      (.leaf 0x53ecbe3) (.leaf 0x243f8bf5dfd7728d6b2bb09ac)) (.leaf 0x243d7cfdf1f))))))

/-- A part of `db6_11`. -/
def db6_11_72 : Bank ℕ :=
  .fork db6_11_70 db6_11_71

/-- A part of `db6_11`. -/
def db6_11_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fb07e6) (.leaf 0x22f381d6055)) (.fork
      (.leaf 0x165d3174bef) (.leaf
      (words [0xb1298c8391f9c0a3, 0x8c4d3018bf82f9cb, 0x5d8d6c3588c6a319, 0x63b34dbb3600d7e3,
      0x8111df6597162])))) (.fork (.fork (.leaf 0xdb922e47e7) (.leaf 0x53f40a3))
      (.leaf 0x1ca1547d4e3))) (.fork (.fork (.fork (.leaf 0x1b6a6da1b666d91b62)
      (.leaf 0x8be22ee8b90ed3)) (.fork (.leaf 0x1de336acd6b) (.leaf
      (words [0xbc24748b022b87c8, 0x4c6b2bb0ae227009, 0x2f1cae7290ea131c, 0x28135f2a7c89dea7,
      0x1ab81ca06e819206, 0x2])))) (.fork (.fork (.leaf 0x26a499f) (.leaf 0x3aac9b321687e6))
      (.leaf 0x6c9db21)))) (.fork (.fork (.fork (.fork (.leaf 0x3ab4ea9)
      (.leaf 0x163a58c16265870bf1)) (.fork (.leaf 0x7c8cc6b) (.leaf 0xecd31a8c603130c4a3018bb7)))
      (.fork (.fork (.leaf 0x77dc8bf) (.leaf 0x3190c1b2bd49b31fc07ce)) (.leaf 0x1de75e95767)))
      (.fork (.fork (.fork (.leaf 0x1299046c091) (.leaf 0x81c4ecd3afcc712edca6326cc8bb21687ce))
      (.leaf 0x77ccead)) (.fork (.fork (.leaf 0x67dcaf7)
      (.leaf 0x18b05da94fa53c0ebe35fcbf02edcb002b88ae02aa49ab261c7ec)) (.leaf 0x8175ddd))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2bacae9) (.leaf 0x5de963a53e89c1)) (.fork
      (.leaf 0x1a1f3184c0f) (.leaf 0x14f5))) (.fork (.fork (.leaf 0x5dc483b)
      (.leaf 0x115c4520d072a18946)) (.leaf 0x1ddb5975627))) (.fork (.fork (.fork (.leaf 0x81f6079)
      (.leaf 0xec22c089c226f89bc)) (.leaf 0x546cedb)) (.fork (.fork (.leaf 0x4a1ca8f) (.leaf
      (words [0xa5298c8541f600d5, 0xc15300cbfd2af4a, 0x2f939849611183f6, 0xe5d6161853e94d85,
      0xb546d29b1c62f189, 0xc9b7c6dc5b686d79, 0x7cb5cb472]))) (.leaf 0x8115c8d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x598565d) (.leaf 0x63698d06318980)) (.fork (.leaf 0x5894d65)
      (.leaf 0x36bcdab22a87f7))) (.fork (.fork (.leaf 0x54049c3)
      (.leaf 0x1c986cbcc182edca5c26cc923)) (.leaf 0x1f07631d8b3))) (.fork (.fork (.fork
      (.leaf 0x1c8f044c0df) (.leaf 0x98e263098a)) (.leaf 0x22e94aa5297)) (.fork (.fork
      (.leaf 0x3a8cbb7) (.leaf 0xc7e31e0c1a3060c0e22a87f71f987c803540c1)) (.leaf 0x81ddf3d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8bb) (.leaf 0x4f5129445510143150893))
      (.fork (.leaf 0x6274c01) (.leaf 0x773db3a634d8bc544d50053f14fa3600d7e26b07d8))) (.fork (.fork
      (.leaf 0x14cb212c823) (.leaf 0x7c6411b)) (.leaf 0x5db5627))) (.fork (.fork (.fork
      (.leaf 0x77fddfd) (.leaf 0xa95)) (.fork (.leaf 0x207736fcd7f) (.leaf 0xdaa31c08aa))) (.fork
      (.fork (.leaf 0x81dc9bf) (.leaf 0x1b3a6c70c03297484b2110842)) (.leaf 0x20536d4db3f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x14c653114c253014be) (.leaf 0x8169f1a7769c9a318489a)) (.fork
      (.leaf 0x243f31fcc5d) (.leaf 0x90cdf2d7c54d76))) (.fork (.fork (.leaf 0x2fec923) (.leaf
      (words [0xec26cc9a122f07e7, 0x4c183008bb72e98a, 0x298ee13aacd7f35d, 0x46ce99e667918b06,
      0xcba7279c947229c8, 0x868a0668121]))) (.leaf 0x6c958a5))) (.fork (.fork (.fork
      (.leaf 0x1787041c0b7) (.leaf 0x207281b8ebf3190bb62c00afc26f098c21347ce)) (.leaf 0x90a4ee1))
      (.fork (.fork (.leaf 0x2bf4af3) (.leaf
      (words [0x5a215083c1f9c0c1, 0x8bc22a889c22308, 0x9889822600952252, 0x82e98ae92b8caa22,
      0xc543058c063008be, 0xccd6c31e8c5e3170, 0x3e88e523920daa35, 0xc44d892884520fd2,
      0x153853694d853394, 0xec17a65e49744581, 0x267818c262e98b05, 0x6177d9b3a6c71a0, 0x2])))
      (.leaf 0x22ff77e5dcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3184c5d)
      (.leaf 0x6d01a006300ec03600afd)) (.fork (.leaf 0x7264c61)
      (.leaf 0x1b536cf18ba3b44ec23b00ebe360cc1b2a947d8))) (.fork (.fork (.leaf 0x1a27229c84d)
      (.leaf 0x909e2ff8bce07a81c20557761dc43b34ec03ab0d7f2c00afe27009be)) (.leaf 0x1b2d5dbd759)))
      (.fork (.fork (.fork (.leaf 0x315c113) (.leaf 0x20713b34ebf36fcdb031c47ec))
      (.leaf 0x6c9cead)) (.fork (.fork (.leaf 0x5d3cabd) (.leaf 0x1f2b35c8bb72e98a63))
      (.leaf 0x243572cdc9f)))) (.fork (.fork (.fork (.fork (.leaf 0x63558d3)
      (.leaf 0x31f0c7231a0bb1)) (.fork (.leaf 0x6cc4d75)
      (.leaf 0x90aa4288bfa2fc86fa1bc8689cbc7278ed13b24ea1369cd5f2b889a2))) (.fork (.fork
      (.leaf 0x18b126d4987) (.leaf 0xeab35acbb629889b3)) (.leaf 0x679d9e3))) (.fork (.fork (.fork
      (.leaf 0x22ac7cf) (.leaf 0x7759dd47741dce)) (.leaf 0x18ad53b54c5)) (.fork (.fork
      (.leaf 0x5374be5) (.leaf 0xbe82eb4aac24747f71f200a3)) (.leaf 0x24277cadf21))))))

/-- A part of `db6_11`. -/
def db6_11_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x216c857) (.leaf 0x8bbe1af)) (.fork
      (.leaf 0x5decbf9) (.leaf 0xc7e2fa0bb72bb07f71f200a3))) (.fork (.fork (.leaf 0x439c829)
      (.leaf 0x6824109)) (.leaf 0x1f2d54c54f3))) (.fork (.fork (.fork (.leaf 0x72f5cb9)
      (.leaf 0xebe35f8afe26f80fd)) (.fork (.leaf 0x1f3936e4d73) (.leaf 0x17875920ec8))) (.fork
      (.fork (.leaf 0x77b49ad) (.leaf
      (words [0x9c29f89a022f4843, 0x8cfa305cc072b80a, 0x470d183448d0833f, 0xb4a7115c3ad8dbf3,
      0x21b]))) (.leaf 0x1dc96d25b2b)))) (.fork (.fork (.fork (.fork (.leaf 0x4055013)
      (.leaf 0x6d09b386cb9b24305485a)) (.fork (.leaf 0x81acc69)
      (.leaf 0x176e5db162653c14e63ab0d6c2fe89c026f09a2267891d))) (.fork (.fork
      (.leaf 0x21ab22ac889) (.leaf 0xd6a3060bb72b889b326840d5)) (.leaf 0x20715ec577f))) (.fork
      (.fork (.fork (.leaf 0x1513044c0a5) (.leaf 0x20713aacd7635a4bb0298c9b321687ce))
      (.leaf 0x204d3b24ec3)) (.fork (.fork (.leaf 0x2bfcae1) (.leaf
      (words [0x6326ac83c20e40c1, 0x8d7c3018c012ff0a, 0x3794ce531cebe35f, 0xa54094fc53e94e05,
      0x176]))) (.leaf 0x21ab77a5dcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bfb)
      (.leaf 0x53614ce5310aa5)) (.fork (.leaf 0x6d04c1b) (.leaf 0x16485420ee13b408a020ec7f7)))
      (.fork (.fork (.leaf 0x629c847) (.leaf 0x3910d042a10944)) (.leaf 0x18bb5df5743))) (.fork
      (.fork (.fork (.leaf 0x20cc0af) (.leaf
      (words [0x4320a082204c4107, 0xbf229749a426888, 0x1a0c483068c102ff, 0x3600d6831c4c6a3,
      0x63a54014fa3aa8db, 0x177e5de964058f9, 0x81c604477618a85e, 0x207f]))) (.leaf 0x5e0cec3))
      (.fork (.fork (.leaf 0x15032c0caa5) (.leaf
      (words [0xa5298c9b5260c7d8, 0x8eac35d8bb12b78a, 0xdd974453614c43ad, 0x67c18f962d18b05,
      0xca26dedb386cd9b3, 0x20627cf9f3c7cd9]))) (.leaf 0x21ab728dc89)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5e25787) (.leaf 0x816a0508118d7d2bf09bc)) (.fork (.leaf 0x6274d65)
      (.leaf 0x88b))) (.fork (.fork (.leaf 0x5d8c9a5) (.leaf 0x2b90ae02b789a4))
      (.leaf 0x206b63ad8bf))) (.fork (.fork (.fork (.leaf 0x205904740fd) (.leaf 0x161a5861614))
      (.leaf 0x5d6d4db)) (.fork (.fork (.leaf 0x45b4c6f) (.leaf 0xbb11fdc0c102dc0a3))
      (.leaf 0x22eb7ca5f0f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd)
      (.leaf 0x5d21608532098f)) (.fork (.leaf 0x18df3184c05)
      (.leaf 0x90ce0728179f327c79de131c4c5d22c889e))) (.fork (.fork (.leaf 0x161b216c82f)
      (.leaf 0x1b3462d0eb435d0af5)) (.leaf 0x1b23588d619))) (.fork (.fork (.fork (.leaf 0x7cf5f39)
      (.leaf 0xe9)) (.fork (.leaf 0x40a4e41) (.leaf 0x31c48aa))) (.fork (.fork (.leaf 0x31fca63)
      (.leaf 0xbfc2fa0bb62eb0923)) (.leaf 0x7765c9d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x152a54a15265491522) (.leaf 0x226889022187e71f487c8)) (.fork (.leaf 0x12af36bcd0f)
      (.leaf 0x20707c89de23b44daf31c47f7))) (.fork (.fork (.leaf 0x40dc93d)
      (.leaf 0x1b3a6c99b1c35a8c182edc9b3)) (.leaf 0x62ed8a3))) (.fork (.fork (.fork
      (.leaf 0x19eb03ac0cd) (.leaf 0x81c578254d153036c0c712ff49c3)) (.leaf 0x4efd13f)) (.fork
      (.fork (.leaf 0x2431) (.leaf 0x17b8247413904940d503040a3)) (.leaf 0x77cdde3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35b4d6b) (.leaf 0x35f0d7235a0d5e2e9c7e6)) (.fork
      (.leaf 0x7784c5f) (.leaf
      (words [0xbe22e089e225084a, 0xae22a94a5c26a48, 0xfb4bb12bd8af52bb, 0x331f8c71316cc0b2,
      0xec23af8ea136c8d8, 0xc18ee5db167a5360, 0x6cd9b2c689d9e863, 0x707c89de272d1b38,
      0x21b281da0])))) (.fork (.fork (.leaf 0x1b6b22ac857) (.leaf 0x1df93aa0c6f2edc9b31fc07ce))
      (.leaf 0x5e0d765))) (.fork (.fork (.fork (.leaf 0x101b046c07b) (.leaf
      (words [0x4e211083820d8832, 0xc98322e08b121608, 0x98c9c0268499b262, 0x82edcaf32b7cab82,
      0xc713054c062fe8bf, 0x6d7505d18ebf3580, 0x5de17705db975e5d, 0x63958c05ee577c,
      0x81c5cb86d01a]))) (.leaf 0x728cea5)) (.fork (.fork (.leaf 0x5eecab9) (.leaf
      (words [0x6326ac85a2118844, 0xcb002bf0ade2ae4a, 0x5fcc1a305cbe62ed, 0xc5df56413aa0daa3,
      0x43681698f862b98a, 0x90fe]))) (.leaf 0x7c65de1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a2a68a1a266891a22) (.leaf 0x72d9cac7288ea3)) (.fork (.leaf 0x1ca33694d65)
      (.leaf 0x8bf207a819e04b7781dde7278ed13a84daf357cc7a31c48aa))) (.fork (.fork
      (.leaf 0x1b21269499b) (.leaf 0x81e206e81914e65370ec23b00be82f88aa9298c9b3))
      (.leaf 0x1f3b68e59f1))) (.fork (.fork (.fork (.leaf 0x3064859) (.leaf 0x456411b))
      (.leaf 0x19f353cd4cb)) (.fork (.fork (.leaf 0x15253194be3)
      (.leaf 0x243f86f207d818205e81620548149cba72e1c9a36ecae5)) (.leaf 0x7ce5f2f))))))

/-- A part of `db6_11`. -/
def db6_11_75 : Bank ℕ :=
  .fork db6_11_73 db6_11_74

/-- A part of `db6_11`. -/
def db6_11_76 : Bank ℕ :=
  .fork db6_11_72 db6_11_75

/-- A part of `db6_11`. -/
def db6_11_77 : Bank ℕ :=
  .fork db6_11_69 db6_11_76

/-- A part of `db6_11`. -/
def db6_11_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b80ac) (.leaf 0x21a981a604b)) (.fork
      (.leaf 0x153b31fcbe9) (.leaf
      (words [0x1d21107e71f200a3, 0x4be32eb4a63261c9, 0x3196675970dbb2fc, 0xa7211b5c68718f96,
      0xdfa7729ca87289c8, 0x21af8129])))) (.fork (.fork (.leaf 0x31fc8bd) (.leaf 0x4a6411b))
      (.leaf 0x1b3953e54d7))) (.fork (.fork (.fork (.leaf 0x6cb5b2b)
      (.leaf 0x7cf1f327ca0eb52bd89b6)) (.fork (.leaf 0x1cbb36fcd65)
      (.leaf 0x21be86f21a281f204b3b24ebf2c009c0))) (.fork (.fork (.leaf 0x1b3126cc99b)
      (.leaf 0x1653)) (.leaf 0x207b68fda03)))) (.fork (.fork (.fork (.fork (.leaf 0x36a8da83698da4)
      (.leaf 0x44f913444a9120)) (.fork (.leaf 0x77dcc7f)
      (.leaf 0x20727760ed13b34ec136bcd8331c48941fdc7ed))) (.fork (.fork (.leaf 0x726489f)
      (.leaf 0x77e5b266298ea931a49ac)) (.leaf 0x1cb35ecd763))) (.fork (.fork (.fork
      (.leaf 0x112b03ac087) (.leaf
      (words [0xe0298c9b626c89a2, 0x4c1a2ff0bf22e9ca, 0x6c0d8035f0d7631c, 0x162e94fa5370ea03,
      0x207]))) (.leaf 0x1dc53b24ea9)) (.fork (.fork (.leaf 0x62dcaf7) (.leaf 0x175958694da))
      (.leaf 0x7cbddef))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2aa0aa62a90aa2)
      (.leaf 0x5d7161c53709a3)) (.fork (.leaf 0x18ff31ecc07)
      (.leaf 0x90a22e88114c683174ba7297089321680a3))) (.fork (.fork (.leaf 0x1665229482d)
      (.leaf 0x49f9260)) (.leaf 0x58c561f))) (.fork (.fork (.fork (.leaf 0x817e05b)
      (.leaf 0x8164ee0)) (.fork (.leaf 0x13b53ad4e5b) (.leaf 0x0))) (.fork (.fork (.leaf 0x3b0cb01)
      (.leaf 0x164258e162e5890bef)) (.leaf 0x7c5dc97)))) (.fork (.fork (.fork (.fork
      (.leaf 0x584560f) (.leaf 0xedc3b48ec8)) (.fork (.leaf 0x5374d63)
      (.leaf 0x7c88ec036c4d7231c48b822c08a422707f7))) (.fork (.fork (.leaf 0x4fdc95f) (.leaf
      (words [0xb322988a022207f1, 0xbb72c00af627009, 0x198c603128c062fa, 0xb3600d7e35d8c7e3,
      0x53a5470ecd3afcda, 0x917865ddd67a5971, 0x7721ca672217aa5e, 0x627cfdf1e7c61de6, 0x81aa0])))
      (.leaf 0x62cd8a9))) (.fork (.fork (.fork (.leaf 0x1b2b03ac0d7) (.leaf 0x3008bad297091c))
      (.leaf 0x21b345bd145)) (.fork (.fork (.leaf 0x35b4bad)
      (.leaf 0x19e63060c162fe8be52ab09b5262885a20f07e71f240a3)) (.leaf 0x77dddf5)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x227489b) (.leaf 0x8be62ef)) (.fork
      (.leaf 0x1797314cbfd) (.leaf
      (words [0x5d21088261f9c7d2, 0x4be82bb4ae22aa4a, 0x588c613124c02300, 0x73600d7e35d8d6c3,
      0xeb63ab0ea236bcda, 0x99788592151a3b84, 0x6d49a1d62e18b062, 0x5a7c89dc87289c9a,
      0x242a8bf21bc868a0])))) (.fork (.fork (.leaf 0x4a3488b) (.leaf 0x6d4c0d7))
      (.leaf 0x207354c54fb))) (.fork (.fork (.fork (.leaf 0x7775ddb) (.leaf 0x5d48abb)) (.fork
      (.leaf 0x8154d81) (.leaf
      (words [0xbc24748aa22987c8, 0xc062bb0ae22b809, 0x5d4d6b357cc66318, 0x95e9179b3a84da43,
      0xc8c7229c8672117b, 0xa9dea77a1dde7729, 0x8bfe2f386ee1ab7c, 0x90f6435])))) (.fork (.fork
      (.leaf 0x7cb49b3) (.leaf
      (words [0x9d211884321007d9, 0x8ec62e9caf229748, 0xcc1b2a6c819f0629, 0xd8115c967249b3a6,
      0x205]))) (.leaf 0x1dff6de5b27)))) (.fork (.fork (.fork (.fork (.leaf 0x122848992244889220)
      (.leaf 0x8129f0a7729c8a312488a)) (.fork (.leaf 0x21a331a4c49) (.leaf
      (words [0xa5298c9b5260c7d8, 0x8eac35d8bb12b78a, 0x2c177653614c43ad, 0x66cc19f063e58b46,
      0xf367289b7b6ce1b3, 0x8189f3e7cf1])))) (.fork (.fork (.leaf 0x242b229c8a1)
      (.leaf 0x24288bfa1be86f1f287c85f0a3b74eb636ecd752bd89b3)) (.leaf 0x22ff5eed797))) (.fork
      (.fork (.fork (.leaf 0x163503d40af) (.leaf
      (words [0xa826908541fc47d9, 0x8af52b88abc26f89, 0x5cbe62f90ba72bf, 0x63ab0ea23600d693,
      0xb1e590163a3b00eb, 0x6cf1]))) (.leaf 0x81a4ec3)) (.fork (.fork (.leaf 0x728cae1) (.leaf
      (words [0x712bd8ae2248c8b2, 0x1c9e36bcd733584c, 0xc81f1e7721dc672d, 0xe86ce0728165f2c7,
      0x22e]))) (.leaf 0x21bb77eddc9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x305cc15)
      (.leaf 0x5d497485cf8abb)) (.fork (.leaf 0x1b613174c1b)
      (.leaf 0x21b586a606977d1df236bcda735fcc673124bad22a888a))) (.fork (.fork
      (.leaf 0x18d3224c843) (.leaf 0xdae31b88ae)) (.leaf 0x19e15d95751))) (.fork (.fork (.fork
      (.leaf 0x2554091) (.leaf
      (words [0x713120ba72bc88b2, 0x4ea936ecdab3600c, 0x761dcf72c9c923b3, 0xf81ca0567c71ddc7,
      0x207]))) (.leaf 0x62ecebf)) (.fork (.fork (.leaf 0x54fcaa9)
      (.leaf 0x72f1cb872c9cae677d8a4628989c2b88ae02b789a2268098b)) (.leaf 0x726dc91)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5efd7bb) (.leaf 0x90ba2ee86b8daf)) (.fork (.leaf 0x639cda7)
      (.leaf 0x90a21ab77a5dde369cd6b2bb09ac))) (.fork (.fork (.leaf 0x178f)
      (.leaf 0x243f72f5c9d3aacd6b3060bb72ba4ae52aa49b3)) (.leaf 0x21ab63a58cb))) (.fork (.fork
      (.fork (.leaf 0x4bc125) (.leaf 0x63598d463498d0)) (.leaf 0x5ded4fb)) (.fork (.fork
      (.leaf 0x4adcc79) (.leaf 0x2ab091d20f07d802dc0a3)) (.leaf 0x22f57ccdf0f))))))

/-- A part of `db6_11`. -/
def db6_11_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20f083a20e0836) (.leaf 0x243381d605f))
      (.fork (.leaf 0x17533064bf9) (.leaf
      (words [0xc026f89ac22c889b, 0x4c712c00afe2bb09, 0xaacdba36bcd7f35a, 0x33b44ec93b08ec03,
      0xdfe77f1dd76dc18c, 0xfa1bc818a0557c15, 0x90aa4288bf22ee86, 0x2432])))) (.fork (.fork
      (.leaf 0x3a7c7f1) (.leaf 0x5d7c0b7)) (.leaf 0x540d4e7))) (.fork (.fork (.fork
      (.leaf 0x1c967251c927241c8e) (.leaf 0x24887ce)) (.fork (.leaf 0x7c14d75)
      (.leaf 0x8bf1dde3b44daf31c48aa))) (.fork (.fork (.leaf 0x72649a5) (.leaf 0x6cec9b3))
      (.leaf 0x1c9d6d75b21)))) (.fork (.fork (.fork (.fork (.leaf 0x3b0cec1)
      (.leaf 0x63018b662b18a23004844)) (.fork (.leaf 0x7cf4c7f) (.leaf 0x5d94ae1))) (.fork (.fork
      (.leaf 0x7cac8ab) (.leaf 0x9b31fc07ce)) (.leaf 0x1f275e95771))) (.fork (.fork (.fork
      (.leaf 0x13cf044c099) (.leaf 0x7cf9f347ca8eb6)) (.leaf 0x1f193b74eb3)) (.fork (.fork
      (.leaf 0x6c74ae1) (.leaf 0x17805df4d7f26ac0c1)) (.leaf 0x81cdded))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2c0caff) (.leaf 0x5ee167854e0db8)) (.fork (.leaf 0x6c94c19)
      (.leaf 0x174f))) (.fork (.fork (.leaf 0x179f227c83b) (.leaf 0x7c81f167c30d73))
      (.leaf 0x204b5935641))) (.fork (.fork (.fork (.leaf 0x22ea8ba22e68b922e2)
      (.leaf 0x207f81c5f353b34ebf36c0c7122c0131)) (.leaf 0x5924ec9)) (.fork (.fork
      (.leaf 0x2af4aa9) (.leaf 0x6ce19f862e0af6)) (.leaf 0x81adcab)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5d4574f) (.leaf 0x7279c947228d612b889a2)) (.fork (.leaf 0x59ecdbb) (.leaf 0x7f0)))
      (.fork (.fork (.leaf 0x589c9ab) (.leaf
      (words [0xa0216884320c87cf, 0xcae02ac8aad298c9, 0x128c183018be82ed, 0xb3600d7e35d8d623,
      0x6145818ecd3af8da, 0x1dcc7719b285d49]))) (.leaf 0x1f1f637d8b7))) (.fork (.fork (.fork
      (.leaf 0x1dd9046c0eb) (.leaf 0xd6c35a8d68)) (.leaf 0x22e94fa53d5)) (.fork (.fork
      (.leaf 0x31ccbb7) (.leaf 0x68198c65e197435418c16300caac24747f7035c0c1))
      (.leaf 0x21a97cadf0b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x264098e263098a)
      (.leaf 0x20e082e20907c9)) (.fork (.leaf 0x62c4c01) (.leaf
      (words [0x4620a07d81f3c0a3, 0xc8ba22c889421688, 0x14cc022e9cade248, 0x25370ee13b24daa3,
      0x50053e94f653b14e, 0x21dc87289c845975, 0x818a0447c])))) (.fork (.fork (.leaf 0x53ec825)
      (.leaf 0x1248442084f)) (.leaf 0x18b958dd605))) (.fork (.fork (.fork
      (.leaf 0x1f207c79f1c7c69f18) (.leaf 0x13cf)) (.fork (.leaf 0x8ba4dab) (.leaf 0xed1))) (.fork
      (.fork (.leaf 0x29eca5d) (.leaf
      (words [0x5420f07f01f4c139, 0x88b2227085921588, 0xf88a6326508bc22e, 0xa3054c0a3018be82,
      0xdb831e4c5e3150c4, 0xe1b5a5d6cecc36e8, 0x90fdb7a6d]))) (.leaf 0x20736dc5b3b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x53ad4e9) (.leaf 0x81c1f3077c1cb031bc8b0)) (.fork
      (.leaf 0x3af4d7d) (.leaf 0x3b34dae31c08a01fdc7ed))) (.fork (.fork (.leaf 0x3134923)
      (.leaf 0x868cdbf)) (.leaf 0x6ced8c3))) (.fork (.fork (.fork (.leaf 0x189f037c0c1)
      (.leaf 0x81c49b3266c7ce)) (.leaf 0x4ae5037)) (.fork (.fork (.leaf 0x7cecaf5) (.leaf
      (words [0x86215c7e71f487c8, 0x48a0227088a22248, 0xe98a8825208b922c, 0x63018bfc2fa0bb72,
      0xc533130c4a3068c1, 0x9cd7335acc7231a8, 0x3948e4838f8daf36, 0xa03b84ed13b24e5c,
      0x91164010fa63e88f, 0xf113664d89360495, 0xc8baa1bc544d4d74, 0x90aa2f])))
      (.leaf 0x243377bddd9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f8c7c31e8c78)
      (.leaf 0x6d69a1a6368eda)) (.fork (.leaf 0x72d4c73) (.leaf 0x3b84ed1360cc7231247f7))) (.fork
      (.fork (.leaf 0x6cd4857) (.leaf
      (words [0xf62aa49b626ac8a8, 0xdab35f8d6a3194a, 0x3e8eaa3aa4ea23a8, 0x45da962a54014fc5,
      0x4c811a0447c31dc, 0x21bb81c2]))) (.leaf 0x1b415e0575b))) (.fork (.fork (.fork
      (.leaf 0x392c087) (.leaf 0x7c79f147c28d762bd89b6)) (.leaf 0x3afcea1)) (.fork (.fork
      (.leaf 0x17672bb4ab9) (.leaf 0x5df4ebf3018bad26ac0c0)) (.leaf 0x72e5ca3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x67859df) (.leaf 0x54f953454a8aa8)) (.fork (.leaf 0x7214d5f) (.leaf
      (words [0xf82e98af226a89a0, 0x565c3a84d5f3120b, 0x779ddc72a1c9e5ee, 0x57cc9f287c41de87,
      0x2ff8bce05e8151f3, 0x90f6])))) (.fork (.fork (.leaf 0x639c983)
      (.leaf 0x728179c59714e13594c60228011b)) (.leaf 0x67c59ed))) (.fork (.fork (.fork
      (.leaf 0xab720dc7d3) (.leaf 0x90aa428909a424)) (.leaf 0x18b753dd4c7)) (.fork (.fork
      (.leaf 0x53c4be5) (.leaf 0x7ca176758c0bfb2edcba6298c0a3)) (.leaf 0x243f7cf5f19))))))

/-- A part of `db6_11`. -/
def db6_11_80 : Bank ℕ :=
  .fork db6_11_78 db6_11_79

/-- A part of `db6_11`. -/
def db6_11_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f387c8) (.leaf 0x22e981a6057)) (.fork
      (.leaf 0x5904bf1) (.leaf 0x2fa0bb72eb4a6324747f71f200a3))) (.fork (.fork (.leaf 0xda522947e7)
      (.leaf 0x539c0a3)) (.leaf 0x1c8954254e1))) (.fork (.fork (.fork (.leaf 0x6d55b53)
      (.leaf 0x86da1ac8688ecb)) (.fork (.leaf 0x1de3369cd69) (.leaf 0x8bcddf37741dce))) (.fork
      (.fork (.leaf 0x6d9c997) (.leaf 0xeab30649b3)) (.leaf 0x6cadb1d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a94ea1) (.leaf 0x58f163258a161e2fbc82c)) (.fork (.leaf 0x7c7cc61)
      (.leaf 0xc7e31a8c603130c1a3018bfc))) (.fork (.fork (.leaf 0x779c8a7)
      (.leaf 0x67b4c643120c1b302c9b31fc07ce)) (.leaf 0x5e0d76f))) (.fork (.fork (.fork
      (.leaf 0x126b03ac091) (.leaf 0x1df1)) (.leaf 0x77a4ead)) (.fork (.fork (.leaf 0x679caeb)
      (.leaf 0x6cc1a0067c19e667898b862c0c0a3010b002bd0ae2297484e)) (.leaf 0x815ddcf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2b94adf) (.leaf 0x5e016405400ec036009bd)) (.fork
      (.leaf 0x1a0d3134c0d) (.leaf 0x1513))) (.fork (.fork (.leaf 0x5d9c83d)
      (.leaf 0xc603130bad2988922)) (.leaf 0x58ed629))) (.fork (.fork (.fork (.leaf 0x81d6071)
      (.leaf 0x204a7735c8a3600d623120bb0247088a)) (.leaf 0x53ecec3)) (.fork (.fork
      (.leaf 0x451ca85) (.leaf 0x1b7a3b30dbf3028c03298c99b2168854)) (.leaf 0x7ce5cb7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1642590163e58f163a) (.leaf 0x59816565930ab2)) (.fork
      (.leaf 0x54fcdbf) (.leaf 0xed1360c7f7))) (.fork (.fork (.leaf 0x53e49b7)
      (.leaf 0x6ce9b266c70ea93060bb726cc7ed)) (.leaf 0x63058b1))) (.fork (.fork (.fork
      (.leaf 0x3d40e1) (.leaf 0x8942248890)) (.leaf 0x21b34ad5285)) (.fork (.fork (.leaf 0x2ff4bb7)
      (.leaf 0x306caac263491c041c0d503040a3)) (.leaf 0x81bdf2f)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x22ec8b9) (.leaf 0x4ed127444d0ff4)) (.fork (.leaf 0x17bd31f4bfd)
      (.leaf 0x17923b44c542f94bb1))) (.fork (.fork (.leaf 0x20e4825) (.leaf 0x77dc139))
      (.leaf 0x5d2d60b))) (.fork (.fork (.fork (.leaf 0x77eddf9) (.leaf 0x98)) (.fork
      (.leaf 0x207136c4d7f) (.leaf 0x3b84dbf31c4bad))) (.fork (.fork (.leaf 0x81ac9c3)
      (.leaf 0x6ce9b346c70ed2316cc533028c0329748442108107)) (.leaf 0x1f3b6dedb35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f553d3) (.leaf 0x8171f1c7771c9c317489c)) (.fork (.leaf 0x2427319cc5d)
      (.leaf 0x1dfc77a9de83ab0c732bb09ac))) (.fork (.fork (.leaf 0x24ec91d)
      (.leaf 0xdab3124bb72eb491c)) (.leaf 0x681d8c7))) (.fork (.fork (.fork (.leaf 0x177103d40b7)
      (.leaf 0x207126cc99b210c7ce)) (.leaf 0x8ba4ed7)) (.fork (.fork (.leaf 0x7794ae9) (.leaf
      (words [0x7e29e889521040c1, 0x4a9c2a60a922a20a, 0xb44e523920d732bd, 0x43f48fa63e88fa03,
      0x3944d993624d80fd, 0x11604544d4d75311, 0x634d8ca628989d5d, 0x63f18f263a18de])))
      (.leaf 0x22f577cddd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3174c5b)
      (.leaf 0x6cd19f462d0eb435d0af5)) (.fork (.leaf 0x7254c55) (.leaf
      (words [0x6322e88aa225088a, 0xcc673124bad2b78a, 0x6fcdaf3608c7931c, 0xc3b24ec23b00ebc3,
      0xf3e5e0177a5d8975, 0x90d242886f9])))) (.fork (.fork (.leaf 0x67f484b)
      (.leaf 0x243d86fa05e8155f3f7cf1cbc7278dbb31e4c5b22f089e)) (.leaf 0x1b215d9575b))) (.fork
      (.fork (.fork (.leaf 0x301c0c3) (.leaf 0x19fb)) (.leaf 0x6c74ea5)) (.fork (.fork
      (.leaf 0x16432c04ab1) (.leaf 0x63a8c7b31c4c071fc47cf)) (.leaf 0x242772adca1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x63258c7) (.leaf 0x22e08ae22907f71f487c8)) (.fork (.leaf 0x6c74d65)
      (.leaf
      (words [0xa62b88a5d26508ba, 0x8d6c3588c793058b, 0xb0cdaf369cd8335d, 0xa6298ee13b44ec93,
      0xdc47279b786ce18a, 0xf21a281ea0787779, 0x90aa2fe8bf21be86])))) (.fork (.fork
      (.leaf 0x18b126d4981) (.leaf 0x243d7ce9f387cd9f1f)) (.leaf 0x6ce59f1))) (.fork (.fork (.fork
      (.leaf 0x267c7c9) (.leaf 0x6da9b686d99b64)) (.leaf 0x18a153754c7)) (.fork (.fork
      (.leaf 0x14cb302cbe3) (.leaf 0x2dc0a3)) (.leaf 0x22fd7cf5f17))))))

/-- A part of `db6_11`. -/
def db6_11_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x215c855) (.leaf 0x81fe06b)) (.fork
      (.leaf 0x5ddcbfb) (.leaf 0x90a21ab72a5c9e369cd612b889a2))) (.fork (.fork (.leaf 0x3f64859)
      (.leaf 0x62f40c1)) (.leaf 0x1f1b546d4f3))) (.fork (.fork (.fork (.leaf 0x72d5caf)
      (.leaf 0xea03580ae026800df)) (.fork (.leaf 0x1f2d36c4d73) (.leaf
      (words [0x5426f091d22407c8, 0x4da435d4d5f3194c, 0x2d9c9e72297933a8, 0x877f1df27741cba7,
      0x668141f1c7c41f0, 0x8bf62f58b96])))) (.fork (.fork (.leaf 0x77649ab)
      (.leaf 0x68718fb3b34dbf305cc0b2ff0bf6298c8bc1fb47d9)) (.leaf 0x6d0db27)))) (.fork (.fork
      (.fork (.fork (.leaf 0xfda3f60fd63f50fd2) (.leaf 0x19fa67c19e66770c0f)) (.fork
      (.leaf 0x818cc67) (.leaf 0x163053c09b7))) (.fork (.fork (.leaf 0x81dc8bf)
      (.leaf 0xc172edc9b322287f01f980d5)) (.leaf 0x20675e9d77f))) (.fork (.fork (.fork
      (.leaf 0x14fd03f40a3) (.leaf 0x77f567a59e162d)) (.leaf 0x20453b34ebf)) (.fork (.fork
      (.leaf 0x1b63) (.leaf 0x1b24357cae52b809a0)) (.leaf 0x21ab77addc9))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2fe4bf7) (.leaf 0x3f58fcc3f08e3c33f0a7d)) (.fork (.leaf 0x6cecc17)
      (.leaf 0xbb729887f7))) (.fork (.fork (.leaf 0x6274843) (.leaf 0x20768188ec1))
      (.leaf 0x18a15d85743))) (.fork (.fork (.fork (.leaf 0x90d6433)
      (.leaf 0x81fe0715d9975c3afcdbf36c0c7131a0c482ff0bb0270c9a422e88282088131)) (.leaf 0x5decebd))
      (.fork (.fork (.leaf 0x14f52bd4aa5) (.leaf 0x1b386cd99f33ad8d762bd8af5)) (.leaf 0x7285c85))))
      (.fork (.fork (.fork (.fork (.leaf 0x5e0577d) (.leaf 0x7c71f127c20d752bd09b4)) (.fork
      (.leaf 0x5e94da5) (.leaf 0xc7d))) (.fork (.fork (.leaf 0x5d64999)
      (.leaf 0x1f267c859e63b84eb635d8c1829749b4)) (.leaf 0x205963858bf))) (.fork (.fork (.fork
      (.leaf 0x1f3704e40f5) (.leaf 0x548151e547151a)) (.leaf 0x591d507)) (.fork (.fork
      (.leaf 0x4524c49) (.leaf 0x14d63060a5d21188441fdc7d91f200d7)) (.leaf 0x21bb7cfdf0d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d49b3) (.leaf 0x5cf95fe52f8985)) (.fork
      (.leaf 0x18d13144c01) (.leaf 0x1b426cf9b3a5e0977e35f40a3))) (.fork (.fork (.leaf 0x20dc82d)
      (.leaf 0x6cb99ee62b8ae9)) (.leaf 0x19fd58f560b))) (.fork (.fork (.fork (.leaf 0x7cd5f33)
      (.leaf 0x1f13)) (.fork (.leaf 0x397ce41) (.leaf 0x17a5))) (.fork (.fork (.leaf 0x2c04a63)
      (.leaf 0x59ec13b)) (.leaf 0x772dc85)))) (.fork (.fork (.fork (.fork (.leaf 0x544d511)
      (.leaf 0x20767cd9df672d8c7d)) (.fork (.leaf 0x3464d0f)
      (.leaf 0x81e20627c99f227289b783b08daf369cd8231f0c7a31c8afc2b787f71f3c0d5))) (.fork (.fork
      (.leaf 0x254493d) (.leaf 0xebe35c8d623578bb72e98ae029709b626b09a0)) (.leaf 0x62ed89d)))
      (.fork (.fork (.fork (.leaf 0x18f904e40c1) (.leaf
      (words [0x1a2f98a5d1fb07c9, 0xc6a3180c5e3130c, 0x60ecd3698d80358, 0x2531d3d84a111444,
      0x81c5b5]))) (.leaf 0x40bd025)) (.fork (.fork (.leaf 0x21a5) (.leaf 0xc1b04e412503540c1))
      (.leaf 0x243f77f5ddf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3594d63)
      (.leaf 0xafe2bd0aea2b80a5d)) (.fork (.leaf 0x7764c5b) (.leaf 0xd8235ccbad))) (.fork (.fork
      (.leaf 0x1b5f2284859) (.leaf 0x81e1dfd3ab0c6f26cc7ce)) (.leaf 0x5ded75f))) (.fork (.fork
      (.fork (.leaf 0xffd03f407b) (.leaf 0x7c30ecd31d0c4a3018be82edcafe2b88a6322a88a622287d8))
      (.leaf 0x1c9d3b84ea5)) (.fork (.fork (.leaf 0x5e84abd) (.leaf
      (words [0x6326ac89c20a07e6, 0xcb002bf0ade2ae4a, 0x170c1a2f98be42e9, 0x43a94daa35fcd683,
      0x77d597564053b94e, 0x71b2063e18c35e01, 0x8169f2c7c81f1872, 0x90fe436])))
      (.leaf 0x7c3ddd7)))) (.fork (.fork (.fork (.fork (.leaf 0x6835a09)
      (.leaf 0x72e1cae7290ea12b7899e)) (.fork (.leaf 0x1ca336acd61) (.leaf
      (words [0x7b31c4c6527009bc, 0x97933a84daf357cc, 0x781dd472e9c9e722, 0x8151f0877f1df27,
      0x2e581f2072819a06, 0x90ce2fd8bd6])))) (.fork (.fork (.leaf 0x689c98d)
      (.leaf 0x20788191df6778977a5d70eaa3600d6c3594d623018c002aa49b3261c7e7))
      (.leaf 0x1f1d686d9f1))) (.fork (.fork (.fork (.leaf 0x2ff483b) (.leaf 0x43fc0c1))
      (.leaf 0x19ed53b54cf)) (.fork (.fork (.leaf 0x151b316cbe3) (.leaf
      (words [0x6326b09a22298890, 0xcdaf35acd613194a, 0xb34eab3a88ea036e, 0x67729c8c7229c843,
      0x667c99dfa77e1df, 0x90fe42886d2]))) (.leaf 0x7cddf29))))))

/-- A part of `db6_11`. -/
def db6_11_83 : Bank ℕ :=
  .fork db6_11_81 db6_11_82

/-- A part of `db6_11`. -/
def db6_11_84 : Bank ℕ :=
  .fork db6_11_80 db6_11_83

/-- A part of `db6_11`. -/
def db6_11_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x21bb81de045)) (.fork
      (.leaf 0x589cbed) (.leaf 0x3600d7635b0d6231acc5d3128c062f9cbb72e98a6324747f71f200a3))) (.fork
      (.fork (.leaf 0x20dc7e7) (.leaf 0x4f14109)) (.leaf 0x1b7b54ed4d7))) (.fork (.fork (.fork
      (.leaf 0x1b426d01b3e6cf1b3a) (.leaf 0x81ea0708198ebf2bf89be)) (.fork (.leaf 0x773cd69) (.leaf
      (words [0xec2b88a5d22e88a0, 0xcda731e4c712c00a, 0x7c18aa3b44eab36b, 0xe7779cba72b9b786,
      0x6e7c79f1c7c61df, 0xaa2fc86f21a281ea, 0x242f90])))) (.fork (.fork (.leaf 0x1b43270c997)
      (.leaf 0x77b4eac)) (.leaf 0x22ef68bda11)))) (.fork (.fork (.fork (.fork (.leaf 0x36f4db9)
      (.leaf 0x54094f853b94e42f8c828)) (.fork (.leaf 0x7c34c4b) (.leaf 0x5ec0db0))) (.fork (.fork
      (.leaf 0x7724889) (.leaf 0x207831909b31fc07ce)) (.leaf 0x5dc5767))) (.fork (.fork (.fork
      (.leaf 0x26408f) (.leaf 0x243d909e2ff81fa07a81c606a8190ecd35f4b0027009bd))
      (.leaf 0x1dcf3b4cea9)) (.fork (.fork (.leaf 0x18d9)
      (.leaf 0x1b1c62f177d5d64d7f3068c063010afe2ae09ab)) (.leaf 0x8115dcb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2af0aba2ae0ab6) (.leaf 0x5dd963653d8eb635d89b3)) (.fork
      (.leaf 0x67c4c0b) (.leaf 0xa3))) (.fork (.fork (.leaf 0x1751213483d) (.leaf 0x1f0e7738c55))
      (.leaf 0x58dd627))) (.fork (.fork (.fork (.leaf 0x81ae067) (.leaf 0xb022bf87d8))
      (.leaf 0x5374ea5)) (.fork (.fork (.leaf 0x10032bfca81)
      (.leaf 0x22f88aa228088c216884620f0828)) (.leaf 0x7c8dcab)))) (.fork (.fork (.fork (.fork
      (.leaf 0x589561f) (.leaf 0x4a812964a30d0f2a50954)) (.fork (.leaf 0x53d4d75)
      (.leaf 0x3b44daf360c7f7))) (.fork (.fork (.leaf 0x53749a5) (.leaf 0xee13060bb72eb09b3))
      (.leaf 0x1ddf636d8a7))) (.fork (.fork (.fork (.leaf 0x1b5b046c0d5) (.leaf 0x81d207063c58bb))
      (.leaf 0x189d4985241)) (.fork (.fork (.leaf 0xda931a4bad) (.leaf 0xdbf3130c1a1fc07cf041c0d5))
      (.leaf 0x815df0f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a48a7)
      (.leaf 0x136a48a90ea3ea8831)) (.fork (.leaf 0x17af31bcbf7) (.leaf 0x35f8be82edc7f71f200a3)))
      (.fork (.fork (.leaf 0x4dfc841) (.leaf 0x72dc13b)) (.leaf 0x21ab549d50d))) (.fork (.fork
      (.fork (.leaf 0x77adde5) (.leaf 0x7a)) (.fork (.leaf 0x206336acd7d)
      (.leaf 0xed13a94dbf36bcc6f))) (.fork (.fork (.leaf 0x814c9bf) (.leaf
      (words [0xbc215c83c1f9c7d9, 0x8c032fa0be2298c8, 0x588c7c31e8c0a301, 0xb6c70dbf3600d763,
      0x21b]))) (.leaf 0x1f2d6dc5b33)))) (.fork (.fork (.fork (.fork (.leaf 0x12be4af12ba4ae12b6)
      (.leaf 0x8159f167759c96314c896)) (.fork (.leaf 0x21bb31fcc4d) (.leaf 0xc1a3018bfc298c923)))
      (.fork (.fork (.leaf 0x22e48af) (.leaf
      (words [0xa124748b22280890, 0xaf62bacaa226cc9, 0x174c542f90bb72c0, 0x435fcd7631c4c653,
      0xecd3af4ea036ecda, 0x9150653e14e63b50, 0x58d162a589953154, 0xd0728167a59c163a,
      0x9f3f7cf1f0c7c29d, 0x90ce2ee812]))) (.leaf 0x679d8ad))) (.fork (.fork (.fork
      (.leaf 0x167b04ec0af) (.leaf
      (words [0x9d21688431f480d5, 0x9ab265098622e08, 0x60c162eb4a5d270, 0x66c90ec031a8c4c3,
      0xcb66da9b4c6cb9b2, 0x207681c9]))) (.leaf 0x3b44ec7)) (.fork (.fork (.leaf 0x72fcae5)
      (.leaf 0x177d3af8eb235f8d61298c9ab)) (.leaf 0x22eb77a5dd5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x312cc49) (.leaf 0x6cb19ec62b0eac35b0ae9)) (.fork (.leaf 0x1b7b31ecc17) (.leaf
      (words [0xc026d88ba22507d8, 0xcc1b2eb4b002bd89, 0x6bcd8231e4c73314, 0xa3b44ec23b00dbf3,
      0xb3c6ce1b306c798b, 0xa5f3e7c89b716d4d, 0x22f58b])))) (.fork (.fork (.leaf 0x18fb22ec843)
      (.leaf 0x6de9a3a68e1a2a36a8c6a215c125)) (.leaf 0x19f15ddd751))) (.fork (.fork (.fork
      (.leaf 0x2aa40a5) (.leaf 0xcb)) (.leaf 0x679cea9)) (.fork (.fork (.leaf 0x16272ba4aaf)
      (.leaf 0xbf82fa4ab8247482c)) (.leaf 0x22f572cdc95)))) (.fork (.fork (.fork (.fork
      (.leaf 0x62dd8b3) (.leaf 0x90f22fc86f0dbb)) (.fork (.leaf 0x67c4d77) (.leaf
      (words [0xe22b80a5d22c88a4, 0x4c67314cba62bfca, 0x60cd7635acd5f31c, 0x13b24ea136bcda73,
      0xdde72f1b656ce0ed, 0x91f3e7cb9dfe77f1, 0x8bf21be86f207281, 0x90ca42a90a22fe])))) (.fork
      (.fork (.leaf 0x18a12684983) (.leaf
      (words [0xde268899e22c8890, 0x8c663134bb72b88a, 0xa7cd6b3584c7e31a, 0xa7c61dcc3b50ebd3,
      0x7281520527c71f1, 0xf24288bfa2f886ca, 0x90]))) (.leaf 0x6ca59e9))) (.fork (.fork (.fork
      (.leaf 0x20ec7cf) (.leaf 0x6809a0067f99fc)) (.leaf 0x5e0d503)) (.fork (.fork
      (.leaf 0x4f8cc67) (.leaf 0x92322a888c20f083a02dc0a3)) (.leaf 0x22f97ce5f11))))))

/-- A part of `db6_11`. -/
def db6_11_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2114843) (.leaf 0x243f81f605f)) (.fork
      (.leaf 0x5d8cbfd) (.leaf
      (words [0x4620f08281fdc7cf, 0x4af626d88be22e88, 0x2c8ec93ad8daf31c, 0xe7c35dec776ddcf7,
      0x7481ca06e7cf1f2, 0x243286f2])))) (.fork (.fork (.leaf 0xee122747f7) (.leaf 0x5e4c0b9))
      (.leaf 0x1de754954e7))) (.fork (.fork (.fork (.leaf 0x7285c9f) (.leaf 0xe5a3468a9a2568099))
      (.fork (.leaf 0x7c64d75) (.leaf 0x205e777cec63a84dbf36bcd8235acc71))) (.fork (.fork
      (.leaf 0x72dc9a1) (.leaf 0x1c933b34dbf2edca5d)) (.leaf 0x1cbf6df5b23)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b80ede3b70eda) (.leaf 0x63098b862b98a4301c846)) (.fork (.leaf 0x8154c55)
      (.leaf 0x5dbcaeb))) (.fork (.fork (.leaf 0x811c887)
      (.leaf 0x205e816a0587c21c9e72699e66298ee13b00ebe3accd753060a5d26d09a1))
      (.leaf 0x1f395ee5773))) (.fork (.fork (.fork (.leaf 0x2e40a5) (.leaf
      (words [0xbc26a09a41fc47d9, 0x8be42e9caf52b88a, 0xaf8eb63a88d802f9, 0x58f963a53f8ec03,
      0x6cd164]))) (.leaf 0x7caceb7)) (.fork (.fork (.leaf 0x6ce4af7)
      (.leaf 0x1de67791b3a35f8d62298c8391f3c0c302e40a3)) (.leaf 0x7755dc5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2f9cbe5) (.leaf 0x9942628980)) (.fork (.leaf 0x6cb4c1b)
      (.leaf 0x1747))) (.fork (.fork (.leaf 0x17bb22ec839) (.leaf 0x1a3a689898c))
      (.leaf 0x21ab599d64d))) (.fork (.fork (.fork (.leaf 0x22fe8bf22fa8be22f6)
      (.leaf 0x81fe0558111cb53b34dbb3178ba7)) (.leaf 0x5d84ea1)) (.fork (.fork
      (.leaf 0x14dd2b84aa9) (.leaf 0xecc36fcc0a300cb00298899b2168855)) (.leaf 0x81fdcbf)))) (.fork
      (.fork (.fork (.fork (.leaf 0x5dad769) (.leaf 0x7779dd47728d6b2bb09ac)) (.fork
      (.leaf 0x5da4d69) (.leaf 0xbfd))) (.fork (.fork (.leaf 0x59049c3)
      (.leaf 0x24288ba1f3f7c71f187c55f0a7c20ed13b34dbb36bc9b3)) (.leaf 0x1f3d63f58b7))) (.fork
      (.fork (.fork (.leaf 0x1f05041c0f5) (.leaf 0x40590144049010)) (.leaf 0x58954dd)) (.fork
      (.fork (.leaf 0x4064c5d) (.leaf 0x2ff0be9247483c20e00b7)) (.leaf 0x21af7cbdf07)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x268c99f) (.leaf 0x2fe8bf02f9891d)) (.fork
      (.leaf 0x6304c05) (.leaf 0xed11fc40a3))) (.fork (.fork (.leaf 0x15252294823)
      (.leaf 0x5db962e53b89ab)) (.leaf 0x19e758bd60f))) (.fork (.fork (.fork (.leaf 0x7ca5f25)
      (.leaf 0xf4)) (.fork (.leaf 0x90dcdbf) (.leaf 0xdbf))) (.fork (.fork (.leaf 0xbf92af4a63)
      (.leaf 0xbf02fb8bec)) (.leaf 0x21bb6dedb49)))) (.fork (.fork (.fork (.fork (.leaf 0x53dd4f5)
      (.leaf 0x81e1f3877e1cb831e48b8)) (.fork (.leaf 0x4054d01)
      (.leaf 0x5de97745dc8ea02fd8aff298c9a0))) (.fork (.fork (.leaf 0x36049c3) (.leaf 0x629cd6a))
      (.leaf 0x6d758dd))) (.fork (.fork (.fork (.leaf 0x18c7041c0c1) (.leaf 0x81c4c1926cc7ce))
      (.leaf 0x1513404cfa5)) (.fork (.fork (.leaf 0x8184b03) (.leaf 0x302c84f))
      (.leaf 0x243377d5ddf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3450d123440d0e)
      (.leaf 0x6de1a3863e0db8)) (.fork (.leaf 0x7714c49) (.leaf 0x3b04d82))) (.fork (.fork
      (.leaf 0x1b4b222c859) (.leaf 0x9b3215c7f01f380d4)) (.leaf 0x5da575f))) (.fork (.fork (.fork
      (.leaf 0x24407d) (.leaf 0x17625394ea23588bfa268491d)) (.leaf 0x1c8d3b24ea5)) (.fork (.fork
      (.leaf 0x177b2c0cab9) (.leaf 0x205e5df54ff3afcd7e2eb49ab)) (.leaf 0x7c15dc5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x67e59f3) (.leaf 0x63f98f463a8986)) (.fork (.leaf 0x7254d65)
      (.leaf 0x90cdf2e7cb1f1f))) (.fork (.fork (.leaf 0x19e926a498b) (.leaf 0x2ed89b322f87e6))
      (.leaf 0x1dfd68fd9ed))) (.fork (.fork (.fork (.leaf 0x221c7d3) (.leaf 0x406411d))
      (.leaf 0x18d3545d4c7)) (.fork (.fork (.leaf 0x53ecbe9) (.leaf
      (words [0x613134a6326b09a2, 0x8ea036ecdaf35acd, 0x231c843b34eab3a8, 0x877d9de87731ca87,
      0x21be77e9df]))) (.leaf 0x243d7cf5f21))))))

/-- A part of `db6_11`. -/
def db6_11_87 : Bank ℕ :=
  .fork db6_11_85 db6_11_86

/-- A part of `db6_11`. -/
def db6_11_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a08262090822) (.leaf 0x22fd81f6055))
      (.fork (.leaf 0x166931acbf1) (.leaf 0xbe82eb4a6324747f71f200a3))) (.fork (.fork
      (.leaf 0x39247f7) (.leaf 0x58740af)) (.leaf 0x1cbf54e54dd))) (.fork (.fork (.fork
      (.leaf 0x6dcdb71) (.leaf 0x90f243290a0edd)) (.fork (.leaf 0x1def36bcd69) (.leaf
      (words [0xe226f091d22c87c8, 0xcd5f31c4c532bb0a, 0x271c9872297b135a, 0xe7729cb472b9c9e7,
      0x547c51f107c39dd, 0x90d62f381ca])))) (.fork (.fork (.leaf 0x721499f) (.leaf 0x3aac9b3))
      (.leaf 0x6d0db1d)))) (.fork (.fork (.fork (.fork (.leaf 0x3adceb3)
      (.leaf 0x5e017765db17622fdc83a)) (.fork (.leaf 0x7cb4c6f) (.leaf 0x3064bfb))) (.fork (.fork
      (.leaf 0x7c3488d) (.leaf 0x90ca42886ca0607cdddf57729ca03b74daf35acc5d2bb07ce))
      (.leaf 0x1df55ec576f))) (.fork (.fork (.fork (.leaf 0x13610294099)
      (.leaf 0x6d90c7e31f0c7a31c8c6e3054bb626508be)) (.leaf 0x77fcead)) (.fork (.fork
      (.leaf 0x680cb01) (.leaf 0x1b2a6ca1b2658b5619)) (.leaf 0x818dde3))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2bd4af3) (.leaf 0x5e596565458ed6)) (.fork (.leaf 0x1a3131c4c0d)
      (.leaf 0x177d))) (.fork (.fork (.leaf 0x5dec839) (.leaf 0x1a1c682098c)) (.leaf 0x58ed631)))
      (.fork (.fork (.fork (.leaf 0x21aa86a21a686921a2)
      (.leaf 0x81fdf1c72f1cb83b34eb236d0db03600d6831d0c6a3128bb72e98af222c07f1)) (.leaf 0x5884ea1))
      (.fork (.fork (.leaf 0x13652aa4a9f) (.leaf 0x1b6a36a8c6b3034c03)) (.leaf 0x8175c9d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x167e59f167a59e1676) (.leaf 0x6d69b506d18994)) (.fork
      (.leaf 0x58c4d77) (.leaf 0x6c9cc18))) (.fork (.fork (.leaf 0x1519)
      (.leaf 0x7731dc67299ca27260ee03600d7e3588c7e31ecc603128bb72b889b321080d5))
      (.leaf 0x1f0f63458b5))) (.fork (.fork (.fork (.leaf 0x1ca504940df) (.leaf 0xa922a40a8e))
      (.leaf 0x14d74e5d365)) (.fork (.fork (.leaf 0xec7311cbb1) (.leaf 0x306898a24707c803540c1))
      (.leaf 0x81f5f37)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a)
      (.leaf 0x4fa12a845a102831a08a7)) (.fork (.leaf 0x6274c07) (.leaf
      (words [0xf71f987d81f3c0a3, 0x98024708ba22707, 0x8ba72b789b526b, 0xa3600d7e31a8c493,
      0x4e25370ee13b24da, 0xe18b0627950053e9, 0x6d998f8634d8bc62, 0x8111f08])))) (.fork (.fork
      (.leaf 0x14d7216c829) (.leaf 0x7cdc139)) (.leaf 0x582d601))) (.fork (.fork (.fork
      (.leaf 0x7c35f07) (.leaf 0x111)) (.fork (.leaf 0x207736ecd83) (.leaf 0xc6722a4125))) (.fork
      (.fork (.leaf 0x21b1) (.leaf 0x1b3a6c70c0e300ca5d)) (.leaf 0x205d6d75b3f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53454cb) (.leaf 0x81a9f2a77a9caa31948aa)) (.fork (.leaf 0x31fcc6b)
      (.leaf 0x3b34db236b8d8331c08a01fdc7ed))) (.fork (.fork (.leaf 0xc0b262c91d)
      (.leaf 0x6ce9b266c70d6a3060bb726cc9a1)) (.leaf 0x6cb58a7))) (.fork (.fork (.fork
      (.leaf 0x179d04740b9) (.leaf 0x6d01a1c6280ec03600c493058c0a2bf4a5d26ac996262c842))
      (.leaf 0x90dcee1)) (.fork (.fork (.leaf 0x7c64af3)
      (.leaf 0x243290aa1be86aa0547cb9f2c77f1c943b24eab36bcda7314caec26b0894))
      (.leaf 0x22ff77dddd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31a4c67)
      (.leaf 0x6ce99fa62e8b01)) (.fork (.leaf 0x728cc65) (.leaf 0x20773b08ec02c009c0))) (.fork
      (.fork (.leaf 0x6c74857) (.leaf 0x20687c31dd87710ea93a88ea036acd6a3194af626d88a8))
      (.leaf 0x1b375ddd759))) (.fork (.fork (.fork (.leaf 0x31fc13b) (.leaf 0x851))
      (.leaf 0x6cecec3)) (.fork (.fork (.leaf 0x5d64abd) (.leaf 0x5dec9ab))
      (.leaf 0x243f72fdc9d)))) (.fork (.fork (.fork (.fork (.leaf 0x639d8e5)
      (.leaf 0x31f8c7431a8bb72988922)) (.fork (.leaf 0x6cf4d7d)
      (.leaf 0xed136bcd8331e8c712eb48aa))) (.fork (.fork (.leaf 0x18bb270c983)
      (.leaf 0xeab2ed8ae526cc7e6)) (.leaf 0x1c97685d9e1))) (.fork (.fork (.fork (.leaf 0x2a4c7d9)
      (.leaf 0x815a054814a050)) (.leaf 0x18a753ad4c7)) (.fork (.fork (.leaf 0x538cbe9)
      (.leaf 0xaac1f200a3)) (.leaf 0x24337ccdf1f))))))

/-- A part of `db6_11`. -/
def db6_11_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234887) (.leaf 0x90fe1bf)) (.fork
      (.leaf 0x5e04bfd) (.leaf
      (words [0x9e21088261f9c7d2, 0xaed2b88aa929748, 0x588c493008c012fa, 0x73600d7e35d8d6c3,
      0xeb63ab0ea236bcda, 0x99788592151a3b84, 0x68759f062e18b062, 0xa27279c9a7261b52,
      0x1f2c7c89f1e7721c, 0x6f21a2817a05a816, 0x90aa2fc8])))) (.fork (.fork (.leaf 0x453c893)
      (.leaf 0x6c7c0d5)) (.leaf 0x204d54354ff))) (.fork (.fork (.fork (.leaf 0x772ddc7)
      (.leaf 0x3b80c60228011b)) (.fork (.leaf 0x1f3f36fcd75) (.leaf 0x8148ed03a80c4a2fe0a62)))
      (.fork (.fork (.leaf 0x7c149b3) (.leaf 0x724cecd36fcbb7)) (.leaf 0x1ddb6d6db29)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4415101) (.leaf 0x6d09b386cb9b24305c85a)) (.fork
      (.leaf 0x81dcc7b) (.leaf 0x547411d))) (.fork (.fork (.leaf 0x226c891)
      (.leaf 0x1c947249c883b34dab35a4c603128c062fa0bb72bb0ae226cc9a224747d8))
      (.leaf 0x207f5eed783))) (.fork (.fork (.fork (.leaf 0x1527049c0a5)
      (.leaf 0x20797ce9f387cd9f1977a1dd772f9cbc3b34eab36ecc7e31f0aec22f07ce))
      (.leaf 0x20593b84ebf)) (.fork (.fork (.leaf 0x7214ae3)
      (.leaf 0x53e8ebe35f8d7c3018a6326ac83902e40a3)) (.leaf 0x21b377d5dc5))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3014c03) (.leaf 0x586160e5810aad)) (.fork (.leaf 0x1b4b312cc19)
      (.leaf 0x86adb5363a97a43698da426188a0227088c1fdc7e7))) (.fork (.fork (.leaf 0x62e4847)
      (.leaf 0xc0a262884a)) (.leaf 0x18c95e25743))) (.fork (.fork (.fork (.leaf 0x216c0d7)
      (.leaf 0x12f)) (.leaf 0x5e74edd)) (.fork (.fork (.leaf 0x15032bfcaa9)
      (.leaf 0x24327cb1cb07288ec03ad8eac31c0c5b2ec48b222a888c216884620f0828))
      (.leaf 0x21a9728dc8d)))) (.fork (.fork (.fork (.fork (.leaf 0x5e7579b)
      (.leaf 0x816a0508118d7f2bf09bc)) (.fork (.leaf 0x629cd6d)
      (.leaf 0x90fe07a81e1f267799dde7761cb831f8c7a319c9c026b08ba22e08a622807ce))) (.fork (.fork
      (.leaf 0x5dbc9ad) (.leaf 0x3060bb72b94a5c26cc923)) (.leaf 0x207163bd8bb))) (.fork (.fork
      (.fork (.leaf 0x207704ec0fd) (.leaf 0x17505d3974a)) (.leaf 0x5d954dd)) (.fork (.fork
      (.leaf 0x48acbed) (.leaf 0x7f71f240c102dc0a3)) (.leaf 0x22e97ca5f15)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2988a5c) (.leaf 0x5d6961a5368997)) (.fork
      (.leaf 0x18e931a4c05) (.leaf
      (words [0xf62b888b2221c0a3, 0x8c7131b8c532e9ca, 0xad8da6360cd7e35a, 0x454014f653c8ed13,
      0x4288bba2e87765dd, 0x2])))) (.fork (.fork (.leaf 0x58c482d) (.leaf 0x1b7063c0db0))
      (.leaf 0x1b2f589d619))) (.fork (.fork (.fork (.leaf 0x812e047) (.leaf 0xaef)) (.fork
      (.leaf 0x11453b1ce47) (.leaf 0x922))) (.fork (.fork (.leaf 0x35b4aed)
      (.leaf 0x176a53a8eaa35a89ab)) (.leaf 0x77e5cb9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54d5531) (.leaf 0x226889022187ed1f487c8)) (.fork (.leaf 0x4f2cd1f)
      (.leaf 0x20703b44daf31c47f7))) (.fork (.fork (.leaf 0x113f26fc947)
      (.leaf 0x207e72f8dbf35d4d6b31ec8be)) (.leaf 0x1c9d63758a1))) (.fork (.fork (.fork
      (.leaf 0x1a13044c0cd) (.leaf 0x81c49b3262c7ce)) (.leaf 0x150745150e9)) (.fork (.fork
      (.leaf 0x3464ba7) (.leaf 0x3068c163010bb0247084621007d903540c1)) (.leaf 0x77f5de3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x35dcd75) (.leaf 0x3608d7835b8d642eb47ec)) (.fork
      (.leaf 0x77a4c6b) (.leaf 0x3b44d8331247f7))) (.fork (.fork (.leaf 0x1b7b22ec857)
      (.leaf 0xc702ec49b31fc07ce)) (.leaf 0x1c9f5e6d75d))) (.fork (.fork (.fork (.leaf 0x26c087)
      (.leaf 0x90f20727c71ddc773dcb23b34ea936ecdab3608d8031c4c5d2bc8ae826a08b2)) (.leaf 0x72ccea5))
      (.fork (.fork (.leaf 0x628cae3) (.leaf 0x205f7751dc47210d7f3578c603170c542e9cafe26f8894))
      (.leaf 0x7c8dde3)))) (.fork (.fork (.fork (.fork (.leaf 0x1a3e68f1a3a68e1a36)
      (.leaf 0x77e9df07798eab2ba89aa)) (.fork (.leaf 0x1caf36bcd5f)
      (.leaf 0x8bf20678179dde7278ed13a84daf357cc7a31c48aa))) (.fork (.fork (.leaf 0x1b2726a4997)
      (.leaf 0xae)) (.leaf 0x1f3f68ed9f9))) (.fork (.fork (.fork (.leaf 0x312c88d)
      (.leaf 0x48840a3)) (.leaf 0x19f153dd4d1)) (.fork (.fork (.leaf 0x152b31a4be7)
      (.leaf 0x176258894e23a88d6226909a2)) (.leaf 0x8146047))))))

/-- A part of `db6_11`. -/
def db6_11_90 : Bank ℕ :=
  .fork db6_11_88 db6_11_89

/-- A part of `db6_11`. -/
def db6_11_91 : Bank ℕ :=
  .fork db6_11_87 db6_11_90

/-- A part of `db6_11`. -/
def db6_11_92 : Bank ℕ :=
  .fork db6_11_84 db6_11_91

/-- A part of `db6_11`. -/
def db6_11_93 : Bank ℕ :=
  .fork db6_11_77 db6_11_92

/-- A part of `db6_11`. -/
def db6_11_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098) (.leaf 0x818604d)) (.fork
      (.leaf 0x153931e4be3) (.leaf 0x90da07e81ea076818205c81609bd))) (.fork (.fork
      (.leaf 0x31f48bd) (.leaf 0x495c0d7)) (.leaf 0x1b2753a54d7))) (.fork (.fork (.fork
      (.leaf 0x6cb5b29) (.leaf 0x7cf9f347ca8eb32be09b8)) (.fork (.leaf 0x1cbf36fcd61) (.leaf
      (words [0x7a3018af6248c8ba, 0x9cba3b44ec935d8c, 0xcf9f2c7c91f2277e, 0xc81fa07a81e20767,
      0x8bf21b])))) (.fork (.fork (.leaf 0x1b3126d4995) (.leaf 0x122f)) (.leaf 0x207168d5a03))))
      (.fork (.fork (.fork (.fork (.leaf 0x360cd7f) (.leaf 0x3ff8ff43fa8fe0)) (.fork
      (.leaf 0x77dcc79) (.leaf 0xed13b34ec236bcd8331c4c5b22507f7))) (.fork (.fork (.leaf 0x7244891)
      (.leaf 0xbad26cc8571fc07ce)) (.leaf 0x1cb35ec575d))) (.fork (.fork (.fork
      (.leaf 0x11130354087) (.leaf 0x90f60713b34ebf36ecdb031c4bb72bd4a6326cc85a))
      (.leaf 0x3accea9)) (.fork (.fork (.leaf 0x62bcaed) (.leaf 0x18a25d8d7595d44ea23588ae1))
      (.leaf 0x7cadde3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a78a9c2a68a98)
      (.leaf 0x5d816205380ea035809a1)) (.fork (.leaf 0x18fd31f4c05)
      (.leaf 0x206463098bc62e8dab35fc9bf))) (.fork (.fork (.leaf 0x165d227482f) (.leaf 0x3fc8fe8))
      (.leaf 0x1b41590561b))) (.fork (.fork (.fork (.leaf 0x8156053) (.leaf 0x20493b34b0227089bc))
      (.fork (.leaf 0x12a13b84e51) (.leaf 0x8ba))) (.fork (.fork (.leaf 0x3adcaf7)
      (.leaf 0x58f96202fb482e)) (.leaf 0x7c3dc91)))) (.fork (.fork (.fork (.fork (.leaf 0x581d605)
      (.leaf 0x3180c563130bad2988922)) (.fork (.leaf 0x14d3)
      (.leaf 0x7cd0eb631c88be22e08b022907f7))) (.fork (.fork (.leaf 0x4fdc95b)
      (.leaf 0x22f386d21b281ce04a36bcd7d2c009c0)) (.leaf 0x62dd8a7))) (.fork (.fork (.fork
      (.leaf 0x1b1d037c0d7) (.leaf 0x189c29749b326288571fdc7ce)) (.leaf 0x456d145)) (.fork (.fork
      (.leaf 0x3054ba7) (.leaf 0x5994dab31f891d213811b03540c102dc0a3)) (.leaf 0x77e5def))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2254893) (.leaf 0x8bbe2e5)) (.fork
      (.leaf 0x17913144bf7) (.leaf
      (words [0xc026d88ba22c8890, 0x4c713150b002bd89, 0x6bcda735fcd7631e, 0x3af4eb63ad4ea23,
      0xcba3b68ec93b08ec, 0x91f227c79dfa7741, 0x868a05e8159f3e7c, 0x288bf22ee86fa1bc,
      0x243490aa4])))) (.fork (.fork (.leaf 0x4964859) (.leaf 0x6cf40d5)) (.leaf 0x206754a54fb)))
      (.fork (.fork (.fork (.leaf 0x775ddd5) (.leaf 0x5d48999)) (.fork (.leaf 0x8114d83)
      (.leaf 0x24328bf21be86f0ec936bcc7f31bcc5b))) (.fork (.fork (.leaf 0x7c9c9b5)
      (.leaf 0xecd36fcbb72b80a63)) (.leaf 0x1df56dc5b2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x45d5173) (.leaf 0x8119f067719c863124886)) (.fork (.leaf 0x3174c49)
      (.leaf 0x6cb576d))) (.fork (.fork (.leaf 0x2427229c89d)
      (.leaf 0x5d0d6013018c042fe8bf62f88bb72e9891d)) (.leaf 0x22f35ecd797))) (.fork (.fork (.fork
      (.leaf 0x162703ac0ad) (.leaf 0x81c4bb0298c9b321687ce)) (.leaf 0x81a4ec1)) (.fork (.fork
      (.leaf 0x7284ae5) (.leaf 0x86ce0747c81f1e77cddc87719cb435d8c712bd89b6))
      (.leaf 0x21b377cddcd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x303cc0d)
      (.leaf 0x5d6174e5d10ab9)) (.fork (.leaf 0x1b5b316cc15) (.leaf
      (words [0x802c00aa527007d8, 0x8ec03af8daa360cd, 0x899a243b84ed13b0, 0x281aa0586da9b406,
      0x81e207681d207])))) (.fork (.fork (.leaf 0x18cd2234843) (.leaf 0x3b08d822c089c2))
      (.leaf 0x18fb5eed743))) (.fork (.fork (.fork (.leaf 0x22fc13b) (.leaf
      (words [0xb02e98af229708b2, 0x8c1a3040bfc2fc8b, 0x6acd823600c7131a, 0xe7771cb23aa4daf3,
      0x86ca0727c31df]))) (.leaf 0x62c4eb5)) (.fork (.fork (.leaf 0x54d4aa9)
      (.leaf 0x67c99f058dd60f)) (.leaf 0x21bb72edc89)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5eed7b9) (.leaf 0x908a2e28688da9)) (.fork (.leaf 0x62fcd7f)
      (.leaf 0x242886f21a877cddeb7778ec9369cd6b2bb09ac))) (.fork (.fork (.leaf 0x5e049c3)
      (.leaf 0x90fe0628111c9d53e8eab35acc7e2edcbad2c00ae92b94aa927089b3)) (.leaf 0x207d63f58c3)))
      (.fork (.fork (.fork (.leaf 0x46c111) (.leaf 0x5ef97bc5ee97b8)) (.leaf 0x5dc54f3)) (.fork
      (.fork (.leaf 0x4a84c61) (.leaf 0x2fc4aac)) (.leaf 0x22eb7c9df17))))))

/-- A part of `db6_11`. -/
def db6_11_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c482d) (.leaf 0x242f81d6059)) (.fork
      (.leaf 0x174b302cbf7) (.leaf
      (words [0xba22707f71f3c0a3, 0xcba72b78a6324708, 0x5dcd6c31e4c5c2f8, 0x13b00eac36a8d7e3,
      0x8a6628989c5468ee, 0x204463018ba62b1])))) (.fork (.fork (.leaf 0x21047f1) (.leaf 0x594c0af))
      (.leaf 0x53f54e7))) (.fork (.fork (.fork (.leaf 0x722dc87)
      (.leaf 0x6df1b726da1b5e6d51b4a6d01b366cb1b225d61618536139849611183f600d5)) (.fork
      (.leaf 0x1dfd36fcd6d) (.leaf
      (words [0xa629709c022b87d2, 0xcd5e31ecbf82fb0b, 0xa84da435f8d7235a, 0xa77a9dde72e9c9c3,
      0x608171f3a7c71df, 0x9607e81f207281ba, 0x90da4358bfe2f38b, 0x243d])))) (.fork (.fork
      (.leaf 0x726c99f) (.leaf 0x7249b3b36fc9b3)) (.leaf 0x1c916d4db1d)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b04ebf) (.leaf 0x62f18b262a189e3004840)) (.fork (.leaf 0x7cdcc7f)
      (.leaf 0x5e48ed2))) (.fork (.fork (.leaf 0x7c8c8ab) (.leaf
      (words [0x543140aec26b08a5, 0x8ee03b78ebf35acc, 0xc41df57741dca724, 0x3817a0588159f167,
      0x43c90a22f88bba07, 0x2]))) (.leaf 0x1f0b5e2d777))) (.fork (.fork (.fork
      (.leaf 0x13bd03f4099) (.leaf 0x20727ce1df67298ebf31f0c7231c0bb1298c9c026b08b822a08a6))
      (.leaf 0x1f0f3b54eb3)) (.fork (.fork (.leaf 0x1a37) (.leaf 0x17805df4d7f3588bb726ac0c1))
      (.leaf 0x81addeb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c0cafd)
      (.leaf 0x5ec167054c0db0)) (.fork (.leaf 0x6c74c17) (.leaf 0xabb))) (.fork (.fork
      (.leaf 0x1797224c83d) (.leaf 0x7781dd67730d6b)) (.leaf 0x2049592563f))) (.fork (.fork (.fork
      (.leaf 0x86d61b3) (.leaf
      (words [0x5d26ac843209c131, 0x8c102ff0bf22e9ca, 0x5a0c713130c48306, 0x53e8eaa36c0d803,
      0x77e590163e58e950, 0xc5dd877118a85e01, 0x207f81]))) (.leaf 0x58fcebf)) (.fork (.fork
      (.leaf 0x4fdca99) (.leaf 0x5d19744586d60a2ab4983)) (.leaf 0x81a5ca3)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5d3d74b) (.leaf 0x7269c907218d612b7899e)) (.fork (.leaf 0x599cda7)
      (.leaf 0x36b8c73))) (.fork (.fork (.leaf 0x588c9a5)
      (.leaf 0x1dcc7719b283b34ebe3a80dab3180c4a3060c062fa0bb72b809a01f3c0d5))
      (.leaf 0x1f21636d8b1))) (.fork (.fork (.fork (.leaf 0x1dc904240eb) (.leaf 0xd083418d04))
      (.leaf 0x21a94fa53cb)) (.fork (.fork (.leaf 0xee13174bb7)
      (.leaf 0x68198c63b34c4a3120c151fdc7d3)) (.leaf 0x7c85f0d)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x261c981) (.leaf 0x13f64ad917640d88bd)) (.fork (.leaf 0x629cc07) (.leaf
      (words [0x4620a07d81f3c0a3, 0x91c22c889421688, 0x14cba72b789b626b, 0x936fcd8035f8c6e3,
      0x4ec53894dc3b84ec, 0x21ca254014fa53d9, 0x8111f0877])))) (.fork (.fork (.leaf 0x53c4823)
      (.leaf 0x81e4139)) (.leaf 0x18b758dd605))) (.fork (.fork (.fork (.leaf 0x7c5df11)
      (.leaf 0x1153)) (.fork (.leaf 0x86a4dab) (.leaf 0x86f21b236acc7131808aa))) (.fork (.fork
      (.leaf 0x242d) (.leaf
      (words [0x3c1fc07d304e411b, 0x8994227085921508, 0x128c153034be52ad, 0x83180c5e3150c4c3,
      0x6483b70eda36e8db, 0x8179a5d6d74b5d0d, 0x6d81b5a5ef97b85e, 0x90fdb7f])))
      (.leaf 0x206b6d9db43)))) (.fork (.fork (.fork (.fork (.leaf 0x53954e3)
      (.leaf 0x81a9f2a77a9caa31ac8aa)) (.fork (.leaf 0x3aa4d69) (.leaf 0x3b44ecd31c47f7))) (.fork
      (.fork (.leaf 0x26dc923) (.leaf 0x1b2f67c564058b162258294ec5360eac35b0bef2ab49ab265c830))
      (.leaf 0x6ced8bd))) (.fork (.fork (.fork (.leaf 0x32c0c1)
      (.leaf 0x6871a1a6824ecc3184c4c3028a5d)) (.leaf 0x49fcfff)) (.fork (.fork (.leaf 0x7cb4af7)
      (.leaf
      (words [0x86215c7e71f487c8, 0x48a0227088a22248, 0xe98a8825208b922c, 0x63018bfc2fa0bb72,
      0xc533130c4a3068c1, 0xbcd7335acc7231a8, 0x3970e523920e3e36, 0xa63e88fa03b84ed1,
      0x936049591164010f, 0x44d4d74f113664d8, 0x22fc8baa1b35]))) (.leaf 0x2427778dddf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31ccc71) (.leaf 0x6d41a106340ed0)) (.fork
      (.leaf 0x72b4c71) (.leaf 0x22fc8bae0547cd5de37250ed1314c894))) (.fork (.fork
      (.leaf 0x6cbc85b) (.leaf 0x20467789dc47218ecd3aacdab35f8ba72bb09b3222888821188281fdc7ce))
      (.leaf 0x1b3b5dfd75b))) (.fork (.fork (.fork (.leaf 0x36d4131) (.leaf 0x88a22207d3))
      (.leaf 0x3aa4e9f)) (.fork (.fork (.leaf 0x17692ba4ab7) (.leaf 0xc7e3180c1a3018bfc2fa0923))
      (.leaf 0x72c5ca3)))) (.fork (.fork (.fork (.fork (.leaf 0x63ed8f9) (.leaf 0x54e152e5490aa2))
      (.fork (.leaf 0x35fcd61) (.leaf
      (words [0xc026f091d22987c8, 0x4d6b3194aec2b889, 0xe9179b3a84da435d, 0xe7729cba72d9c9f5,
      0x2ff8bce0667c21dd, 0x243d90d6])))) (.fork (.fork (.leaf 0x6334987)
      (.leaf 0x1ca37281b7068e98f9639153454a8d6931a4c022ed88541f647cf)) (.leaf 0x67dd9e7))) (.fork
      (.fork (.fork (.leaf 0xaad20b47d3) (.leaf 0x8bd22f28bba2ec)) (.leaf 0x18b953dd4c5)) (.fork
      (.fork (.leaf 0x53b4be9) (.leaf 0xeb32fecbe320880a3)) (.leaf 0x243d7cfdf19))))))

/-- A part of `db6_11`. -/
def db6_11_96 : Bank ℕ :=
  .fork db6_11_94 db6_11_95

/-- A part of `db6_11`. -/
def db6_11_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x22e981a6055)) (.fork
      (.leaf 0x58dcbf1) (.leaf 0x54a152436e8dae300c8281fdc7e71f3c0a3))) (.fork (.fork
      (.leaf 0x22547ed) (.leaf 0x537c0a3)) (.leaf 0x53fd4e1))) (.fork (.fork (.fork
      (.leaf 0x6d4db51) (.leaf 0x86f21b286a0ec9)) (.fork (.leaf 0x777cd6d)
      (.leaf 0x22fc8179dde3b44ea136bcd5f31c48aa))) (.fork (.fork (.leaf 0x6d4c997)
      (.leaf 0x1b2a35a4c1926cc7e7)) (.leaf 0x243f68eda21)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3978e5c3968e58) (.leaf 0x58f163258a161e2fb482c)) (.fork (.leaf 0x7c64c61)
      (.leaf 0x7c30ecd3128c062edcafe2b88a6322a88a622287d8))) (.fork (.fork (.leaf 0x778c8a9)
      (.leaf 0x1dc767b58fe62dceb63aa4d7d35d4c64311caf62bb09b31fc07ce)) (.leaf 0x5ded769))) (.fork
      (.fork (.fork (.leaf 0x12530354091) (.leaf 0x206d)) (.leaf 0x778cea9)) (.fork (.fork
      (.leaf 0x6794ae3) (.leaf 0x535c85b2098824)) (.leaf 0x8145dcf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b84adf) (.leaf 0x5dc163053c09b7)) (.fork (.leaf 0x1a07311cc0b)
      (.leaf 0xfa1))) (.fork (.fork (.leaf 0x5d7483d) (.leaf 0x468106)) (.leaf 0x5905627))) (.fork
      (.fork (.fork (.leaf 0x81d606f) (.leaf 0xdbf36c08bb22d08b0)) (.leaf 0x53cceb3)) (.fork (.fork
      (.leaf 0x2a6ca87) (.leaf 0x590163e58f163258794ee53b0eac35b0bf026ac82c)) (.leaf 0x7cddcb7))))
      (.fork (.fork (.fork (.fork (.leaf 0x58dd633) (.leaf 0x54815165430aa8)) (.fork
      (.leaf 0x54acdab) (.leaf 0x206235f8c7b31c8c642ec48a7))) (.fork (.fork (.leaf 0x53c49b3)
      (.leaf
      (words [0x5d26cc98b260c856, 0x8af42ba4ab82ad8a, 0x588c152fc8be82bf, 0xc5360eac3a88d6c3,
      0x618544950854094d, 0x6d74458f96245871, 0x6cb99fd67c576e5d, 0x205d6cf9b34])))
      (.leaf 0x1dfb63e58a7))) (.fork (.fork (.fork (.leaf 0x1b7b04ec0d7)
      (.leaf 0x29749b3215c8461fc07ce)) (.leaf 0x21a94aa528d)) (.fork (.fork (.leaf 0x2f8cbb1)
      (.leaf 0x247410703540c102dc0a3)) (.leaf 0x81a5f23)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x22cc8b1) (.leaf 0x139249491123f48859)) (.fork (.leaf 0x17bf31fcbf9) (.leaf
      (words [0x871fdc7e71f3c0a3, 0xcafe2bd8ae229889, 0xce9b3435fcbe82ed, 0x7cf9f3c77e9c9c6,
      0x81f206])))) (.fork (.fork (.leaf 0x4ffc8bd) (.leaf 0x778c125)) (.leaf 0x54ed527))) (.fork
      (.fork (.fork (.leaf 0x77d5df3) (.leaf 0xe4b)) (.fork (.leaf 0x206b369cd83)
      (.leaf 0x36bc8aa))) (.fork (.fork (.leaf 0x818c9c1)
      (.leaf 0x6d4db4c68718dc6348dbf317488b21688541f3c107)) (.leaf 0x1f396de5b33)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ebd3a9) (.leaf 0x8181f207781ca0316c8a0)) (.fork (.leaf 0x22f931e4c51)
      (.leaf 0x14bf2658994))) (.fork (.fork (.leaf 0x2bcc9b3)
      (.leaf 0x1b263b80d6a2edcae226cc9a1035c0c1)) (.leaf 0x67cd8b3))) (.fork (.fork (.fork
      (.leaf 0x176703ac0b7) (.leaf 0x81c5b4c6ced7b45408ea03064bb72b889b3210c7ce))
      (.leaf 0x86f4ecd)) (.fork (.fork (.leaf 0x7764ae9) (.leaf 0x3144895))
      (.leaf 0x22f377d5dd5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3154c53)
      (.leaf 0x6cd99f662d8eb635d8af3)) (.fork (.leaf 0x722cc4d) (.leaf
      (words [0xad2bd89b622e87d8, 0x4dbf36bcd8231e4b, 0x2e97805de97433af, 0x47cc9f2277d1df26,
      0x7cf9f3])))) (.fork (.fork (.leaf 0x679c84b)
      (.leaf 0x20467731c8635b0d6a3120ba72bb09b3222888822187ce)) (.leaf 0x1b235d8d759))) (.fork
      (.fork (.fork (.leaf 0x2fcc0af) (.leaf 0x1a31)) (.leaf 0x6874edd)) (.fork (.fork
      (.leaf 0x163d2bf4aad) (.leaf 0x1c8c7210ea531a8bfc2fa0bb72e98a63)) (.leaf 0x22ff72edc97))))
      (.fork (.fork (.fork (.fork (.leaf 0x63058bf) (.leaf 0x22f08b222a07f1)) (.fork
      (.leaf 0x68fcdbf) (.leaf 0x242a90a21a272a5c9e369cd5f2b889a2))) (.fork (.fork
      (.leaf 0x18a726ac987) (.leaf 0x90f8dbf)) (.leaf 0x6ccd9f3))) (.fork (.fork (.fork
      (.leaf 0x997216c7cf) (.leaf 0x6d31b4a6d21b46)) (.leaf 0x18a3538d4c5)) (.fork (.fork
      (.leaf 0x14c73014be7) (.leaf 0xaac02dc0a3)) (.leaf 0x22ff7cf5f15))))))

/-- A part of `db6_11`. -/
def db6_11_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213c84d) (.leaf 0x81ee067)) (.fork
      (.leaf 0x5dc4bf7) (.leaf 0x6368eda302898a260089b))) (.fork (.fork (.leaf 0x3efc841)
      (.leaf 0x62c40c1)) (.leaf 0x1f07541d4f3))) (.fork (.fork (.fork (.leaf 0x72c5caf)
      (.leaf 0x302898a21280cd)) (.fork (.leaf 0x1f2b36acd75) (.leaf 0x22fc3b44daf31c48aa))) (.fork
      (.fork (.leaf 0x773c9a9) (.leaf 0x86ada3a63998c86318dbf31e4c17302c0c1)) (.leaf 0x6cc5b2d))))
      (.fork (.fork (.fork (.fork (.leaf 0x3f14fc3) (.leaf 0x68019f667b19e2303484e)) (.fork
      (.leaf 0x817cc61) (.leaf 0x14d05318aa5))) (.fork (.fork (.leaf 0x81bc8af)
      (.leaf 0x35a8c182edcbad2b889b326840d5)) (.leaf 0x205f5e6d77b))) (.fork (.fork (.fork
      (.leaf 0x14f103d40a3) (.leaf
      (words [0x6326cc8bc22787ce, 0x8d6931ecc5b2bf0a, 0x278ebd36ecd7f35d, 0x67c29dca72f1ca07,
      0x7181920508119f3, 0x86f2]))) (.leaf 0x7cdceb5)) (.fork (.fork (.leaf 0x1b45)
      (.leaf 0x243286fa1bc8125f0f77cddcd72d0ec936bcc71)) (.leaf 0x7785dcd))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2fc4bef) (.leaf 0x3068c103018bb62eb0a5d)) (.fork (.leaf 0x6cdcc1b)
      (.leaf 0x22707f01fb47d9))) (.fork (.fork (.leaf 0x216c847) (.leaf 0x1f3a7c98eb32bd09b4))
      (.leaf 0x5d2d741))) (.fork (.fork (.fork (.leaf 0x90ce42f)
      (.leaf 0x81fe0713b34ebf36c0c7122ec8b022bc131)) (.leaf 0x5dc4eb7)) (.fork (.fork
      (.leaf 0x14ef2bacaa9) (.leaf 0x18a35d896075314ea2358899f)) (.leaf 0x726dc85)))) (.fork (.fork
      (.fork (.fork (.leaf 0x5de5777) (.leaf 0x7c81f167c30d732be09b8)) (.fork (.leaf 0x5decd83)
      (.leaf 0xc69))) (.fork (.fork (.leaf 0x5d4c997)
      (.leaf 0x6cb9b266c7162753a8eab35f8c182edcae92aa09b3)) (.leaf 0x205563558c1))) (.fork (.fork
      (.fork (.leaf 0x1f27049c0f5) (.leaf 0x53694d853594d4)) (.leaf 0x58f54fd)) (.fork (.fork
      (.leaf 0x4424c0b) (.leaf 0x3068c163034c052ec4a5d27009871f240c1)) (.leaf 0x21b37cb5f0d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26b49ab) (.leaf 0x5d116045310983)) (.fork
      (.leaf 0x18cd3134c03) (.leaf 0xed135d8be82edc88c1fdc0a3))) (.fork (.fork
      (.leaf 0x153d22f4827) (.leaf 0x1b1c6270ae3)) (.leaf 0x19f158dd611))) (.fork (.fork (.fork
      (.leaf 0x7ccdf2f) (.leaf 0x1275)) (.fork (.leaf 0x3914e3b) (.leaf 0x17b9))) (.fork (.fork
      (.leaf 0x2bb4a63) (.leaf 0x597411d)) (.leaf 0x771dc87)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150c54295085419504) (.leaf 0x81f1f3c77f1cbc31ec8bc)) (.fork (.leaf 0x453cd05)
      (.leaf 0x20703b44d8331c47f7))) (.fork (.fork (.leaf 0x3b049c3)
      (.leaf 0x3b80d692edcaa926cc9a0)) (.leaf 0x62d58a1))) (.fork (.fork (.fork
      (.leaf 0x18e7049c0c3) (.leaf 0x84421087f1)) (.leaf 0x22e940a5015)) (.fork (.fork
      (.leaf 0x81dcb03) (.leaf 0x6ce8bad298c91c22f885a2150139)) (.leaf 0x243d77fdddf))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x358cd61) (.leaf 0x27089b826b89a4248c7ce)) (.fork
      (.leaf 0x7754c55) (.leaf 0xee13b44c7231247f7))) (.fork (.fork (.leaf 0x1b5d2274857)
      (.leaf 0x77f9dfc3aa4d6b31c0c6a3190bad26b08b122687f01fb47d2)) (.leaf 0x5ded75d))) (.fork
      (.fork (.fork (.leaf 0xfc9033407b) (.leaf
      (words [0x4620c88281fc47d9, 0x88ae216885821288, 0x98c98322f88b822c, 0x53054c032edcae42,
      0xebf3690d833580c6, 0x81ea07177e8]))) (.leaf 0x1ca13b84ea1)) (.fork (.fork (.leaf 0x5e1cab7)
      (.leaf 0x18c062f18ba62b18a8629963e58f0d83305cbfa2f989ab)) (.leaf 0x7c3ddcf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a0c6829a086819a04) (.leaf 0x72e9cb07298e9f2b809a0)) (.fork
      (.leaf 0x727cd65) (.leaf
      (words [0xbc268891d22987c8, 0xcc652bb0ae227009, 0xe90ea13690d75357, 0x272e9cb67279c8a5,
      0x667c71f0877f1df, 0x22fd8bd6])))) (.fork (.fork (.leaf 0x19ff26fc98d)
      (.leaf 0x6ce9b1c3060bb626cc8bb)) (.leaf 0x1f0b68359f1))) (.fork (.fork (.fork
      (.leaf 0x2fec83b) (.leaf 0x43d40b7)) (.leaf 0x53554cb)) (.fork (.fork (.leaf 0x15113144be3)
      (.leaf 0x59e8dbe36e8be322b80a3)) (.leaf 0x7cfdf23))))))

/-- A part of `db6_11`. -/
def db6_11_99 : Bank ℕ :=
  .fork db6_11_97 db6_11_98

/-- A part of `db6_11`. -/
def db6_11_100 : Bank ℕ :=
  .fork db6_11_96 db6_11_99

/-- A part of `db6_11`. -/
def db6_11_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de) (.leaf 0x21b581ce04b)) (.fork
      (.leaf 0x588cbf1) (.leaf
      (words [0x6c3584aec26b00a3, 0x4eac3a88dbb35d8d, 0x3b14e45388edd3b3, 0x677a1dca54e54ee5,
      0x242886f9df])))) (.fork (.fork (.leaf 0x20a47ed) (.leaf 0x4dac0af)) (.leaf 0x1b67549d4d7)))
      (.fork (.fork (.fork (.leaf 0x6ce5b35) (.leaf 0x81fa07481a8ebd2c089c2)) (.fork
      (.leaf 0x772cd6d) (.leaf
      (words [0x1629748ae22800d5, 0x4ea135d8c71316cc, 0x7f1cae3b84ed13b2, 0xe7cf1f367c89dfe7,
      0x2fc86f206e8181f3, 0x243f909e])))) (.fork (.fork (.leaf 0x1b3b270c997)
      (.leaf 0x1df677b0ead35f0bb126f89bc22f8839)) (.leaf 0x22e968ada15)))) (.fork (.fork (.fork
      (.fork (.leaf 0x36f8dbc36e8db8) (.leaf 0x53f94f453a94e02f8c824)) (.fork (.leaf 0x7c2cc4b)
      (.leaf 0x2fe4a63))) (.fork (.fork (.leaf 0x72dc8bf)
      (.leaf 0x20788191b2631c4c1a3050c0326cc7ce)) (.leaf 0x1cbd5efd763))) (.fork (.fork (.fork
      (.leaf 0x11630494087) (.leaf
      (words [0xc026c89a2267891d, 0xd8035b0bfa2bac9, 0x3714cf3b08ec03ab, 0x654094fa53c14e65,
      0x75b590964058b962, 0x1a0362b176e5d99]))) (.leaf 0x1dcd3b34eab)) (.fork (.fork (.leaf 0x18c5)
      (.leaf 0x18bc62c18a2627977d5d6562235fcd623018bb72b84ab926ac99f)) (.leaf 0x7cf5df7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ac4aad) (.leaf 0x5d9962653989ad)) (.fork
      (.leaf 0x67b4c0f) (.leaf 0x2ec40a3))) (.fork (.fork (.leaf 0x1747210c83d)
      (.leaf 0x19f06798c0f)) (.leaf 0x1ca7599d621))) (.fork (.fork (.fork (.leaf 0x81a6065)
      (.leaf 0x1cb13a80db1)) (.leaf 0x14c9)) (.fork (.fork (.leaf 0x3f64a81)
      (.leaf 0x1f1a7c41f0635d4af2)) (.leaf 0x7c8dca5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x588561f) (.leaf 0x456114e4510d09)) (.fork (.leaf 0x53acd6b)
      (.leaf 0x81a1f2d3b44daf360c7f7))) (.fork (.fork (.leaf 0x537499f)
      (.leaf 0x1b3a3aa4d6b3060bb7298c9b3)) (.leaf 0x630d8af))) (.fork (.fork (.fork
      (.leaf 0x1b4904240d7) (.leaf 0x3018bac29749b3261c85721047f01f380c1)) (.leaf 0x22f545cd14f))
      (.fork (.fork (.leaf 0xda53194ba7) (.leaf 0x5468dbf31a8aac2474139046c0d503040b7))
      (.leaf 0x814df0f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22a48a5)
      (.leaf 0x3460d0e3410cfa2e987e7)) (.fork (.leaf 0x17a931acbfb) (.leaf
      (words [0x4e21088261f9c7d2, 0x4a5d26008be22f08, 0xfa0bb02e98aed2aa, 0x73178c543124c022,
      0xd7635b0d6231fcc6, 0xb0ea236a8d8035f8, 0x5468ee13b00eb63a, 0xa65e216665921538,
      0x18bc62e18b062997, 0xd49b1c6899a0863e, 0x67721cbb7269b706, 0x818605a8111de])))) (.fork
      (.fork (.leaf 0x4d84829) (.leaf 0x728c127)) (.leaf 0x207f54ed503))) (.fork (.fork (.fork
      (.leaf 0x779dde5) (.leaf 0x90d8edf)) (.fork (.leaf 0x8164d83)
      (.leaf 0x90ce07281a20628181f2a7c89dde7289c9e3af8daf36acd7e31bc9c0))) (.fork (.fork
      (.leaf 0x81149c3) (.leaf 0x8111c843b34dbf31f0c483068c0a2ff0ba7298c89c))
      (.leaf 0x1f256d95b33)))) (.fork (.fork (.fork (.fork (.leaf 0x4a7d29b)
      (.leaf 0x8149f127749c92314c892)) (.fork (.leaf 0x21b931e4c47)
      (.leaf 0x72f9cba72e1ca23aa8ea031ecbfc24748aa1f987c8))) (.fork (.fork (.leaf 0x22ec8a7) (.leaf
      (words [0x90222085a20f0832, 0x498722f88a822808, 0xedcba62a889b3268, 0xb3150c4a3018be42,
      0xeab35fcd7635d4c6, 0xe14e653914de3b34, 0x58e9626549150653, 0xb05e7177459e965c,
      0x9b5c68718e45ee97, 0x1f1c7c61c8d6de]))) (.leaf 0x5ee57af))) (.fork (.fork (.fork
      (.leaf 0x1667049c0af) (.leaf 0x1b4c6870c4c3124c183058bb72128843)) (.leaf 0x81dcec3)) (.fork
      (.fork (.leaf 0x72ecae1) (.leaf
      (words [0xec2b889ab226c0d7, 0x8c173038ba72bd8a, 0xb30daa35ccd6131f, 0x47279b5c632177d3,
      0xf1b7779dce7719cb, 0xca0597cb1f207c79, 0x8bba1bb81]))) (.leaf 0x22e977addd5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3130c4a3120c46) (.leaf 0x6c719dc6270ae3)) (.fork
      (.leaf 0x1b7131c4c17) (.leaf 0xee13b44d833124c1b22807f7))) (.fork (.fork
      (.leaf 0x18f522c4847) (.leaf 0x312c8be22a88a0216883c20c8828)) (.leaf 0x19f15de574b))) (.fork
      (.fork (.fork (.leaf 0x2a2c087) (.leaf 0x81fe0713b34ebf36c0c71)) (.leaf 0x636cedb)) (.fork
      (.fork (.leaf 0x16272bacaad) (.leaf 0x31ecbfc2fa0bb624748aa1f987c8)) (.leaf 0x22f372cdc95))))
      (.fork (.fork (.fork (.fork (.leaf 0x62bd8ad) (.leaf 0x90f22fc86f0db9)) (.fork
      (.leaf 0x679cd69) (.leaf
      (words [0xff266c8b222a88a4, 0xcc71319cc612e98a, 0x6bcd8335d8d6b357, 0xe72f0ed13a84dbf3,
      0x81ca0647cb9df])))) (.fork (.fork (.leaf 0x266c987) (.leaf 0x3124bb72eb413b))
      (.leaf 0x63ed8e7))) (.fork (.fork (.fork (.leaf 0x209c7cf) (.leaf 0x67b99ec67a19e6))
      (.leaf 0x5e054fb)) (.fork (.fork (.leaf 0x4f14c49) (.leaf 0x5990dab02dc0a3))
      (.leaf 0x22f37ccdf17))))))

/-- A part of `db6_11`. -/
def db6_11_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2114841) (.leaf 0x243d81fe05f)) (.fork
      (.leaf 0x5d94bfb) (.leaf
      (words [0xba22707f71f3c0a3, 0xcba72b78a6324708, 0x1e4c7131b8c5c2f8, 0xa3600d7e35b4c7a3,
      0xee13b00eb63ab0da, 0xd98b0628989c5468, 0x72698da63018ba62, 0x816a0447761ca2])))) (.fork
      (.fork (.leaf 0xedb226c7f1) (.leaf 0x5df40b7)) (.leaf 0x1dc7541d4e9))) (.fork (.fork (.fork
      (.leaf 0x7285c9b) (.leaf 0xe443410a842510087)) (.fork (.leaf 0x7c5cd77)
      (.leaf 0x90fe4338bf5dfc77e9df67779ddc7760ea935acaec26b09a9))) (.fork (.fork (.leaf 0x72d49a5)
      (.leaf 0x6de1b566d31a3a68999f036fcc7930309a9)) (.leaf 0x1cb16dc5b21)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3b4ced1) (.leaf 0x18ba62c18a66270c05)) (.fork (.leaf 0x812cc4d)
      (.leaf 0x1786597151c3b40ec62fdc8a022307f1))) (.fork (.fork (.leaf 0x8114889)
      (.leaf 0xd6b26cc7ce)) (.leaf 0x1f335ed5777))) (.fork (.fork (.fork (.leaf 0x13f904e4099)
      (.leaf 0x20713afcbb1298c9b321687ce)) (.leaf 0x7c8ceb5)) (.fork (.fork (.leaf 0x6cc4af5)
      (.leaf 0x6d31b3a5ec17925d6cdbf3018c032ff0aa9298c8a720e483020987d31f200a3))
      (.leaf 0x81fddf7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f94be3)
      (.leaf 0x216084e21107d3)) (.fork (.leaf 0x6cbcc19) (.leaf 0x175a))) (.fork (.fork
      (.leaf 0x17b322cc83d) (.leaf 0xc7e31a8bb72988922)) (.leaf 0x207759ed63d))) (.fork (.fork
      (.fork (.leaf 0x8bd62ef) (.leaf 0x22f381fe0568151deb7760ecd3aa4dbb36acae8))
      (.leaf 0x5d74ea3)) (.fork (.fork (.leaf 0x14e12b84aa5) (.leaf 0x17465d094da5314aa6))
      (.leaf 0x81f5cb7)))) (.fork (.fork (.fork (.fork (.leaf 0x5d8d761)
      (.leaf 0x7769dd07718d6b2ba09a8)) (.fork (.leaf 0x5d7cd5f) (.leaf 0xebd))) (.fork (.fork
      (.leaf 0x58ec9c3) (.leaf 0x7261b2e6ca9b2653a54da3b80c182f94bac26cc9ad))
      (.leaf 0x1f3b63e58b1))) (.fork (.fork (.fork (.leaf 0x1dfb04ec0eb) (.leaf 0xeb63ad0eb2))
      (.leaf 0x58854dd)) (.fork (.fork (.leaf 0x3f54c15) (.leaf 0x3068c162edc98024748a41fb40c1))
      (.leaf 0x21b57cbdf05)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26909a2268099e)
      (.leaf 0x2fd8bec2f88bb02e9891d)) (.fork (.leaf 0x62ecc01) (.leaf 0x1f200a3))) (.fork (.fork
      (.leaf 0x151b226c823) (.leaf 0x12ac45b08b3)) (.leaf 0x19e3588d60f))) (.fork (.fork (.fork
      (.leaf 0x7c85f1f) (.leaf 0xf3)) (.fork (.leaf 0x90dcdb9) (.leaf 0x21a3))) (.fork (.fork
      (.leaf 0xbef2acca63) (.leaf 0x26d89b4)) (.leaf 0x21ab6da5b4b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53d54f3) (.leaf 0x206c7cb1dec72b0c73)) (.fork (.leaf 0xff335cccfb)
      (.leaf 0x81c1f227788ed136bcd8335d4c7131987f7))) (.fork (.fork (.leaf 0x35b49ad) (.leaf
      (words [0xde2ab49b3261c832, 0xbb72e98afe2bdca, 0x150c4c3060c062fa, 0x73b84d7535b0c5e3,
      0x8b0627162453614c, 0x79c986ce9b346c99, 0x81da066816204472, 0xfc86f21a281fa078, 0x22])))
      (.leaf 0x6d258c9))) (.fork (.fork (.fork (.leaf 0x18bd03f40c1) (.leaf 0x1ca17220d652b88ae0))
      (.leaf 0x14d73f6cfa9)) (.fork (.fork (.leaf 0x815cb03) (.leaf 0x2eb4987247085a1f3c0d5))
      (.leaf 0x243577d5ddd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3400cfe33f0cfa)
      (.leaf 0x6dc1a3063c0db0)) (.fork (.leaf 0x72fcc7d) (.leaf
      (words [0xa5298c9b526507d8, 0x8c66306cbfa2ec4a, 0x6e0daf3608c7231a, 0xa5ee14d83b08ec03,
      0xb3063c18e662d18a, 0xd9dec7289b786ce1, 0x81da0627cb1f2277, 0x2078])))) (.fork (.fork
      (.leaf 0x1b47221c855) (.leaf 0x20548111f047731dc47261c843600d6c35a4d603150c532e9c894))
      (.leaf 0x1b755ec575b))) (.fork (.fork (.fork (.leaf 0x3b8411d)
      (.leaf 0x20716cf0ebf36c0c71305cc063010bb722c485a215884a21187e6)) (.leaf 0x1c853b1cea5))
      (.fork (.fork (.leaf 0x17792bd4abd) (.leaf 0x5e0177d3afcc062eb09ab)) (.leaf 0x72e5caf))))
      (.fork (.fork (.fork (.fork (.leaf 0x19f867d99f467c99f0) (.leaf 0x63e18ee6390980)) (.fork
      (.leaf 0x7254d63) (.leaf 0x90fe2fd77e9df67779dca35acaec26b09aa))) (.fork (.fork
      (.leaf 0x19e1268498d) (.leaf 0xeab3060bb626cc7e7)) (.leaf 0x1deb689d9ef))) (.fork (.fork
      (.fork (.leaf 0x2b7c7d3) (.leaf 0x3f040c1)) (.leaf 0x18c353fd4c7)) (.fork (.fork
      (.leaf 0x5404be7) (.leaf 0x243d8bfdcbd7228d612b889a2)) (.leaf 0x243f7cf5f1f))))))

/-- A part of `db6_11`. -/
def db6_11_103 : Bank ℕ :=
  .fork db6_11_101 db6_11_102

/-- A part of `db6_11`. -/
def db6_11_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fd87f0) (.leaf 0x22f381ce057)) (.fork
      (.leaf 0x16653194bed) (.leaf 0x36ecbe82eb4a6324747f71f200a3))) (.fork (.fork
      (.leaf 0xdbf22ec7ed) (.leaf 0x544c0a5)) (.leaf 0x1ca354ad4e3))) (.fork (.fork (.fork
      (.leaf 0x6da5b65) (.leaf 0x90f243290a0edb)) (.fork (.leaf 0x1de936acd6d) (.leaf
      (words [0xc026f08bc22b88a8, 0xcc713120bf82e989, 0x270ea135d4d6b31e, 0xe7771cbc72b9c9e7,
      0x6e8189f1e7c71dd, 0xce2e586ee07c81ca, 0x243d90d62ff8b])))) (.fork (.fork (.leaf 0x26fc9a1)
      (.leaf 0x1b1d2168854)) (.leaf 0x6cd5b21)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ae0eb63ad0eb2) (.leaf 0x5df17725da175e2fdc836)) (.fork (.leaf 0x7ca4c6b)
      (.leaf 0x5d040c1))) (.fork (.fork (.leaf 0x77fc8bf) (.leaf 0x31909b31fc07ce))
      (.leaf 0x1de55e95769))) (.fork (.fork (.fork (.leaf 0x12a30494091)
      (.leaf 0x81c4ecd3afcbb7298c9b321687ce)) (.leaf 0x77dceab)) (.fork (.fork (.leaf 0x6804b01)
      (.leaf 0x6c70d623580ae3)) (.leaf 0x8185dd9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bb4aeb) (.leaf 0x5e216485420ec8)) (.fork (.leaf 0x1a27319cc0d) (.leaf 0x10f5)))
      (.fork (.fork (.leaf 0x5de483d) (.leaf 0x129c4a20d112a40950)) (.leaf 0x1dfd59f562d))) (.fork
      (.fork (.fork (.leaf 0x81f607b) (.leaf 0x2aa00b9)) (.leaf 0x1617)) (.fork (.fork
      (.leaf 0x4a3ca8f) (.leaf
      (words [0xf01f60139049c0d5, 0x859215885420f07, 0x6508bc22c88a7227, 0xd2ec4abd298c9962,
      0xdb831e8c0a300cbf, 0x1961854f94d83b68, 0x6d69b1c68217585d, 0x90c9b7c6d99b60])))
      (.leaf 0x812dc85)))) (.fork (.fork (.fork (.fork (.leaf 0x599d665) (.leaf 0x6871a12682098c))
      (.fork (.leaf 0x58acd6b) (.leaf 0xdaf22a87f7))) (.fork (.fork (.leaf 0x1505) (.leaf
      (words [0xbe26cc99a247485a, 0xc4a2edcae92b889, 0x600d6b3588c7b318, 0xc72618a26270ee03,
      0x7789dc]))) (.leaf 0x1f0b632d8b7))) (.fork (.fork (.fork (.leaf 0x1c9b046c0df)
      (.leaf 0x9b626d09b2)) (.leaf 0x243f4af529f)) (.fork (.fork (.leaf 0x3adcbb7)
      (.leaf 0xc1b2ab098a24700d503040a3)) (.leaf 0x81e5f39)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x248891c) (.leaf 0x4f6929a456901a316889b)) (.fork (.leaf 0x628cc05) (.leaf
      (words [0xe226b09a222a089c, 0xd61319cc5b2bb0a, 0xaacdba36bcd7d35b, 0xc812df0f77f8ec93,
      0x1bc81ca07081a205, 0x90aa])))) (.fork (.fork (.leaf 0x14d52154823) (.leaf 0x7c8c125))
      (.leaf 0x5df563d))) (.fork (.fork (.fork (.leaf 0x7c25f07) (.leaf 0xe55)) (.fork
      (.leaf 0x207f36fcd7f) (.leaf 0x3b44daa))) (.fork (.fork (.leaf 0x81dc9c3)
      (.leaf 0x1a1c3b20ec636fcc0b2ec4a6322f085a215083c20d87d9041c0c1)) (.leaf 0x205b6d75b3b))))
      (.fork (.fork (.fork (.fork (.leaf 0x14d053394cc53294c8) (.leaf 0x8199f267799ca631948a6))
      (.fork (.leaf 0x31bcc65) (.leaf 0x90f242886f207e81f20547cb5dfa77e0edd36ecc7b314c8be22507f7)))
      (.fork (.fork (.leaf 0xc03261c923) (.leaf
      (words [0xe82edca5d26cc9a1, 0x8c543130c183018b, 0x298ee13af8d75317, 0xe81e204972799e66,
      0x22fc86f207]))) (.leaf 0x6ca58a7))) (.fork (.fork (.fork (.leaf 0x1793044c0b9)
      (.leaf 0x207281b9b2e6c98ebf3060bb62c00afe2bf0a5d26f099421087ce)) (.leaf 0x90dcedd)) (.fork
      (.fork (.leaf 0x7c14af5) (.leaf
      (words [0xb02e98aa929887e7, 0x8c543124bec2f94b, 0xe98fa23e80eda317, 0x489922043990e03,
      0x64854693664d8936, 0x5e6d7925e21]))) (.leaf 0x22fd77f5dd5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x319cc65) (.leaf 0x6cf99fe62f8ebe35f8aff)) (.fork (.leaf 0x727cc61)
      (.leaf 0x242f81d8ee13b44ec23b00da7360cc7231247f7))) (.fork (.fork (.leaf 0x1a3b22ec84d)
      (.leaf
      (words [0xfe2bd89be26d88a8, 0xea236acd7f3194a, 0xb34ec03af0eb63ab, 0x481c20677761dc43,
      0x8bfe07a81da07]))) (.leaf 0x1b275db575b))) (.fork (.fork (.fork (.leaf 0x31ac127)
      (.leaf 0x20716db8db031c4c063010bb12bd8ae222f08b122a085a2150125)) (.leaf 0x6cc4eb3)) (.fork
      (.fork (.leaf 0x5d64abb) (.leaf 0x1cbe72e9cb87288eaa3a80c7b2ff0be824748aa1f987c8))
      (.leaf 0x243572c5ca1)))) (.fork (.fork (.fork (.fork (.leaf 0x63858dd)
      (.leaf 0x31e0c6e3190bb7297091c)) (.fork (.leaf 0x6cecd7f) (.leaf
      (words [0x22b88a5d21580d5, 0x8d8335d8c162e98b, 0xca9b2067c19e7629, 0x281aa0628131b386,
      0x21a])))) (.fork (.fork (.leaf 0x18b926d4987) (.leaf 0x3aacd6b2ed89b3)) (.leaf 0x67c59e3)))
      (.fork (.fork (.fork (.leaf 0x29fc7d9) (.leaf 0x7c59f147c41f0e)) (.leaf 0x18af539d4c5))
      (.fork (.fork (.leaf 0x5394be7) (.leaf 0xbe82e98aa9298c91c)) (.leaf 0x242f7cbdf1b))))))

/-- A part of `db6_11`. -/
def db6_11_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2224887) (.leaf 0x90ae1ab)) (.fork
      (.leaf 0x5e0cbfb) (.leaf 0x242a90a22f88bb8ed43b44da7))) (.fork (.fork (.leaf 0x452c88b)
      (.leaf 0x689c127)) (.leaf 0x1f3d54e54f1))) (.fork (.fork (.fork (.leaf 0x72f5cbb)
      (.leaf 0x3b30c4c2230107)) (.fork (.leaf 0x1f3736fcd75) (.leaf 0x1b5b6870edc03540c3))) (.fork
      (.fork (.leaf 0x77dc9ab) (.leaf 0xdbf31f8c7c305cc0d3018c012618846)) (.leaf 0x1ddb6d85b27))))
      (.fork (.fork (.fork (.fork (.leaf 0x40d502f) (.leaf 0x6cf9b346ca9b20305c856)) (.fork
      (.leaf 0x81d4c73) (.leaf 0x5dc97682fdc836))) (.fork (.fork (.leaf 0x21b522c488d)
      (.leaf 0x7260ee02eb0ae226cc842)) (.leaf 0x20735ed5781))) (.fork (.fork (.fork
      (.leaf 0x151d04740a5) (.leaf 0x81e5f3a7ce1f367c65de8775dcbe72f0ecd3aacdbb31e4aec22f07ce))
      (.leaf 0x20533b4cebf)) (.fork (.fork (.leaf 0x721cadf)
      (.leaf 0x63718da3b70eda3058a6324740d7)) (.leaf 0x21ab779ddcd))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x300cc01) (.leaf 0x53494c852f8aa7)) (.fork (.leaf 0x1b493124c17)
      (.leaf 0xc4929887f7))) (.fork (.fork (.leaf 0x62c4841) (.leaf 0x3968d1a2a6895a))
      (.leaf 0x18c35e0d743))) (.fork (.fork (.fork (.leaf 0x211c0c3)
      (.leaf 0x207f81c4ecd3afcdb031c48b022b8131)) (.leaf 0x5e34ecd)) (.fork (.fork
      (.leaf 0x14fb2bfcaa9) (.leaf 0x1b386cd9776583d4c53ad8d762bcc9b5)) (.leaf 0x21a972a5c8b))))
      (.fork (.fork (.fork (.fork (.leaf 0x5e4d791) (.leaf 0x817a0548128d7d2c009c0)) (.fork
      (.leaf 0x6294d65) (.leaf 0x89f))) (.fork (.fork (.leaf 0x5d9c9ab)
      (.leaf 0x90fdf3b7c70d8035b0d6231f8c4a3068bfc2fc89b3)) (.leaf 0x206b63a58c1))) (.fork (.fork
      (.fork (.leaf 0x206504940fd) (.leaf 0x59a96685999664)) (.leaf 0x5d854e1)) (.fork (.fork
      (.leaf 0x4884be3) (.leaf 0xc022eb4aac2aa0aa3247083c1f240a3)) (.leaf 0x22e97c8df11))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x270c9bf) (.leaf 0x5d6961a5368995)) (.fork
      (.leaf 0x18e53194c01) (.leaf 0x8ba8ed12fa0bb71fdc0a3))) (.fork (.fork (.leaf 0x589c82d)
      (.leaf 0x1b3a62e8b01)) (.leaf 0x1b2f589d615))) (.fork (.fork (.fork (.leaf 0x7cfdf3d)
      (.leaf 0xea)) (.fork (.leaf 0x393ce45) (.leaf 0x8a9))) (.fork (.fork (.leaf 0x358cae5)
      (.leaf 0x12384890e503440951)) (.leaf 0x777dc99)))) (.fork (.fork (.fork (.fork
      (.leaf 0x54a5527) (.leaf 0x227889422287e7)) (.fork (.leaf 0x13ab35acd1b)
      (.leaf 0x81c1f223b44daf31c47f7))) (.fork (.fork (.leaf 0x40dc941)
      (.leaf 0x1f196348ec63ad4c48305cba7)) (.leaf 0x1c8d632d8a3))) (.fork (.fork (.fork
      (.leaf 0x19fb03f40cd) (.leaf 0x7281c9e72618a1318498c261c8a0226885721347f7))
      (.leaf 0x4fdd179)) (.fork (.fork (.leaf 0x2ec4ba7) (.leaf 0x24707f704e412503540c1))
      (.leaf 0x77b5deb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x35d4d73)
      (.leaf 0xd8035d8d6c3588ba7)) (.fork (.leaf 0x778cc67)
      (.leaf 0x243290a21be86ca0547cd5df77250edd36ecdaf314c894))) (.fork (.fork
      (.leaf 0x1b7122c4857) (.leaf 0x1b2731909b31fc07ce)) (.leaf 0x1c915e4d75d))) (.fork (.fork
      (.fork (.leaf 0x102d04c407b) (.leaf 0x81c4ecd3afcdb031c4c062edca6322c485a))
      (.leaf 0x72ccea3)) (.fork (.fork (.leaf 0x6274ae1) (.leaf 0x5d2d7465d10ab9))
      (.leaf 0x7c7ddd9)))) (.fork (.fork (.fork (.fork (.leaf 0x68ada27)
      (.leaf 0x77f1df277a0ea92bb09ac)) (.fork (.leaf 0x1ca736acd65)
      (.leaf 0x22fc81e9de87781dde7278ed13a84daf357cc7a31c4aec2b88994))) (.fork (.fork
      (.leaf 0x1b2726ac995) (.leaf 0x77897b03aa8c182ec49b322f88bc22e88a8216883c20c87e7))
      (.leaf 0x1f3d68fd9f7))) (.fork (.fork (.fork (.leaf 0x306c859) (.leaf 0x458c125))
      (.leaf 0x19f753dd4cf)) (.fork (.fork (.leaf 0x152931a4be7) (.leaf 0x72cd7b05eb9763))
      (.leaf 0x7cddf35))))))

/-- A part of `db6_11`. -/
def db6_11_106 : Bank ℕ :=
  .fork db6_11_104 db6_11_105

/-- A part of `db6_11`. -/
def db6_11_107 : Bank ℕ :=
  .fork db6_11_103 db6_11_106

/-- A part of `db6_11`. -/
def db6_11_108 : Bank ℕ :=
  .fork db6_11_100 db6_11_107

/-- A part of `db6_11`. -/
def db6_11_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0x21ab819e04d)) (.fork
      (.leaf 0x16013004bed) (.leaf
      (words [0x6c30049a92600844, 0x962c53b94c73ab0d, 0x3318c663018b658b, 0xc6d49a3a68e19e66,
      0xdfa77d9deb7235b5, 0x1])))) (.fork (.fork (.leaf 0x33fc7ed) (.leaf 0x4a8c125))
      (.leaf 0x1b43540d4d7))) (.fork (.fork (.fork (.leaf 0x1b386cd9b346cc9b30)
      (.leaf 0x7cd9f2c7c88eb7)) (.fork (.leaf 0x35ccd69)
      (.leaf 0x22fc8178ed13a80daf357cc7a31c48aa))) (.fork (.fork (.leaf 0x1b3726dc99b)
      (.leaf 0x161d)) (.leaf 0x21ab68ada09)))) (.fork (.fork (.fork (.fork (.leaf 0x36acda5)
      (.leaf 0x4ef13b24ea139e)) (.fork (.leaf 0x77f4c7f)
      (.leaf 0xed13b34ec236bcd8331c48941fdc7ed))) (.fork (.fork (.leaf 0x728c8a7)
      (.leaf 0x20787ce1df872e0c7e31e88b8)) (.leaf 0x1cbd5ee575d))) (.fork (.fork (.fork
      (.leaf 0x1145041c087) (.leaf 0x72c1cac3b34ea526c88b01fc07ed)) (.leaf 0x1dc73b1cea9)) (.fork
      (.fork (.leaf 0x62ecafd) (.leaf 0x6c817605d48d5f2b909a4)) (.leaf 0x7cd5ded))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2aa4aa3) (.leaf 0x5db962e53b8eae35b89a9)) (.fork
      (.leaf 0x678cc0f) (.leaf 0x90a22ea8ba207c81ca05e7c79f0f7784ed13b34dbb31f8c7c31c4c5d22787f7)))
      (.fork (.fork (.leaf 0x166922ac831) (.leaf 0x67f99e0302c84c)) (.leaf 0x58e5625))) (.fork
      (.fork (.fork (.leaf 0x817e05d) (.leaf 0x7738ed13aa8c5e3128ba7)) (.leaf 0x4fa4e5f)) (.fork
      (.fork (.leaf 0x2a7ca81) (.leaf 0x58f96202fc482e)) (.leaf 0x7c65c9b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5865615) (.leaf 0x406100e4010cff)) (.fork (.leaf 0x5384d61)
      (.leaf 0x3b44daf31c87f7))) (.fork (.fork (.leaf 0x52fc983)
      (.leaf 0x22fd8bd60688154ebf2c009c0)) (.leaf 0x62c58ad))) (.fork (.fork (.fork
      (.leaf 0x1b3503d40d7) (.leaf 0x62749a1)) (.leaf 0x21b345cd14d)) (.fork (.fork
      (.leaf 0x3604bad) (.leaf 0x6ce99e63058bfa2f98bb12ab09b52628986216883c1f240d503040a3))
      (.leaf 0x811df07)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489b)
      (.leaf 0x90de425)) (.fork (.leaf 0x179d3174bf9) (.leaf
      (words [0xf22ba0a5d22907d2, 0xcd8035f0c672bfca, 0x3018bc3b44ec0360, 0x27c91de468019fc6,
      0x22f381f205])))) (.fork (.fork (.leaf 0x4a54895) (.leaf 0x7214109)) (.leaf 0x207154d5503)))
      (.fork (.fork (.fork (.leaf 0x7785ddb) (.leaf 0x8bb0db3)) (.fork (.leaf 0x8154d83)
      (.leaf 0x243f90cdca8727d79b3a84ae2))) (.fork (.fork (.leaf 0x7cdc9b5)
      (.leaf 0x3b34bfc2fd8a6322707f11fb47d9)) (.leaf 0x6cedb31)))) (.fork (.fork (.fork (.fork
      (.leaf 0x128c4a292884a19284) (.leaf 0x8119f067719c863134886)) (.fork (.leaf 0x21ab31a4c4b)
      (.leaf 0x90fd7b85e695265420aa4))) (.fork (.fork (.leaf 0x243522c48a1)
      (.leaf 0x17ba59e952436f8dbc36e8be32a888ae)) (.leaf 0x243f5ef579f))) (.fork (.fork (.fork
      (.leaf 0x163b03f40af) (.leaf 0x7771dd87738d6d)) (.leaf 0x81d4ec1)) (.fork (.fork
      (.leaf 0x728cae5) (.leaf 0x22f386d5cb37278d612b889a2)) (.leaf 0x7775dcf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x306cc15) (.leaf 0x6c819e06280ea03580adf)) (.fork
      (.leaf 0x1b67319cc17) (.leaf 0x207a7cf9f347cc9f2277d1df236fcdaf35fcc792eb4af626d88ba)))
      (.fork (.fork (.leaf 0x18dd2274843) (.leaf 0x8bce1af77d1dec7739dc7)) (.leaf 0x19e75dad74b)))
      (.fork (.fork (.fork (.leaf 0x26440cd) (.leaf 0x81fe0713b34ebf36c0dab31c4bb7))
      (.leaf 0x62ecec3)) (.fork (.fork (.leaf 0x5824aad) (.leaf 0x207c81ca0683b08ec02c009c0))
      (.leaf 0x22e972a5c95)))) (.fork (.fork (.fork (.fork (.leaf 0x628d8a1)
      (.leaf 0x90d22f486d0daf)) (.fork (.leaf 0x63ecdbb) (.leaf
      (words [0xa622e48aa229885a, 0x8c7931c4c673018b, 0x6bcd8335d8d6c358, 0x47279c983b44dbf3,
      0xf267c79de67779dc, 0x24278bf9])))) (.fork (.fork (.leaf 0x17a3)
      (.leaf 0x243f72e9cb83aacd6b3060bb72ba4ae52aa49b3)) (.leaf 0x21bb63ed8c9))) (.fork (.fork
      (.fork (.leaf 0x4e412f) (.leaf 0x63a98e863998e4)) (.leaf 0x5ded501)) (.fork (.fork
      (.leaf 0x4dd4bf9) (.leaf 0x1fdc7c802dc0a3)) (.leaf 0x22f37ccdf15))))))

/-- A part of `db6_11`. -/
def db6_11_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20ec839) (.leaf 0x243381ce061)) (.fork
      (.leaf 0x175b3064bfb) (.leaf 0x205a7c81dd87268d7635b4c5e316cc532e9caf626d889a))) (.fork
      (.fork (.leaf 0xec7221c7f1) (.leaf 0x5d9c0b7)) (.leaf 0x53fd4eb))) (.fork (.fork (.fork
      (.leaf 0x725dc91) (.leaf 0x2ec0ba6297091c)) (.fork (.leaf 0x7c34d77)
      (.leaf 0x22fd8179dde5e6cedd3a84daf3608c71))) (.fork (.fork (.leaf 0x729c9a1)
      (.leaf 0x86ee07b68eda1c6780c0d)) (.leaf 0x1ca96d95b1d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b24ec7) (.leaf 0x62f18b262a189e300c840)) (.fork (.leaf 0x8114c47)
      (.leaf 0x549c127))) (.fork (.fork (.leaf 0x7cdc8b9) (.leaf 0x18f031c8c652e9c8ae))
      (.leaf 0x1f255e95773))) (.fork (.fork (.fork (.leaf 0x13db046c099)
      (.leaf 0x243d8179f3f77b5c9e3b34c60317889e)) (.leaf 0x1f193b6ceb5)) (.fork (.fork
      (.leaf 0x6c8cae5) (.leaf 0x21587f01f647c8)) (.leaf 0x81d5df5))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2eb4ba7) (.leaf 0x5ef967e54f8dbe)) (.fork (.leaf 0x6c8cc1b) (.leaf 0x1759)))
      (.fork (.fork (.leaf 0x17a52294837) (.leaf 0x20588110d81)) (.leaf 0x2059597563d))) (.fork
      (.fork (.fork (.leaf 0x8bae2e5)
      (.leaf 0x24288ba207f8111f3f77d5cb57260ecd36ecdaf2edca5d22ac8942228888)) (.leaf 0x5974edd))
      (.fork (.fork (.leaf 0x52fcaa9) (.leaf 0x150053d94ec5388be82f98826)) (.leaf 0x81d5cb5))))
      (.fork (.fork (.fork (.fork (.leaf 0x5d65753) (.leaf 0x7769dd07718d692ba09a8)) (.fork
      (.leaf 0x1749) (.leaf 0x7e7))) (.fork (.fork (.leaf 0x58bc9ad) (.leaf 0x175858614d82668998))
      (.leaf 0x1f3363d58b1))) (.fork (.fork (.fork (.leaf 0x1de304940eb) (.leaf 0xdb236c0dae))
      (.leaf 0x4fbd3e5)) (.fork (.fork (.leaf 0x3e84be5) (.leaf 0xbfc2ab091d20f07e702dc0a3))
      (.leaf 0x21a97ca5f0d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26689982658994)
      (.leaf 0x20d882c20887f01f987cf)) (.fork (.leaf 0x62dcc05)
      (.leaf 0x548151a54455093b40c603170be92224826))) (.fork (.fork (.leaf 0x15092224825)
      (.leaf 0x4ed0ff4)) (.leaf 0x18c15905605))) (.fork (.fork (.fork (.leaf 0x7c7df1b)
      (.leaf 0xff)) (.fork (.leaf 0x8bf4dbd) (.leaf 0x36a88aa))) (.fork (.fork (.leaf 0xbe32a8ca5d)
      (.leaf 0x17b85d6174e5d10dbf2ae88b922c48a720907d3)) (.leaf 0x20796dedb3b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53b54eb) (.leaf 0x81b9f2e77b9cae31c48ae)) (.fork (.leaf 0x3444cfd)
      (.leaf 0xed13b347f7))) (.fork (.fork (.leaf 0x31ac923)
      (.leaf 0x6cfdb2f67c562d589160453694d82fbcaad265c832)) (.leaf 0x6cfd8bf))) (.fork (.fork
      (.fork (.leaf 0x18a703ac0c1) (.leaf 0x20713b34c1926cc98b21087ce)) (.leaf 0x4e5cfd7)) (.fork
      (.fork (.leaf 0x811cafd) (.leaf
      (words [0x5721047e71f487c8, 0xc8a0227088c22288, 0x54894822e48b1229, 0x72e98a922a209802,
      0xc163018bfc2fa0bb, 0xa8c533130c4a3068, 0x369cd7335acc7231, 0x5c3948e4838f8daf,
      0x8fa03b30eca3b18e, 0x9591164010fa63e8, 0x74f113664d893604, 0x2fc86f18da5e494d, 0x90aa])))
      (.leaf 0x243577bddd9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f4c79)
      (.leaf 0x6d81a206380ee0)) (.fork (.leaf 0x72dcc7b)
      (.leaf 0x81e20627c99f227289b6562a8ec23b00daf3608d8031a4afc2b78a63))) (.fork (.fork
      (.leaf 0x6cf4855) (.leaf 0x22fd7c39dcd62b98a654c54e6531cea92e9caec26b08be228084620a07f7))
      (.leaf 0x1b575e4d75b))) (.fork (.fork (.fork (.leaf 0x3abc0eb) (.leaf 0x1b205d817523a94d5f))
      (.leaf 0x1c853b34e9f)) (.fork (.fork (.leaf 0x17712bd4ab7)
      (.leaf 0x243681da060816a05836fcd8035f0aff)) (.leaf 0x72fdca3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x678d9e1) (.leaf 0x59f967459a8ab2)) (.fork (.leaf 0x722cd63)
      (.leaf 0x22fc819a05e8162054812a0447778ed136bcd7e3590c7b31c49c0))) (.fork (.fork
      (.leaf 0x63c4983) (.leaf 0x1f3c7ca0eab2ed8af626cc7e7)) (.leaf 0x67f59e7))) (.fork (.fork
      (.fork (.leaf 0xabd20e47d9) (.leaf 0x243e90f2436)) (.leaf 0x18bb53f54c7)) (.fork (.fork
      (.leaf 0x53e4be7) (.leaf 0xbe62f8cbad298c91d20b482620900a3)) (.leaf 0x24377cfdf1f))))))

/-- A part of `db6_11`. -/
def db6_11_111 : Bank ℕ :=
  .fork db6_11_109 db6_11_110

/-- A part of `db6_11`. -/
def db6_11_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f607d2) (.leaf 0x22ef81be051)) (.fork
      (.leaf 0x1647311cbed) (.leaf 0x77d9de8597150c3b34dbb35d8d6c3584c4d2f9caec26b00a3))) (.fork
      (.fork (.leaf 0xdab229c7ed) (.leaf 0x53c40a3)) (.leaf 0x1c93544d4e1))) (.fork (.fork (.fork
      (.leaf 0x1b606d79b5c6d69b58) (.leaf 0x8bf22f28ba0ed1)) (.fork (.leaf 0x1de53694d69) (.leaf
      (words [0xe226f091d22b87c8, 0x4c603128c062bb0a, 0xee4ecd3a84d5f31c, 0xe7291c9e7271c985,
      0xdde7771dd872f5ca, 0xfe1ab81b9f2a7c89, 0x243d8b])))) (.fork (.fork (.leaf 0x6dc4997)
      (.leaf 0xeab26cc92321687e6)) (.leaf 0x6cbdb1d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ab8eac3aa8ea8) (.leaf 0x590163658b16222fbc830)) (.fork (.leaf 0x7c8cc65)
      (.leaf 0x6dfd7bb))) (.fork (.fork (.leaf 0x77b48af) (.leaf
      (words [0x32bd49ab22f0846, 0x8eac35d8d6c31e4c, 0xdb167a59e14be3ad, 0xa68e18c262b58a45,
      0x81f1cbc6cd9a3]))) (.leaf 0x1dc75e1d769))) (.fork (.fork (.fork (.leaf 0x1285041c091)
      (.leaf 0x724978c5e0177e5de8abc227483d)) (.leaf 0x77b4ea9)) (.fork (.fork (.leaf 0x67c4af3)
      (.leaf 0x17805df575935fcd622edcade26ac0c1)) (.leaf 0x8165ddf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2b94ae3) (.leaf 0x5df163c53f0ebc35f09bf)) (.fork (.leaf 0x1a1d3174c0d)
      (.leaf 0x14dd))) (.fork (.fork (.leaf 0x5dc4837) (.leaf 0x10184010cff))
      (.leaf 0x1dc9591d627))) (.fork (.fork (.fork (.leaf 0x81f6077)
      (.leaf 0x81fe0717cd5dcd3b34ebf36c0c7122c0131)) (.leaf 0x541cec7)) (.fork (.fork
      (.leaf 0x453ca85) (.leaf 0x1f2377b1b266298c7e31e8c692bd89ac22e0139)) (.leaf 0x7cfdcbf))))
      (.fork (.fork (.fork (.fork (.leaf 0x164c59296485919644) (.leaf 0x5e717925e20ab8)) (.fork
      (.leaf 0x1613) (.leaf 0xed131c87f7))) (.fork (.fork (.leaf 0x53ec9c3)
      (.leaf 0x1b2f6c719f13af8d7e2b789b3)) (.leaf 0x62ed8b5))) (.fork (.fork (.fork
      (.leaf 0x1c8504240df) (.leaf 0x9482518944)) (.leaf 0x21bb4aed289)) (.fork (.fork
      (.leaf 0x3044bb7) (.leaf 0x2ab098d24707f7041c0d503040a3)) (.leaf 0x81ddf37)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x22fc8b9) (.leaf 0x13c44a11144401088b)) (.fork
      (.leaf 0x305cc03) (.leaf 0x2fa07f71f200a3))) (.fork (.fork (.leaf 0x14c72114827)
      (.leaf 0x7c14107)) (.leaf 0x5d9d62d))) (.fork (.fork (.fork (.leaf 0x77fddf9) (.leaf 0x90))
      (.fork (.leaf 0x207736fcd7d) (.leaf 0xee136a8c7122a8838))) (.fork (.fork (.leaf 0x81d49c3)
      (.leaf 0x21bb86acdbf3124c0a2ec489d213884a)) (.leaf 0x20516d4db3b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4fd53ef) (.leaf 0x8181f207781ca031748a0)) (.fork (.leaf 0x242f31bcc5b)
      (.leaf 0x63c57b1))) (.fork (.fork (.leaf 0x2f9c923)
      (.leaf 0x81fa07881da0675e9966654f9538540cd7f)) (.leaf 0x6c7589f))) (.fork (.fork (.fork
      (.leaf 0x177d03f40b7) (.leaf 0x18d3314cc063000986)) (.leaf 0x8bcced5)) (.fork (.fork
      (.leaf 0x77b4ae9) (.leaf
      (words [0x9e226c8411f9c0c1, 0x8980254894822b88, 0xfa0bb72bd4aa2298, 0x331e8c783168c052,
      0xed13948e4836a8d7, 0x50fd23e98fa23e80, 0x4581158452101a3f, 0x624d812a04a61288,
      0xd4c44f693944d993, 0x99960454e1513535, 0xa628989d5e997445, 0xb7063e18de634d8c, 0x1])))
      (.leaf 0x22fd77e5dcf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3184c5b)
      (.leaf 0x6ce19f862e0eb835e0af5)) (.fork (.leaf 0x7264c5b)
      (.leaf 0x62e97805d0ced13b08ec03af8d832a947d8))) (.fork (.fork (.leaf 0x1a1b226c84b)
      (.leaf 0x31909b3215c7f01f380d4)) (.leaf 0x1b255d8575b))) (.fork (.fork (.fork
      (.leaf 0x306c0d7) (.leaf 0x19eb)) (.leaf 0x6c94ea5)) (.fork (.fork (.leaf 0x5994aad)
      (.leaf 0x7cadb7a6d98d7231f8c7c31c8c173034c06300484604940c0)) (.leaf 0x243372cdc9f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x18d663518d263418ce) (.leaf 0x31e0c6e3190bb1297091c)) (.fork
      (.leaf 0x6c9cd6b) (.leaf 0x7279c986de18d26320ee136e0c792fdcba62b8ca5d26508aa22307d9))) (.fork
      (.fork (.leaf 0x18b126cc983) (.leaf 0x2bc8ae42b78a63)) (.leaf 0x6d95a25))) (.fork (.fork
      (.fork (.leaf 0x22347cf) (.leaf 0x7259c947249c90)) (.leaf 0x18a3538d4c7)) (.fork (.fork
      (.leaf 0x14d7305cbe5) (.leaf 0x2fa0bad2ab091d22a07d31f3c0a3)) (.leaf 0x24277c8df1b))))))

/-- A part of `db6_11`. -/
def db6_11_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x216c855) (.leaf 0x81de071)) (.fork
      (.leaf 0x5ddcbfd) (.leaf
      (words [0xa5226c84421087e7, 0x8c063008a5d26008, 0x69cd8035d8d6c358, 0x66278ee13ad8eac3,
      0x8da62f18b862c18a, 0x79b3a6ca9b1c6395, 0x8689dde7761ca272, 0x242a])))) (.fork (.fork
      (.leaf 0x405c895) (.leaf 0x634c0c3)) (.leaf 0x1f2554954f3))) (.fork (.fork (.fork
      (.leaf 0x1cbe72f1cba72e1cb6) (.leaf 0xea835a0ae826a00eb)) (.fork (.leaf 0x1f2d36bcd75)
      (.leaf 0x8bf605877f1df277bdde07711c983b44ea136bcd8231c4c60))) (.fork (.fork (.leaf 0x779c9ab)
      (.leaf 0xecd36fcc0b2edca63)) (.leaf 0x6d0db2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3fbcfe9) (.leaf 0x6cf9b346ca9b203054856)) (.fork (.leaf 0x81a4c69)
      (.leaf 0x5de17765dd1772))) (.fork (.fork (.leaf 0x2244887)
      (.leaf 0x20447c11dd87261c843b80c542eb089c)) (.leaf 0x206f5ec577b))) (.fork (.fork (.fork
      (.leaf 0x1507041c0a3) (.leaf 0x24287cfdf337c7cedd)) (.leaf 0x204d3b34ebf)) (.fork (.fork
      (.leaf 0x2ba4adf) (.leaf 0x243281520527c5ddf57775dc57254ed13b00ebe31c4c6e22c889b))
      (.leaf 0x21a977addcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fecbf9)
      (.leaf 0x4e5938c4e08e5a3468a9b)) (.fork (.leaf 0x6d0cc19) (.leaf 0x3b44a621fdc7e7))) (.fork
      (.fork (.leaf 0x629c841) (.leaf 0xc7e31a8c603130c1a3018bfc2fc8be8)) (.leaf 0x18a75da5743)))
      (.fork (.fork (.fork (.leaf 0x90fe43d) (.leaf 0x207f81c4ecd3afcdb031c48b01fdc131))
      (.leaf 0x5decec3)) (.fork (.fork (.leaf 0x14f92bd4aa9) (.leaf
      (words [0x762bd8aec26d47d8, 0x9605533cec13ad8d, 0xcd98f962d18b05dd, 0x27cf9f3c7cd9b386,
      0x206]))) (.leaf 0x7275c89)))) (.fork (.fork (.fork (.fork (.leaf 0x5e0d781)
      (.leaf 0x7c81f167c30d752be09b8)) (.fork (.leaf 0x5ee4db9) (.leaf 0x1ded))) (.fork (.fork
      (.leaf 0x5d749a1) (.leaf 0x1f3a7c98eb62bd09b4)) (.leaf 0x205d63858c3))) (.fork (.fork (.fork
      (.leaf 0x2047041c0fd) (.leaf 0x54f953c54e9538)) (.leaf 0x5d1d4c7)) (.fork (.fork
      (.leaf 0x4564c5b) (.leaf 0x2fe8bf82fa0aac2aa083c1f240a3)) (.leaf 0x7c65f15)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x26dc9b5) (.leaf 0x5d3960e533898b)) (.fork
      (.leaf 0x18db316cc01) (.leaf 0x81ca07036c8dae360cc6e))) (.fork (.fork (.leaf 0x1607211c82f)
      (.leaf 0x6cb99ee62b8aeb)) (.leaf 0x1a03590560f))) (.fork (.fork (.fork (.leaf 0x7cf5f37)
      (.leaf 0xfdf)) (.fork (.leaf 0xff53ad4e3d) (.leaf 0xee131c48aa))) (.fork (.fork
      (.leaf 0x3184a63) (.leaf 0x2d80a2)) (.leaf 0x773dc93)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1520547951c5469518) (.leaf 0x81e1f3877e1cb831fc8b8)) (.fork (.leaf 0x4a14d11)
      (.leaf 0x3b44dbf26687f7))) (.fork (.fork (.leaf 0xff526d493d)
      (.leaf 0x3af8d723578bfa2edcabd298c9b326b09a0)) (.leaf 0x630d89d))) (.fork (.fork (.fork
      (.leaf 0x3540cb) (.leaf 0x81c4c0f26cc98b1fc07ce)) (.leaf 0x4d950e5)) (.fork (.fork
      (.leaf 0x22e3) (.leaf 0xc1a261c7f11f987cf03540c1)) (.leaf 0x243f77edde1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35acd69) (.leaf 0x2bf0af22ba0ade298c7d2)) (.fork
      (.leaf 0x777cc5f) (.leaf 0x22f38151f3577cdcb3314c894))) (.fork (.fork (.leaf 0x1b652294855)
      (.leaf 0x81c8ea931c09b31fc07ce)) (.leaf 0x5ded763))) (.fork (.fork (.fork
      (.leaf 0x100f044c07b) (.leaf 0x207b81c606468a8ebf2c0c98b)) (.leaf 0x728ce9f)) (.fork (.fork
      (.leaf 0x5ec4ab9) (.leaf 0x243f81fa07881da06136089c2)) (.leaf 0x7c5ddcf)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a206879a1c6869a18) (.leaf 0x72f1cb272a0ea12b889a2)) (.fork
      (.leaf 0x1cab36acd61) (.leaf 0xed136bcd8331c48aa))) (.fork (.fork (.leaf 0x1b212684997)
      (.leaf 0x7cd9cb83aa4c682ec49b322f87e7)) (.leaf 0x1f2168759f1))) (.fork (.fork (.fork
      (.leaf 0x3014847) (.leaf 0x445c0d7)) (.leaf 0x19ef53b54cf)) (.fork (.fork
      (.leaf 0x151f317cbe7) (.leaf 0x6298bfb2fa0be32eb4a6324748be22988a5228088821687e71f3c0a3))
      (.leaf 0x7cf5f2d))))))

/-- A part of `db6_11`. -/
def db6_11_114 : Bank ℕ :=
  .fork db6_11_112 db6_11_113

/-- A part of `db6_11`. -/
def db6_11_115 : Bank ℕ :=
  .fork db6_11_111 db6_11_114

/-- A part of `db6_11`. -/
def db6_11_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x420106) (.leaf 0x21bb81fe045)) (.fork
      (.leaf 0x58b4bf1) (.leaf
      (words [0x1d20a07f71f200a3, 0xc662ed8bad298c9, 0x3914e23b34dbb31a, 0x9540950053e14f65,
      0x627ca1f2277a153, 0x20688192])))) (.fork (.fork (.leaf 0x21547e7) (.leaf 0x4f6c11b))
      (.leaf 0x539d4e1))) (.fork (.fork (.fork (.leaf 0x6d05b3d) (.leaf 0x81fa07481a8ebf2c089c2))
      (.fork (.leaf 0x7754d6d) (.leaf 0x8bf205e7778ed136bcc7a31c48aa))) (.fork (.fork
      (.leaf 0x1b3f270c99b) (.leaf 0xeb63ab0d642ec49c3)) (.leaf 0x2427689da1d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x36fcdbb) (.leaf 0x53f94f453a94e02f94824)) (.fork (.leaf 0x7c3cc53)
      (.leaf 0x17b836fc8b922c48a720907d3))) (.fork (.fork (.leaf 0x773c891)
      (.leaf 0x728db1e68e8d5e301899421180c1)) (.leaf 0x5de5767))) (.fork (.fork (.fork
      (.leaf 0x122f02bc091) (.leaf 0x90f60713b34ebf36ecdb031c4bb7298c85a)) (.leaf 0x1ddb3b6cea9))
      (.fork (.fork (.leaf 0x18ed) (.leaf 0x58f0ec03af8d7f2c08b002bf8aa927009be))
      (.leaf 0x8125dc9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2af4ab7)
      (.leaf 0x5dc963253c8eb235c89b5)) (.fork (.leaf 0x67dcc0f) (.leaf 0xb6))) (.fork (.fork
      (.leaf 0x175b216483b) (.leaf 0x81c1cb031c48b0)) (.leaf 0x58c562d))) (.fork (.fork (.fork
      (.leaf 0x207481ca07081ba06c) (.leaf 0x3b40ec631408a022307f1)) (.leaf 0x539ceab)) (.fork
      (.fork (.leaf 0x40d4a81) (.leaf 0xbec2ab082c)) (.leaf 0x7c9dca7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x162e58b162a58a1626) (.leaf 0x4a6128e4a10d13)) (.fork (.leaf 0x53ecd83)
      (.leaf 0x90b8ed136bc7f7))) (.fork (.fork (.leaf 0x539c9a9) (.leaf
      (words [0xb322f08581fc47d2, 0x4bf72c00afc29749, 0x5f4d6c3580c67305, 0x3afceac3a80db83,
      0x7765d8575b59c153, 0xb9a2667b99ec6399, 0x6df9b786d01b366c, 0x81f20787c99cbf])))
      (.leaf 0x1ddb636d8a9))) (.fork (.fork (.fork (.leaf 0x1b6504940d5)
      (.leaf 0x20647789b7a6dc1a3a3018c022ec4bad26cc8411fb07ce)) (.leaf 0x18d34a3d245)) (.fork
      (.fork (.leaf 0xdaf31bcba7) (.leaf 0xdbf3068bb024707f11f3c10703540c1)) (.leaf 0x818df27))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22ac8a9) (.leaf 0x4e012404400fc03000841))
      (.fork (.leaf 0x17b331ccbfd) (.leaf
      (words [0xaf369cd7f2c009c0, 0x4ee13b24ec03af8d, 0x17a05a68f9a3b687, 0xe86f21a281f20608,
      0x242a8bf21b])))) (.fork (.fork (.leaf 0x4f54895) (.leaf 0x7714107)) (.leaf 0x22f954e5511)))
      (.fork (.fork (.fork (.leaf 0x77adde9) (.leaf 0x86)) (.fork (.leaf 0x2067369cd7f)
      (.leaf 0x2068818a04c811a04436acd83))) (.fork (.fork (.leaf 0x816c9bd) (.leaf
      (words [0x5a20f07e71f64107, 0xcbe82f88a6322f08, 0x588c7a3028c06300, 0x3b20dbf3600d763,
      0x86acee]))) (.leaf 0x1f2d6dc5b37)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13864e113824e0137e) (.leaf 0x8149f127749c923154892)) (.fork (.leaf 0x316cc51)
      (.leaf 0x3b34db236b8d8331c47f7))) (.fork (.fork (.leaf 0x2a14945) (.leaf
      (words [0x2bd89c026d88a6, 0xcdaf35fcd763194b, 0xb74ecd3af4eb636e, 0xf7cf1f0a7799ca63,
      0x90ca4288129f3]))) (.leaf 0x67c58b1))) (.fork (.fork (.fork (.leaf 0x1753035c0b7)
      (.leaf 0x6ceda1c6370ebf3124bb72e9c9b322207ce)) (.leaf 0x868cec9)) (.fork (.fork
      (.leaf 0x2bfcaeb) (.leaf 0x8110d7e35f0d60316cc17301cae52b809ab)) (.leaf 0x22f377bddcf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3134c4b) (.leaf 0x6ca99ea62a8eaa35a8aeb)) (.fork
      (.leaf 0x7214c47) (.leaf
      (words [0x802c00aa527007d8, 0x8ec03af8daa360cd, 0xde97433b84ed13b0, 0xa6899a2462e97805,
      0x7481ca06a8161b6, 0x207881da])))) (.fork (.fork (.leaf 0x18fd22fc845)
      (.leaf 0x8119dd47218d6c35a8d62311cba72bb09b3248c886)) (.leaf 0x1a035e0574f))) (.fork (.fork
      (.fork (.leaf 0x2af40b9) (.leaf 0x991)) (.leaf 0x67c4eb7)) (.fork (.fork
      (.leaf 0x16312bd4aad) (.leaf 0x207a81e1caa72a1ca23afcafe2bf09be26f0125))
      (.leaf 0x22fd72f5c95)))) (.fork (.fork (.fork (.fork (.leaf 0x62dd8b5)
      (.leaf 0x90da2f686d8dbd)) (.fork (.leaf 0x680cd83) (.leaf 0x90a21ab72a5c9e369cd5f2b889a2)))
      (.fork (.fork (.leaf 0x18a12694987)
      (.leaf 0x72edca25d98eab36f0d8035f8d763588c4a3018be82edcba62ba4aa926fc9b3))
      (.leaf 0x6cbd9e7))) (.fork (.fork (.fork (.leaf 0x983211c7cf) (.leaf 0x1a166851a10))
      (.leaf 0x5e7551d)) (.fork (.fork (.leaf 0x2fb4be3) (.leaf 0x68998e65e98dab02dc0a3))
      (.leaf 0x22ff7cddf11))))))

/-- A part of `db6_11`. -/
def db6_11_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x211c845) (.leaf 0x81c6063)) (.fork
      (.leaf 0x5d9cbf9) (.leaf
      (words [0x441fdc7d31f3c0a3, 0xcba7298c91c22e88, 0x1c4c6e3170c0d2f8, 0xa3600d6231e8c793,
      0xec03ad8eac3a88da, 0x8989c5d0d51a3b84, 0x62d98b062b18a662, 0x4868218da63018ba,
      0xa05a7761ca27269b, 0x818])))) (.fork (.fork (.leaf 0x22cc7f7) (.leaf 0x627c0c1))
      (.leaf 0x1df554c54ef))) (.fork (.fork (.fork (.leaf 0x72a5ca5) (.leaf 0x2fa0aa820a00a3))
      (.fork (.leaf 0x1f2336acd73) (.leaf 0x8bf1ddf3b44ea136bcd8235acc71))) (.fork (.fork
      (.leaf 0x26cc9a9) (.leaf 0x1b792628139)) (.leaf 0x6cc5b27)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b84edb) (.leaf 0x67f99f467a99e0302c84c)) (.fork (.leaf 0x8164c5b)
      (.leaf 0x5d709a3))) (.fork (.fork (.leaf 0x81648a1) (.leaf 0x868a06a819a06281320488110afd))
      (.leaf 0x204b5e35781))) (.fork (.fork (.fork (.leaf 0x14df037c0a3)
      (.leaf 0x8b955395418c6e3118be32edcba72a88a5c2470890)) (.leaf 0x7cb4eb5)) (.fork (.fork
      (.leaf 0x6cecaff) (.leaf 0x20447289c843a88d7e35f0d623018bfc2ec0ba62ba4a6326ac8aa1fdc7c8))
      (.leaf 0x773ddcd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fa4be7)
      (.leaf 0x99a2640986)) (.fork (.leaf 0x6cc4c17) (.leaf 0xc492edcba61fdc0d5))) (.fork (.fork
      (.leaf 0x17bd22f483d) (.leaf 0x1cb67288ea3)) (.leaf 0x22eb599d657))) (.fork (.fork (.fork
      (.leaf 0x8bfe2f9) (.leaf 0x8bce07f81ca0447cfddd872d5cb27260ecd3aa4dbb36acc71314cba722c8894))
      (.leaf 0x5d9cea9)) (.fork (.fork (.leaf 0x14e52b84aa9) (.leaf 0xc71319cbb1297091c))
      (.leaf 0x7255c85)))) (.fork (.fork (.fork (.fork (.leaf 0x5dbd76d) (.leaf 0x7761dce7710d6d))
      (.fork (.leaf 0x5dc4d77) (.leaf 0xea3))) (.fork (.fork (.leaf 0x1645)
      (.leaf 0x90a21b27cf1f367ca1f187c5cedd3ad8daf2bd89b3)) (.leaf 0x204563258bd))) (.fork (.fork
      (.fork (.leaf 0x1f13044c0f5) (.leaf 0x4a592944a4128e)) (.leaf 0x589d4ef)) (.fork (.fork
      (.leaf 0x40dcc7b) (.leaf 0x24740c102dc0a3)) (.leaf 0x21b37ccdf0b)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x268c9a1) (.leaf 0x2fd8bec2f88bb02e98923)) (.fork
      (.leaf 0x62ecc07) (.leaf 0xee129740a3))) (.fork (.fork (.leaf 0x152b229c829)
      (.leaf 0x5de163853e09b5)) (.leaf 0x19f158dd60b))) (.fork (.fork (.fork (.leaf 0x7ca5f27)
      (.leaf 0xaf9)) (.fork (.leaf 0x90fcdbd) (.leaf 0xdb8))) (.fork (.fork (.leaf 0x3014a63)
      (.leaf 0x58b962c58a1626)) (.leaf 0x24276d9db5d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x150254014fe53f14fa) (.leaf 0x81f1f3c77f1cbc31e48bc)) (.fork (.leaf 0x343cd05)
      (.leaf 0x81c0ed13b08daf360cc7131987f7))) (.fork (.fork (.leaf 0x3a8c9a5)
      (.leaf 0x2aa47ed1f647cf)) (.leaf 0x6ded8fb))) (.fork (.fork (.fork (.leaf 0x18d3044c0c3)
      (.leaf 0x1a1d67c49b321347c9)) (.leaf 0x1b313fccfd7)) (.fork (.fork (.leaf 0x818caff)
      (.leaf 0x1b646390dbe24748582110139)) (.leaf 0x243577cdddf))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x346cd19) (.leaf 0x6df9a3e63f8dbe)) (.fork (.leaf 0x772cc4d)
      (.leaf 0x90ca42a8bfa2ea81d5f2e7cb1de372cced136bcda7312488a))) (.fork (.fork
      (.leaf 0x1b512244855) (.leaf 0x81d20707cb0c73)) (.leaf 0x5dc575f))) (.fork (.fork (.fork
      (.leaf 0xfa1029407b) (.leaf 0x6d01b225e0177c5d997625d796263054bf727009a2266c91d2160836))
      (.leaf 0x1c933b4cea1)) (.fork (.fork (.leaf 0x177b2c0cabb) (.leaf 0x8188dab3584c6a3190bad))
      (.leaf 0x7c15dcd)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0268019fe67f19fa)
      (.leaf 0x68f9a3468a8990)) (.fork (.leaf 0x7264d61)
      (.leaf 0x22fd819a05e816204a8111dde3b44daf35f8d6431ecc712c009c0))) (.fork (.fork
      (.leaf 0x19f126d498b) (.leaf 0xbb626cc8bf)) (.leaf 0x68059f1))) (.fork (.fork (.fork
      (.leaf 0x22947d3) (.leaf 0x408c127)) (.leaf 0x18e154754c7)) (.fork (.fork
      (.leaf 0x1507311cbe3) (.leaf
      (words [0x47298c9ac2688888, 0xdbb36bcd6b3584c, 0xb74ecd3aacea23a8, 0x677a1ca87231c843,
      0x487c21dfa77e1df, 0x90fe42886d2]))) (.leaf 0x7ccdf23))))))

/-- A part of `db6_11`. -/
def db6_11_118 : Bank ℕ :=
  .fork db6_11_116 db6_11_117

/-- A part of `db6_11`. -/
def db6_11_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x209c825) (.leaf 0x22ff81f6055)) (.fork
      (.leaf 0x167931e4bed) (.leaf 0x54e0db83194be32e9c0b9))) (.fork (.fork (.leaf 0x39747f7)
      (.leaf 0x58ac0af)) (.leaf 0x53e54e7))) (.fork (.fork (.fork (.leaf 0x6dedb79)
      (.leaf 0x90da42c9088edf)) (.fork (.leaf 0x1df936e4d69)
      (.leaf 0x1cbc72e9cb63aa0d682b88ae026f09a824747c8))) (.fork (.fork (.leaf 0x72149a5)
      (.leaf 0x19f15d0c9b3)) (.leaf 0x6d0db25)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b08ec03af8ebc) (.leaf 0x5df97745da97602fe4838)) (.fork (.leaf 0x7cccc73)
      (.leaf 0x179e5e7179a))) (.fork (.fork (.leaf 0x7c6489b) (.leaf 0x7248ee03b78edc3afcc50))
      (.leaf 0x5dfd771))) (.fork (.fork (.fork (.leaf 0x136b02bc099)
      (.leaf 0x81c8ebf36f8c712ed8a6326cc7ce)) (.leaf 0x1f053b34eb3)) (.fork (.fork (.leaf 0x1a0f)
      (.leaf 0x6798c183028c0429749b52110842)) (.leaf 0x8195de3))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2bdcaf5) (.leaf 0x5e7165c5470edc)) (.fork (.leaf 0x1a3931e4c0b)
      (.leaf 0x175f))) (.fork (.fork (.leaf 0x5dec83d) (.leaf 0x1c987210d63)) (.leaf 0x590d631)))
      (.fork (.fork (.fork (.leaf 0x86ae1a9)
      (.leaf 0x204963498ba62a18a631f8c7431a8c603068c102ff0bf2228089e210c827)) (.leaf 0x589cea9))
      (.fork (.fork (.leaf 0x13b52bd4a9b) (.leaf 0xecc36fcc0a300ca632168854)) (.leaf 0x8185ca1))))
      (.fork (.fork (.fork (.fork (.leaf 0x59fd679) (.leaf 0x6d81b566d3099a)) (.fork
      (.leaf 0x58ecd7d) (.leaf 0xc7122a87f7))) (.fork (.fork (.leaf 0x1537)
      (.leaf 0x81320447731dc63b34ebe3600d7e35d0c7b3180c4a2edcbad1f987cf)) (.leaf 0x1f0f635d8b5)))
      (.fork (.fork (.fork (.leaf 0x1cb704ec0df) (.leaf 0xaf62bd0af2)) (.leaf 0x15134f4d365))
      (.fork (.fork (.leaf 0xecd3124bb7) (.leaf 0x3540c102dc0a3)) (.leaf 0x7c55f05)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e) (.leaf 0x4fb92ae45b902e31b88b1))
      (.fork (.leaf 0x629cc01) (.leaf
      (words [0x4620a07f71f3c0a3, 0x898022e889c22508, 0xbf0af627009be26d, 0x13180c492e9cb002,
      0xd8035fcd6231f8c7, 0x14e13b84ec936fc, 0x5d29666592150354, 0x6668018f8630d7a6,
      0x1cba7271c846dc1b, 0x181f0e77e9ddc772, 0x20748])))) (.fork (.fork (.leaf 0x539c823)
      (.leaf 0x811c107)) (.leaf 0x18a3588d605))) (.fork (.fork (.fork (.leaf 0x7c35f09)
      (.leaf 0x897)) (.fork (.leaf 0x207f36ecd83) (.leaf 0x243f36acc5c3130bad))) (.fork (.fork
      (.leaf 0x22e7) (.leaf 0x1b3a3b34dbf)) (.leaf 0x20616d75b43)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14da53614d653514d2) (.leaf 0x8199f267799ca6319c8a6)) (.fork (.leaf 0x38eccfb)
      (.leaf 0x3b44ecd360c7f7))) (.fork (.fork (.leaf 0xc17266c923)
      (.leaf 0xee1316cc1a305c7e61f3c0d5)) (.leaf 0x6cbd8af))) (.fork (.fork (.fork
      (.leaf 0x17a7049c0b9) (.leaf
      (words [0x9426188421f380d5, 0x8a5d26f09ab26589, 0xb34c603060c162bf, 0xa6cb9b266c91b1c3,
      0x81ca06e6cf9b3]))) (.leaf 0x453d013)) (.fork (.fork (.leaf 0x7c64af7) (.leaf
      (words [0x9c222c8571f9c7c8, 0x987254894822c48, 0xbfcaec2aa4a6226b, 0x43058c062ff0be82,
      0xe4836bcda73584c5, 0x80ecc3b28eab3948, 0x4010fbe3e98fa23e, 0x5845210f8408901a,
      0x93604a6128848e11, 0xf693c44df93664d8, 0xc6cc54f5535d3e24, 0x2fc86f20547cb9f2, 0x90fe])))
      (.leaf 0x22fd77f5dd7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31acc69)
      (.leaf 0x6d09a026308ec23608b03)) (.fork (.leaf 0x728cc6b)
      (.leaf 0x24326de17b8599952636a8da83698c49229c8a120e87f7))) (.fork (.fork (.leaf 0x6c7485b)
      (.leaf 0x21ab77a9de27731dc42ba49ab)) (.leaf 0x1b375ddd75b))) (.fork (.fork (.fork
      (.leaf 0x3454091) (.leaf 0x8aa22987f71f987c8)) (.leaf 0x6d0cec3)) (.fork (.fork
      (.leaf 0x17652b94ab9) (.leaf
      (words [0xa2216885620907c8, 0xae22aa49c026b09, 0xaa8be82f98ba62b9, 0x45dc950253f14de3,
      0x177]))) (.leaf 0x243d72fdc9f)))) (.fork (.fork (.fork (.fork (.leaf 0x18f463c98f063b98ec)
      (.leaf 0xdba36c0da6)) (.fork (.leaf 0x6dbcdaf) (.leaf 0x22ff72f5c9e72297b9357cae2))) (.fork
      (.fork (.leaf 0x18bb26fc987) (.leaf 0x3aacbb62b949b3)) (.leaf 0x1ca3689d9df))) (.fork (.fork
      (.fork (.leaf 0xaa3208c7d3) (.leaf 0x21aa86a21a2)) (.leaf 0x18ab53bd4c7)) (.fork (.fork
      (.leaf 0x539cbe5) (.leaf 0xbe82ab08bb1f240b9)) (.leaf 0x24357cb5f1f))))))

/-- A part of `db6_11`. -/
def db6_11_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2234889) (.leaf 0x86e61af)) (.fork
      (.leaf 0x17893124bf9) (.leaf 0x8bf21bc7cb9f2c7c91f227c78ed13b24d762bd89b6))) (.fork (.fork
      (.leaf 0x455c895) (.leaf 0x6c9c0d5)) (.leaf 0x2053544d4ff))) (.fork (.fork (.fork
      (.leaf 0x7735dc9) (.leaf 0x36b8c6e22b8131)) (.fork (.leaf 0x1f3d36fcd77)
      (.leaf 0xdaf31c48aa))) (.fork (.fork (.leaf 0x7c3c9b3)
      (.leaf 0x3b34bfc2fd8a63226c7f11fb47d9)) (.leaf 0x1de36d95b2b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x453514b) (.leaf 0x8119f067719c86311c886)) (.fork (.leaf 0x81f4c7d)
      (.leaf 0x6cdd777))) (.fork (.fork (.leaf 0x22eb22ac893) (.leaf
      (words [0x7635d4af626cc987, 0x152a5490eb63690d, 0x3917ba5e7167a597, 0xa6de9b5c68e9a1c6,
      0xf367ca1f1c7c61f0, 0x2428909e1bc86c9]))) (.leaf 0x21b95ee5787))) (.fork (.fork (.fork
      (.leaf 0x153904e40a3) (.leaf 0x22fc8ba20727c65dd772c8ed13b34dbb31c48b2))
      (.leaf 0x20613b84ebf)) (.fork (.fork (.leaf 0x724cae1) (.leaf 0x18b862d98b06284eb62b809a0))
      (.leaf 0x21b377cddcb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x301cc05)
      (.leaf 0x585160a5800aaf)) (.fork (.leaf 0x1b493134c1b)
      (.leaf 0x81f207a81e207681ca05e8161b4068ad5023b84ec23b00d802c00aa527007d8))) (.fork (.fork
      (.leaf 0x62ec843) (.leaf 0x3a90d642b909a4)) (.leaf 0x18dd5e75743))) (.fork (.fork (.fork
      (.leaf 0x225c113) (.leaf 0x8b5)) (.leaf 0x6274ea1)) (.fork (.fork (.leaf 0x5474aa5)
      (.leaf 0x36fc7f01fb47d2)) (.leaf 0x21af72d5c85)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17aa5ea17a65e917a2) (.leaf 0x817a0548128d7f2c009c0)) (.fork (.leaf 0x62c4d73)
      (.leaf 0x1b386ca9b206298d8335d8c152bfcaf62b88a5d21580d5))) (.fork (.fork (.leaf 0x5ddc9b7)
      (.leaf 0x243f7c71cbd3aacd6b3060bb72bfcae92b94aa9270c9b3)) (.leaf 0x207163c58bf))) (.fork
      (.fork (.fork (.leaf 0x444107) (.leaf 0x5e3178a5e21786)) (.leaf 0x5d9d4e9)) (.fork (.fork
      (.leaf 0x4a14c47) (.leaf 0x68218da5e317885d3d51a54214cb2adcaa42a880d7))
      (.leaf 0x22eb7c8df15)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a00a7e29f0a7a)
      (.leaf 0x5d7961e5378e9e357899f)) (.fork (.leaf 0x18f131c4c03)
      (.leaf 0xed13600d7e314cbb71fdc0a3))) (.fork (.fork (.leaf 0x1647221c82d)
      (.leaf 0x27089a4248c7ce)) (.leaf 0x1b2758a561b))) (.fork (.fork (.fork (.leaf 0x813604b)
      (.leaf 0xeaf)) (.fork (.leaf 0x11613b84e47) (.leaf 0xc6f))) (.fork (.fork (.leaf 0x360cb01)
      (.leaf 0x177a53e89c1)) (.leaf 0x7c1dc85)))) (.fork (.fork (.fork (.fork (.leaf 0x54ed539)
      (.leaf 0x3168c503118ba7297091c)) (.fork (.leaf 0x13e7369cd1b) (.leaf 0x1f223b44daf31c47f7)))
      (.fork (.fork (.leaf 0x127f26fc951) (.leaf 0x3aa4d6b3060bb72eb0a6326cc9ac))
      (.leaf 0x1cbb63ed8a1))) (.fork (.fork (.fork (.leaf 0x1a27049c0cd)
      (.leaf 0x6de9b3a6270c1729749b3262885a21087ce)) (.leaf 0x18d3453d101)) (.fork (.fork
      (.leaf 0x2fccbad) (.leaf 0x72fd4e53a80bf9298c9a022f8139)) (.leaf 0x77ddde9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x35fcd7d) (.leaf 0xec03ad8eac3a88bb1)) (.fork (.leaf 0x77b4c6f)
      (.leaf 0x90ce0757cd5df772ccecd316c89e))) (.fork (.fork (.leaf 0x1b7d22f485b)
      (.leaf 0x31c09b31fc07ce)) (.leaf 0x1ca15e75765))) (.fork (.fork (.fork (.leaf 0x10ef02bc087)
      (.leaf
      (words [0xb3225088a2168846, 0x4bb72e9caf5298c9, 0x290ecd3afcd6d31c, 0xd90da4278bfe0717,
      0x243]))) (.leaf 0x72f4ea3)) (.fork (.fork (.leaf 0x6294ae3)
      (.leaf 0x628975b5d3d61958454e23a88d622b8499f)) (.leaf 0x7c8ddeb)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1b246c89b206c79b1c) (.leaf 0x77f9df477a8eab2bb89ae)) (.fork
      (.leaf 0x1cb736fcd5f) (.leaf 0x22fc81ea066812dde07779c9e3b44ea136bcd5f31e8c712bfc8aa)))
      (.fork (.fork (.leaf 0x1b2726a499b) (.leaf 0xab3)) (.leaf 0x205d6885a03))) (.fork (.fork
      (.fork (.leaf 0x317c8a1) (.leaf 0x48d40b7)) (.leaf 0x1a0353fd4d1)) (.fork (.fork
      (.leaf 0x152b319cbe9) (.leaf 0x175e58794de3a78d5e26909a2)) (.leaf 0x817e045))))))

/-- A part of `db6_11`. -/
def db6_11_121 : Bank ℕ :=
  .fork db6_11_119 db6_11_120

/-- A part of `db6_11`. -/
def db6_11_122 : Bank ℕ :=
  .fork db6_11_118 db6_11_121

/-- A part of `db6_11`. -/
def db6_11_123 : Bank ℕ :=
  .fork db6_11_115 db6_11_122

/-- A part of `db6_11`. -/
def db6_11_124 : Bank ℕ :=
  .fork db6_11_108 db6_11_123

/-- A part of `db6_11`. -/
def db6_11_125 : Bank ℕ :=
  .fork db6_11_93 db6_11_124

/-- A part of `db6_11`. -/
def db6_11_126 : Bank ℕ :=
  .fork db6_11_62 db6_11_125

/-- The clauses of the refutation of the board 6_11. -/
def db6_11 : Bank ℕ :=
  db6_11_126

end RACatalog.S4N0.RA2963
