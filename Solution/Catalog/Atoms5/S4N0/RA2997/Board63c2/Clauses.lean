/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 63c2 of $2997_{3013}$

The board of the chart 3 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db63c2.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 63c2. -/
def board63c2 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x8220882108842104, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x20c6306d6b5ad0f7, 0xf7bdef7908b59083, 0x609ad6b5ad0f78c6,
        0xde423de422d6320c, 0xad6b5ad0f78c6f7b, 0x7bdeb22c8418c131, 0xb5ad031bdef7908f,
        0xe459164182631ad6, 0xd031bde423def7bd, 0x8c6404c6422d6b5a, 0x1908f7bde318c631,
        0xa10831ad6b5ad03, 0x6318c6f7bde318c6, 0xc8b23def7bc2420c, 0x8c6f78c6f18c131a,
        0x23def7bc2f7bdef7, 0xf78c63782631916b, 0xef7bc4f7bde31bde, 0xde307c631ac845bd,
        0xbc4f7bdef78c631b, 0x98de3191645bdef7, 0xf7bde31bde31bde0, 0x6f1bdef23def7bc4,
        0xfeffbfef78c1f78c, 0xbdef23def7bc4ffb, 0xfbfef7826f78c6f1, 0x47bdef7bc2ffbfef,
        0xf307de31bdef1bde, 0xdef7bc2f7fdff7fd, 0xbde31bdef1bde47b, 0x7bc2f7fdff7fdf09,
        0xf1bc637bc8f7bdef, 0x4f7fdff7cc1fffde, 0xc637bc8f7bdef7bc, 0xbfeff826f7bfff1b,
        0x791ef7bdef7bc2ff, 0x307dffffde378de3, 0xef7bdef7bc4f7fdf, 0xfef7bff378de3791,
        0xbdef7bc2ffbfe09b, 0xffdef7bde323de31, 0xf7bc4f7cc1f7fdff, 0xff7bde323de31bde,
        0xc2ff826ffbfef7bf, 0xbde418c6f7bdef7b, 0x7dff7fdffffdef7, 0x418c6f7bdef7bc43,
        0xeffbfef7bfff7bde, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x334000000000, 0x0, 0xcc4000000000000, 0x0, 0x8000000000000000, 0x305, 0x0, 0xc0a800, 0x0,
        0x30008c0000, 0x0, 0xc000700000000])⟩

/-- A part of `db63c2`. -/
def db63c2_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdb46d8)
      (.leaf 0x1a2bd10df9ad9d03270ca6e53589a8)) (.leaf 0x6445c42e05)) (.fork (.fork
      (.leaf 0x3fa4e5271f) (.leaf 0x1e84f0670f2dad5669b8)) (.leaf 0x180ac00337d78caae))) (.fork
      (.fork (.fork (.leaf 0x2093043) (.leaf 0x5fd6fd687d)) (.leaf 0x1ffcff476436c170071f)) (.fork
      (.leaf 0x45ad38695f) (.leaf 0x760f8c5a328b7b8c9c5079d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15a2acd) (.leaf 0xd17c5fe064f364dca69505c72f)) (.leaf 0x6d460c3043)) (.fork (.fork
      (.leaf 0x1dfa833) (.leaf 0xf10)) (.leaf 0x22b7043))) (.fork (.fork (.fork (.leaf 0x346ba33)
      (.leaf 0x821af7d4d895e)) (.leaf 0x81e40c9d94a69)) (.fork (.leaf 0x36bd6feb6b)
      (.leaf 0x208e95f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x111a889)
      (.leaf 0x4d526812b4946)) (.leaf 0x6465e82f19)) (.fork (.fork (.leaf 0x6434f1a76f)
      (.leaf 0x1a33)) (.leaf 0x5ea2691118774))) (.fork (.fork (.fork (.leaf 0x2dc76df)
      (.leaf 0x686efff17d821af29788aac4e122d512071e)) (.leaf 0x2fb16c081838019d099f)) (.fork
      (.leaf 0x1e22ab1) (.leaf 0xbffaab516287d)))) (.fork (.fork (.fork (.fork (.leaf 0x1c3ee1d)
      (.leaf 0x5e22ee96fcb6a)) (.leaf 0x644edc36c3)) (.fork (.leaf 0x6465162889)
      (.leaf 0xb6f3879a0c9c3))) (.fork (.fork (.fork (.leaf 0x17f7) (.leaf 0x1043819299914a78f))
      (.leaf 0x2dbd6d466a2eed0e875c)) (.fork (.leaf 0x3b4d946c8f) (.leaf 0xe3771b38d1c66))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ce1e68f30796) (.leaf 0x2b5d14e78f))
      (.leaf 0x45c5e82ed3)) (.fork (.fork (.leaf 0x252a7a5) (.leaf 0x44dd7947a6))
      (.leaf 0xf4078c3bc1d90e5071e))) (.fork (.fork (.fork (.leaf 0x22bf15d) (.leaf 0x5feafe8bcb))
      (.leaf 0x15baa51456a08489b)) (.fork (.leaf 0x648d3a69a1) (.leaf 0x717915c796)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17f2bf7) (.leaf 0x16f68b7c57a0acb8945a22c1104872))
      (.leaf 0x600e2e7143)) (.fork (.fork (.leaf 0x2b5688d) (.leaf 0xe03)) (.leaf 0x3cd9c3c78d)))
      (.fork (.fork (.fork (.leaf 0xff5) (.leaf 0x17e6bf040f9c1a9ab)) (.leaf 0x1a2ec8b45b9e7cadf))
      (.fork (.leaf 0x2fdebc9) (.leaf 0x6005e72ad644b1e74f1e703))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x135a9ab) (.leaf 0x8af38817be8af44121c8ef4778)) (.leaf 0x5fce0a3025)) (.fork
      (.fork (.leaf 0x2b3513a807) (.leaf 0x16f2)) (.leaf 0x19bac97))) (.fork (.fork (.fork
      (.leaf 0x3007801) (.leaf 0x821aabd2be8b5)) (.leaf 0x1804b764171c589c7)) (.fork
      (.leaf 0x5b755aaaa3) (.leaf 0x8adae21594958)))) (.fork (.fork (.fork (.fork (.leaf 0x1e62f2f)
      (.leaf 0x1c60714a2fd16282e)) (.leaf 0x68e70137e1)) (.fork (.leaf 0x1c2e9b9)
      (.leaf 0x7a432356e8944))) (.fork (.fork (.fork (.leaf 0x2ba4f426ed) (.leaf 0x821bd2dc06ab2))
      (.leaf 0x1c6ada9300d1747a2)) (.fork (.leaf 0x3c15bdada7) (.leaf 0x3cd9e5882e))))))

/-- A part of `db63c2`. -/
def db63c2_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed2765)
      (.leaf 0x68e745f9238b9bd39e90f427182f617a0bce4d42258f4c7a4)) (.leaf 0x6d55c6ae17)) (.fork
      (.fork (.leaf 0x44cceb6729) (.leaf 0x1137559a70d29682e)) (.leaf 0x1c68e2f341d5a89bc))) (.fork
      (.fork (.fork (.leaf 0x20cf065) (.leaf 0x345f7ea82d33e936c89a))
      (.leaf 0x27552927a538c98047a5)) (.fork (.leaf 0x2fde9b7) (.leaf 0x1da6c8f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x177abbb) (.leaf 0x82baaa14daa59)) (.leaf 0x5bae2e7139)) (.fork (.fork
      (.leaf 0x20b68b5) (.leaf 0x101b)) (.leaf 0x2fbf143))) (.fork (.fork (.fork (.leaf 0x38dbc69)
      (.leaf 0x34350437062f797b8ada3d21df0ef0725)) (.leaf 0x34399048ae3cb19f8acd)) (.fork
      (.leaf 0x41657f2b81) (.leaf 0x1c61c00c5a9a0cad54d7229d05879d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1250926) (.leaf 0x1b52d1c687afe317c8bc457a284f385e5af19788acd4411de0ed072f))
      (.leaf 0x44ce036fe9)) (.fork (.fork (.leaf 0x6d4cf46785)
      (.leaf 0xbf85fbafaf6b582320b0ed471f)) (.leaf 0xeca71f))) (.fork (.fork (.fork
      (.leaf 0x2fcf7e1) (.leaf 0x22f103079b38d1564a6c4d2252916a767))
      (.leaf 0x2fd96d482238519f89b5)) (.fork (.leaf 0x226eaa7) (.leaf 0x16f65e02aa10f079d))))
      (.fork (.fork (.fork (.fork (.leaf 0x1da4ed0) (.leaf 0x16ed45a1e98ed6724))
      (.leaf 0x7186dd36df)) (.fork (.leaf 0x717d15e8a5) (.leaf 0x6489e94ae9))) (.fork (.fork (.fork
      (.leaf 0x2294f1a6d9) (.leaf 0xc91c5ae086e035ea22bcee8770)) (.leaf 0x1912c842f3d118774))
      (.fork (.leaf 0x5b75a0acd3) (.leaf 0x2fe6d05)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1052825) (.leaf 0x12bc7a73cb9e30ec871e)) (.leaf 0x5bd5e9af07)) (.fork (.fork
      (.leaf 0x5bc4f4275b) (.leaf 0x44dde96f09)) (.leaf 0x1480928))) (.fork (.fork (.fork
      (.leaf 0x22ff17d) (.leaf 0x10e6819)) (.leaf 0xab255429b14b091d)) (.fork (.leaf 0x300d5d6a41)
      (.leaf 0xcf2)))) (.fork (.fork (.fork (.fork (.leaf 0x1b62daf)
      (.leaf 0x5bd97769b843a2090f3a75c)) (.leaf 0x6d162e7161)) (.fork (.leaf 0x5bcd176875)
      (.leaf 0x8a340b979c889))) (.fork (.fork (.fork (.leaf 0x136f) (.leaf 0x20870325c42ac914e75d))
      (.leaf 0xe1e70a32116d6824)) (.fork (.leaf 0x343ebdf) (.leaf 0x414a0a104c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x14b2a55) (.leaf 0xf36783383106682e)) (.leaf 0x688e09b03d))
      (.fork (.fork (.leaf 0x341514a819) (.leaf 0x1e72f2d)) (.leaf 0x2dcae2d))) (.fork (.fork
      (.fork (.leaf 0xc936493245920) (.leaf 0xd19687935e897)) (.leaf 0x89044320b1030807)) (.fork
      (.leaf 0x60055c2aaf) (.leaf 0x45fa0cf03c7a73c41d9a725)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e9ef4b) (.leaf 0x103378822d512c7a6)) (.leaf 0x6d47247901)) (.fork (.leaf 0x206a9a3)
      (.leaf 0x117c8b4))) (.fork (.fork (.fork (.leaf 0x341cf1e703) (.leaf 0xd18c10de94ab3))
      (.leaf 0x7a73d1191a94a)) (.fork (.leaf 0x45e5c62db9) (.leaf 0x8bc45b9710958))))))

/-- A part of `db63c2`. -/
def db63c2_2 : Bank ℕ :=
  .fork db63c2_0 db63c2_1

/-- A part of `db63c2`. -/
def db63c2_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1cb8e54728)
      (.leaf 0x30036dc70fab61564aae5522274f1c703)) (.leaf 0x68c5c52e0b)) (.fork (.fork
      (.leaf 0x40fcefe725) (.leaf 0x783aacd3868ae)) (.leaf 0x1a38d1733cd7b09a8))) (.fork (.fork
      (.fork (.leaf 0x20b3057) (.leaf 0xbffdfd50fa796)) (.leaf 0x270526a79138297b4779)) (.fork
      (.leaf 0x2da29b9) (.leaf 0xe35714320d4a8a52)))) (.fork (.fork (.fork (.fork (.leaf 0x16dab6b)
      (.leaf 0x1a30c91dffd7beb885bb257d162770)) (.leaf 0x76060c3057)) (.fork (.fork
      (.leaf 0x3d0516282f) (.leaf 0x17fa)) (.leaf 0x2fd7043))) (.fork (.fork (.fork
      (.leaf 0x36a7b51) (.leaf 0xb79db5a08701d7893885c2cbde52a26c9066725))
      (.leaf 0x17e6bee4509e24aad)) (.fork (.leaf 0x3c857b2b75) (.leaf 0x6d55c6ae14))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x45a22c91608ae) (.leaf 0xec1b00d5d6adf))
      (.leaf 0x6d35e8af31)) (.fork (.fork (.leaf 0x68bcf2e779) (.leaf 0xf43)) (.leaf 0x117c7a6)))
      (.fork (.fork (.fork (.leaf 0xbee5f6afb17d6) (.leaf 0x68c2fff17e8be45ca2b4e345e5a6912948ae))
      (.leaf 0x2fc16c881c38219e09ab)) (.fork (.leaf 0x2066a6d) (.leaf 0xc005ba20b0e28)))) (.fork
      (.fork (.fork (.fork (.leaf 0x71b38d1c64e30) (.leaf 0x16f6b76c4d97808744149e98ed6724))
      (.leaf 0x68c6dd36cb)) (.fork (.leaf 0x68c5162893) (.leaf 0xd0d45699f4acb))) (.fork (.fork
      (.fork (.leaf 0x1ff4dca6db) (.leaf
      (words [0x89d44b1e8cf1a703, 0x5a0ace5562a8d4cc, 0x10dc42cfc5e82ef1, 0xf65bdade91648ae4,
      0xc91e44f2197f9b]))) (.leaf 0x2fe97ea66e2f1d0f8764)) (.fork (.leaf 0x41159fac99)
      (.leaf 0x112681b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa)
      (.leaf 0x1801b79a560f3a702)) (.leaf 0x5b85e72f07)) (.fork (.fork (.leaf 0x5b04ee275d)
      (.leaf 0x226ebc15dd2dad5467a6)) (.leaf 0x117c8b4450223110e))) (.fork (.fork (.fork
      (.leaf 0x22e716f) (.leaf 0x410d5b6a6d)) (.leaf 0x7663ae1c80e046e5)) (.fork
      (.leaf 0x6d253929b5) (.leaf 0xca1)))) (.fork (.fork (.fork (.fork (.leaf 0x19d0ce6)
      (.leaf 0x2ded6f0b6c5b422e916089bab5cf3a75c)) (.leaf 0x64862f3147)) (.fork (.fork
      (.leaf 0x5b25122873) (.leaf 0x1142)) (.leaf 0x6dc36b96d4829))) (.fork (.fork (.fork
      (.leaf 0x113f) (.leaf 0x5f9a07cf38704af7d78c9a93bf9da0eca75c)) (.leaf 0x1a3ec9345f9e9cae9))
      (.fork (.leaf 0x63e57b2bcf) (.leaf 0x22f91748b8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13869bf) (.leaf 0xc90e476fb91688adb8a19f4bc65e226d915e7833b41d98e546d9))
      (.leaf 0x644e0a3033)) (.fork (.fork (.leaf 0x320d046819) (.leaf 0x159495f))
      (.leaf 0x1e96e33))) (.fork (.fork (.fork (.leaf 0xc89644321d90c)
      (.leaf 0x1a34d195ffde9af0c5eaaabd35c95e4a5a25911a79d)) (.leaf 0x180eb7b4199c6c9d3)) (.fork
      (.leaf 0x2fbeab3) (.leaf 0xd184192066b7f4e026bd2b271e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e86f41) (.leaf 0x5ffe2df04245fa1f0ed6725)) (.leaf 0x71a70137f5)) (.fork
      (.leaf 0x3c8d356947) (.leaf 0xd1833c57b49aa))) (.fork (.fork (.fork (.leaf 0x334ceb6701)
      (.leaf 0x2086728)) (.leaf 0x22f916881b)) (.fork (.leaf 0x4095beadaf)
      (.leaf 0x71938a16d8a54))))))

/-- A part of `db63c2`. -/
def db63c2_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef6779) (.leaf 0xc00c4dde1279d))
      (.leaf 0x4125e62ecd)) (.fork (.fork (.leaf 0x45bcf2e729) (.leaf 0x44dd7809c2))
      (.leaf 0x82e4122068ecc))) (.fork (.fork (.fork (.leaf 0x8a1450227d13c)
      (.leaf 0x5feafeb7f15e22ab10fa764)) (.leaf 0x2b2547a8994069774873)) (.fork
      (.leaf 0x63ed3569a1) (.leaf 0x34419088b03cc15a0ace)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17aabcf) (.leaf 0xb7b5ad62e315e7a13c25da687d)) (.leaf 0x5fc62c3143)) (.fork (.fork
      (.leaf 0x22ea8b3) (.leaf 0xe1e)) (.leaf 0x76436c1700725))) (.fork (.fork (.fork (.leaf 0xe27)
      (.leaf 0x8b2c10e064729)) (.leaf 0x1a28c8845a1e70ad5)) (.fork (.leaf 0x5b3d7bebc1)
      (.leaf 0x3002f364d7225906479d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12be95b)
      (.leaf 0x1923c8edbaad856bc7153815778aa4)) (.leaf 0x5af606701b)) (.fork (.fork
      (.leaf 0x26d513a7fd) (.leaf 0x7a0bcd9c66e0d)) (.leaf 0x155aa67))) (.fork (.fork (.fork
      (.leaf 0x2feb7f3) (.leaf 0x410d16a797)) (.leaf 0x2fe96dc8263871a089bf)) (.fork
      (.leaf 0x22d2adb) (.leaf 0x8adae2d59472e)))) (.fork (.fork (.fork (.fork (.leaf 0x1e22f0f)
      (.leaf 0x30056ea45a22c115c79d)) (.leaf 0x649f01f7dd)) (.fork (.leaf 0x2fe5392929)
      (.leaf 0xd1468797b277c))) (.fork (.fork (.fork (.leaf 0x2ab4eca6ed)
      (.leaf 0x10438193d35e9476a)) (.leaf 0x1a2ad102f6d12c77e)) (.fork (.leaf 0x6435a0ace7)
      (.leaf 0xbf05b21c109ab)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ee875)
      (.leaf 0x115a566a26d122819)) (.leaf 0x5fede76f13)) (.fork (.fork (.leaf 0x5ffcf2e765)
      (.leaf 0x1175)) (.leaf 0x14d8724))) (.fork (.fork (.fork (.leaf 0x2d9b6cb)
      (.leaf 0xb795ba1778aa4)) (.leaf 0xbc65de2e016d8929)) (.fork (.leaf 0x38655a2a59)
      (.leaf 0xb7b5bd2dc16cc8b02f1970087d3fd9e74ec272f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c1ae09) (.leaf 0x1794bc0)) (.leaf 0x719e2ff165)) (.fork (.leaf 0x5ffd15e87d)
      (.leaf 0xbeb40b99cc9a1))) (.fork (.fork (.fork (.leaf 0x1593)
      (.leaf 0x5b7adb91748b5c10de74bc65e0ae01372883)) (.leaf 0x104c82132596fe71e)) (.fork
      (.leaf 0x36bd92ec83) (.leaf 0xbf35f92fc17de))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1552aa5) (.leaf 0x64070097e05efa6c917e72f)) (.leaf 0x68d60b703d)) (.fork (.fork
      (.leaf 0x381511a829) (.leaf 0x7a7)) (.leaf 0x31f6f23))) (.fork (.fork (.fork
      (.leaf 0x3443a1f) (.leaf 0x3d09e6ce055eaaac94d8833)) (.leaf 0xbda5e82e296eca3f)) (.fork
      (.leaf 0x3446adb) (.leaf 0x41614da71e)))) (.fork (.fork (.fork (.fork (.leaf 0x2067031)
      (.leaf 0x1df8ee872e)) (.leaf 0x71a7473a25)) (.fork (.leaf 0x226e95f) (.leaf 0x45fa2e895e)))
      (.fork (.fork (.fork (.leaf 0x1c6e7a5) (.leaf 0x2086f4b)) (.leaf 0x16f0b73334d774aa2)) (.fork
      (.leaf 0x5bcdc66ded) (.leaf 0x2db14a8824))))))

/-- A part of `db63c2`. -/
def db63c2_5 : Bank ℕ :=
  .fork db63c2_3 db63c2_4

/-- A part of `db63c2`. -/
def db63c2_6 : Bank ℕ :=
  .fork db63c2_2 db63c2_5

/-- A part of `db63c2`. -/
def db63c2_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe06701)
      (.leaf 0x1909b7b5b82d991737832eed54a760)) (.leaf 0x649dc6ae03)) (.fork (.fork
      (.leaf 0x4094eca71f) (.leaf 0xe2fe8bd5669c3)) (.leaf 0x1926c8e339d7a89a4))) (.fork (.fork
      (.fork (.leaf 0x20a304d) (.leaf 0x34617f18be456a066ec64a52519136819))
      (.leaf 0x26dd25678737d978c765)) (.fork (.leaf 0x2d869a5) (.leaf 0x2ffd056)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15b6ad7) (.leaf 0x17b4bd8458a259120778)) (.leaf 0x719e0cf051)) (.fork
      (.fork (.leaf 0x3c4d106833) (.leaf 0x94b)) (.leaf 0x2d6b01b))) (.fork (.fork (.fork
      (.leaf 0x367db3c) (.leaf 0x5bce2c3043788b831796725)) (.leaf 0x2d956c089a3c119a8aa5)) (.fork
      (.leaf 0x38c5802b6b) (.leaf 0x18018b944d94ce79d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x112e891) (.leaf 0xce9)) (.leaf 0x68e5e92f21)) (.fork (.fork (.leaf 0x648cf46771)
      (.leaf 0x1065)) (.leaf 0xd0656b26f914c78e))) (.fork (.fork (.fork (.leaf 0xb7b5bd2de56f0)
      (.leaf 0xd1f45e60cd03d)) (.leaf 0x17dcb6240d1c089a1)) (.fork (.leaf 0x1e72ad9)
      (.leaf 0xd17af19700724)))) (.fork (.fork (.fork (.fork (.leaf 0x1c46e21)
      (.leaf 0x11788a044d8ed6728)) (.leaf 0x648ede76c1)) (.fork (.leaf 0x686d136891)
      (.leaf 0x5bc9c649d3))) (.fork (.fork (.fork (.leaf 0x1a27) (.leaf 0x821c0c94cc78f))
      (.leaf 0x2da0bbf)) (.fork (.leaf 0x3cd5a0ac8d) (.leaf 0xef6703)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3d31e90f447a0) (.leaf 0x38c3801b79ab5514e79d))
      (.leaf 0x5b45e5af07)) (.fork (.fork (.leaf 0x274679d) (.leaf 0x5bce26ee0c5e0ae054aa7a6))
      (.leaf 0x71b3889c1cdbe))) (.fork (.fork (.fork (.leaf 0x22d7165)
      (.leaf 0x17f1821b3f5788aac45a22690fa764)) (.leaf 0x2b9d4b68b741597ec8b5)) (.fork
      (.leaf 0x688d3869ab) (.leaf 0xcde)))) (.fork (.fork (.fork (.fork (.leaf 0x1930c96)
      (.leaf 0x45ba0ad04771aa5651608af)) (.leaf 0x603e2ff143)) (.fork (.fork (.leaf 0x5ad50fa873)
      (.leaf 0xbd5)) (.leaf 0x7a538c98047a5))) (.fork (.fork (.fork (.leaf 0x104f)
      (.leaf 0x5f9608703267da998eba702)) (.leaf 0x1a30c8c45c1e80ae1)) (.fork (.leaf 0x2fe6bcb)
      (.leaf 0x1dd0ee076e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13729b3)
      (.leaf 0x10648212f11564ab055626a11748b044822090f8819)) (.leaf 0x60260c3025)) (.fork (.fork
      (.leaf 0x2ba5172805) (.leaf 0x5efab6910471f)) (.leaf 0xe01))) (.fork (.fork (.fork
      (.leaf 0x301f809) (.leaf 0xd1ce49f0197e6bf25f7a284f12)) (.leaf 0x180ab794189c649d1)) (.fork
      (.leaf 0x5bc55d2aa3) (.leaf 0xf4a7a43d01e20f06)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e72f37) (.leaf 0x34617ff8b7c169c40e0c44b1e98ed6725)) (.leaf 0x6d470137eb)) (.fork
      (.leaf 0x3b4d2b6947) (.leaf 0xb783355774aa2))) (.fork (.fork (.fork (.leaf 0x17ba77f)
      (.leaf 0x410de96cfb5591de0ecc75c)) (.leaf 0x1e98f38703)) (.fork (.leaf 0x3cddc3eda7)
      (.leaf 0x17f4bf52f1d0f8764))))))

/-- A part of `db63c2`. -/
def db63c2_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6769) (.leaf 0x1a39c91e00626e79d))
      (.leaf 0x718dc5ae21)) (.fork (.fork (.leaf 0x451cede729) (.leaf 0x226cab3))
      (.leaf 0x17a8bc0))) (.fork (.fork (.fork (.leaf 0x2273133)
      (.leaf 0xd9edfd62e505a82126d915c87d)) (.leaf 0x1bc0dd66dc36b96d4829)) (.fork
      (.leaf 0x2fe69c3) (.leaf 0x79d2dd5372832)))) (.fork (.fork (.fork (.fork (.leaf 0x178ebc5)
      (.leaf 0x3ce5e58e305c0ab615a8a67)) (.leaf 0x5f7e2a3143)) (.fork (.fork (.leaf 0x226e879)
      (.leaf 0xe1d)) (.leaf 0x344b165))) (.fork (.fork (.fork (.leaf 0xde1) (.leaf 0x410d7bca6c))
      (.leaf 0x34359028ad3ca99f4ad1)) (.fork (.leaf 0x45457b2b89)
      (.leaf 0x18015ef2f716ea9ae44b224105e778))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1296947) (.leaf 0xd17af7d15e778)) (.leaf 0x459609afe9)) (.fork (.fork
      (.leaf 0x267d10e7fb) (.leaf 0x1e8894a)) (.leaf 0x111282f))) (.fork (.fork (.fork
      (.leaf 0x2fe37eb) (.leaf 0x2fdd7ea43e1da0ece764)) (.leaf 0x2fd96d482238519f89b9)) (.fork
      (.leaf 0x2286ab1) (.leaf 0xec0f1bb8cdc5fd1ee8bf455a22)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7893c41e1cf0c) (.leaf 0x2ddb03c5331e98ed6725)) (.leaf 0x6426fe37dd)) (.fork
      (.leaf 0x2b8539291f) (.leaf 0xbfc5fb978a768))) (.fork (.fork (.fork (.leaf 0x26d4f0a6e5)
      (.leaf 0x1a2ec91df9a2f30438192ab905c774)) (.leaf 0x1a28d0f2f6512877c)) (.fork
      (.leaf 0x300ecdf) (.leaf 0x3c41e0c947)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x106682f) (.leaf 0x896449221d034805)) (.leaf 0x5fb5e5af0f)) (.fork (.fork
      (.leaf 0x5f9cefe76b) (.leaf 0x1137)) (.leaf 0x14b0828))) (.fork (.fork (.fork
      (.leaf 0xb675b32d956c8) (.leaf 0x5ba20b0e28)) (.leaf 0xbc45dd2df96d4927)) (.fork
      (.leaf 0x37d555aa53) (.leaf 0x16f6b765ad626e87d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1becdf4) (.leaf 0x208e9b54aca1d0f4675c)) (.leaf 0x6d5e2fb15f)) (.fork
      (.leaf 0x5f8512287d) (.leaf 0x8b741597ec8af))) (.fork (.fork (.fork (.leaf 0x147b)
      (.leaf 0xbf2c10e064a66)) (.leaf 0xf3679632396ea82e)) (.fork (.leaf 0x68bd7eebd9)
      (.leaf 0x45fa2f9178))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14daa69)
      (.leaf 0xc91dffefdd6e9821bc49e1cf0855926c92b08893ce1da8ed0725)) (.leaf 0x688e0a303f)) (.fork
      (.fork (.leaf 0x1bca829) (.leaf 0xa6d)) (.leaf 0x1e42ed1))) (.fork (.fork (.fork
      (.leaf 0x324f923) (.leaf 0xbffc10d34895e)) (.leaf 0x9ae4d2257929491d)) (.fork
      (.leaf 0x320ead1) (.leaf 0x1a2fc8cc5e60cf0337a73d15d9abd05e32e0155aa6945a1e80ed0725))))
      (.fork (.fork (.fork (.fork (.leaf 0x204d024) (.leaf 0x2ff717c8b845a137295f))
      (.leaf 0x760f247919)) (.fork (.leaf 0x208e9b7) (.leaf 0x1a3fd142f6d5b49ae))) (.fork (.fork
      (.fork (.leaf 0x1c1a77f) (.leaf 0x45ce0868b0)) (.leaf 0x8bf45d194295e)) (.fork
      (.leaf 0x5b55c2aded) (.leaf 0x416a08d032))))))

/-- A part of `db63c2`. -/
def db63c2_9 : Bank ℕ :=
  .fork db63c2_7 db63c2_8

/-- A part of `db63c2`. -/
def db63c2_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b01d78eb875a) (.leaf 0xc00bce512c79d))
      (.leaf 0x6cfdc3ee15)) (.fork (.fork (.leaf 0x4184f4271f) (.leaf 0x3d095668ae))
      (.leaf 0x1b52da433ed5989b4))) (.fork (.fork (.fork (.leaf 0x20bb059) (.leaf 0x686a2b4cfa))
      (.leaf 0x139693f3cd9c3c78f)) (.fork (.leaf 0x2fb69a5) (.leaf 0xc82)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1702b7f) (.leaf 0x5592aa14d8a58)) (.leaf 0x5b8e2d3137)) (.fork (.fork
      (.leaf 0x206688b) (.leaf 0xdf6)) (.leaf 0x2fff057))) (.fork (.fork (.fork (.leaf 0x38c3c5f)
      (.leaf 0x34159f678f)) (.leaf 0x2fbcab1)) (.fork (.leaf 0x3fa5712b7f) (.leaf 0x60052be71e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x45f22f11748b8) (.leaf 0x2ff315e67eab4159472f))
      (.leaf 0x718de8af39)) (.fork (.fork (.leaf 0x68fcf4e77f) (.leaf 0x17e1)) (.leaf 0xfe8)))
      (.fork (.fork (.fork (.leaf 0x2fb77d9) (.leaf 0x8be410d16a79c))
      (.leaf 0x2fd56d282138499f49b3)) (.fork (.leaf 0x41355aaa67) (.leaf 0x7a13cb9e0c833)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1c6ee33) (.leaf 0x3c41c187a5)) (.leaf 0x6d2eddb6d7)) (.fork
      (.leaf 0x6cf514a89b) (.leaf 0xc873cd9a0cad7))) (.fork (.fork (.fork (.leaf 0x21f4eca6d9)
      (.leaf 0x821c0c94cc76b)) (.leaf 0x2fe97ea66e2f2d0f8764)) (.fork (.leaf 0x45759faca3)
      (.leaf 0x2292ce9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1036819)
      (.leaf 0x300279d)) (.leaf 0x5bade8af07)) (.fork (.fork (.leaf 0x5b74f1a75b)
      (.leaf 0x226e7a6)) (.leaf 0x718b4658029d14a2a2e505a))) (.fork (.fork (.fork (.leaf 0x22eb173)
      (.leaf 0x5bb2dd56e8)) (.leaf 0x87c43920890307fd)) (.fork (.leaf 0x2f1d55ea41)
      (.leaf 0x81ea6a11207fd)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04) (.leaf
      (words [0x8bf458a090eb871f, 0x788ab255826d528c, 0xd09e62f0970a37dd, 0xffdfd2dd16d7823b,
      0x1b44b]))) (.leaf 0x68be2df151)) (.fork (.fork (.leaf 0x5b7514a873) (.leaf 0x0))
      (.leaf 0x8994069774873))) (.fork (.fork (.fork (.leaf 0x1257) (.leaf 0x321f16b67ea29d13a78f))
      (.leaf 0x2709370927)) (.fork (.leaf 0x320ebd5) (.leaf 0x1e10f06))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1480a3e) (.leaf 0x70f2b6d050824)) (.leaf 0x687e08f03d)) (.fork (.fork
      (.leaf 0x339d10e819) (.leaf 0xd1c3ce5712a6d)) (.leaf 0x2d6edf7))) (.fork (.fork (.fork
      (.leaf 0x191cc8d646322d914)
      (.leaf 0x3469a32c8edb3a2f10587a6bc41e0cbdf5dd2ac94d89464a222d1164896))
      (.leaf 0x3bf1dd0e5c6ef)) (.fork (.leaf 0x5fd55aaaad) (.leaf 0xc00aac955e71e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e96f49) (.leaf 0x17ffb76a2d0f4c76b)) (.leaf 0x68c72338fb)) (.fork
      (.leaf 0x3ced38694b) (.leaf 0xe3034155ac9be))) (.fork (.fork (.fork (.leaf 0x33ccef6703)
      (.leaf 0x2086e0c5eaaac937e947)) (.leaf 0xe3071332156d4a52)) (.fork (.leaf 0x4185c62daf)
      (.leaf 0x3d39e8894a))))))

/-- A part of `db63c2`. -/
def db63c2_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe77b) (.leaf 0x36a76f3823bd09e5a9ae))
      (.leaf 0x419de9eecd)) (.fork (.fork (.leaf 0x249e761) (.leaf 0x5ade26e87f))
      (.leaf 0x3235906b6156aa924e02))) (.fork (.fork (.fork (.leaf 0x8b0457a2b915a)
      (.leaf 0x2ff57f55e22ab10fa764)) (.leaf 0x2b4d48e8a340b979c887)) (.fork (.leaf 0x643d37e9a1)
      (.leaf 0xc98)))) (.fork (.fork (.fork (.fork (.leaf 0x17bebd9)
      (.leaf 0x1a2ac045f7a0ad0477a138d57a0b894a5a0bcf46764)) (.leaf 0x5fe62d3143)) (.fork (.fork
      (.leaf 0x293a897) (.leaf 0xf2f)) (.leaf 0x78737d978c76b))) (.fork (.fork (.fork (.leaf 0xf17)
      (.leaf 0xda468ff457804bfa5f9e086e0c67dab30f40785)) (.leaf 0x1a2ac8945a9e74ad7)) (.fork
      (.leaf 0x2dc2bc1) (.leaf 0x5b74eb671f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x134a9a1) (.leaf 0x322190eb705b3a2d6f085de2a8d03478f)) (.leaf 0x5f5e05f025)) (.fork
      (.fork (.leaf 0x2a950ea807) (.leaf 0x3ce1c6671f)) (.leaf 0x178ab7f))) (.fork (.fork (.fork
      (.leaf 0xc02600b0017fe) (.leaf 0x10435652abd2be8b5)) (.leaf 0x2fe96dc8263871a089c3)) (.fork
      (.leaf 0x2d86aa9) (.leaf 0x2259118832)))) (.fork (.fork (.fork (.fork (.leaf 0x1e44f20)
      (.leaf 0x718b45f802b743d05e209ae458a258f4c725)) (.leaf 0x68aeff37e5)) (.fork
      (.leaf 0x1c069a5) (.leaf 0xda930051747a2))) (.fork (.fork (.fork (.leaf 0x2b54f1a6ed)
      (.leaf 0x19238bf410d56476b)) (.leaf 0x1c5eda32fe515c796)) (.fork (.leaf 0x6cf5a0acfb)
      (.leaf 0x40f2064a69)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687d)
      (.leaf 0x2ff57f25e5aab10f878d)) (.leaf 0x6015e86f11)) (.fork (.fork (.leaf 0x6034f4e769)
      (.leaf 0x1a2e)) (.leaf 0x5e02aa10f0760))) (.fork (.fork (.fork (.leaf 0x2db36d7)
      (.leaf 0x5de2a910e875c)) (.leaf 0x7893c21d98947)) (.fork (.leaf 0x1d96a6d)
      (.leaf 0x5e32e0135e724)))) (.fork (.fork (.fork (.fork (.leaf 0x1c1ee0d)
      (.leaf 0x2fff1365bf9e58ec8724)) (.leaf 0x6006dd36b7)) (.fork (.leaf 0x63ed126889)
      (.leaf 0xbf541099f49b5))) (.fork (.fork (.fork (.leaf 0x16bf)
      (.leaf 0x82c38591688b144121e10ec872)) (.leaf 0x11648ad3281712728)) (.fork
      (.leaf 0x37dd9bec85) (.leaf 0xc8e646b231914))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1566aaf) (.leaf
      (words [0x8763b51da0ec0728, 0x774ad05672ac9372, 0xd01e60f0870caf7d, 0x845b3a2f11428193,
      0x1a2fc]))) (.leaf 0x68f60cb03f)) (.fork (.fork (.leaf 0x38a5162825) (.leaf 0x17f5))
      (.leaf 0x3246f4b))) (.fork (.fork (.fork (.leaf 0x3463a2f) (.leaf 0x68be086f385efa9b12bc94a))
      (.leaf 0x7063809b78a53)) (.fork (.leaf 0x71a55d2ad5)
      (.leaf 0x649b2499198bcc0cde9cf4c763271d252833)))) (.fork (.fork (.fork (.fork
      (.leaf 0x207f03d) (.leaf 0xd1f68bd15e778)) (.leaf 0x7187693b3f)) (.fork (.leaf 0x4545352959)
      (.leaf 0x3c8d9e6ca1))) (.fork (.fork (.fork (.leaf 0x1e2276b) (.leaf 0x115a))
      (.leaf 0x16f6b763355780aa8)) (.fork (.leaf 0x6025c62df5) (.leaf 0x5e22ab10f8764))))))

/-- A part of `db63c2`. -/
def db63c2_12 : Bank ℕ :=
  .fork db63c2_10 db63c2_11

/-- A part of `db63c2`. -/
def db63c2_13 : Bank ℕ :=
  .fork db63c2_9 db63c2_12

/-- A part of `db63c2`. -/
def db63c2_14 : Bank ℕ :=
  .fork db63c2_6 db63c2_13

/-- A part of `db63c2`. -/
def db63c2_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xddc6ec)
      (.leaf 0x3002f0970fa6bd15c88643920bd03279d)) (.leaf 0x6475c5ae05)) (.fork (.fork
      (.leaf 0x2002725) (.leaf 0x22df1437a6bc1dc40db15b6299915c79d)) (.leaf 0x1920c8b339d79c99e)))
      (.fork (.fork (.fork (.leaf 0x2093047) (.leaf 0x229d03078d)) (.leaf 0x222d10c76936e971472f))
      (.fork (.leaf 0x2d7a99f) (.leaf 0xc076011794ab2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15aead5) (.leaf 0x116489b25692b0728)) (.leaf 0x717e0af04d)) (.fork (.fork
      (.leaf 0x3c250f2833) (.leaf 0xf13)) (.leaf 0x22df057))) (.fork (.fork (.fork
      (.leaf 0x347ba39) (.leaf 0x410d4da95e)) (.leaf 0x2d956c089a3c119a8aa3)) (.fork
      (.leaf 0x37b577ab6d) (.leaf 0x20c8f4f78822fd118725))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44b2251124890) (.leaf 0x5ffefe6ad6)) (.leaf 0x6875e5af23)) (.fork (.fork
      (.leaf 0x6464f32771) (.leaf 0x8b9)) (.leaf 0x5ef26b912c77e))) (.fork (.fork (.fork
      (.leaf 0x2ddb6e9) (.leaf 0x2fda767)) (.leaf 0x17dcb6240d1c0899f)) (.fork (.leaf 0x1e5eacf)
      (.leaf 0x1da8ec0724)))) (.fork (.fork (.fork (.fork (.leaf 0x1c42e1f)
      (.leaf 0x5ffedd1136830bc41782b813d31e88f40724)) (.leaf 0x6466dd36c1)) (.fork
      (.leaf 0x648d176889) (.leaf 0x5ffa0ac9c9))) (.fork (.fork (.fork (.leaf 0x1903)
      (.leaf 0x104367d22c512c778)) (.leaf 0x2dbd6d466a2ef50e875c)) (.fork (.leaf 0x3c859e2c8d)
      (.leaf 0xe56703)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a797)
      (.leaf 0x64631f7801b79ab5511479d)) (.leaf 0x5af5e32f07)) (.fork (.fork (.leaf 0x26e2769)
      (.leaf 0xb79c4dde20bc15c09e98ee876a)) (.leaf 0x17bcbca))) (.fork (.fork (.fork
      (.leaf 0x8b545a22cd164) (.leaf 0x2ff57f48b9c10d9f4bc455622d112087d))
      (.leaf 0x2b9d4b68b741597ec8af)) (.fork (.leaf 0x68853729af) (.leaf 0x2d6acdd)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1908c82) (.leaf 0x2fff141823af112b28bf45822bd120882))
      (.leaf 0x60362ff141)) (.fork (.fork (.leaf 0x2ba68b3) (.leaf 0xe04))
      (.leaf 0x7a538c98047a1))) (.fork (.fork (.fork (.leaf 0x1027) (.leaf 0x821c0c9710ad1))
      (.leaf 0x1a34c8e45d1e88adf)) (.fork (.leaf 0x2fdebcb) (.leaf 0x3002f3944b1e74f1e760)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4dc26d93689b2)
      (.leaf 0x10648212f11564ab055626a11748b044821fd0f8819)) (.leaf 0x5fd609b025)) (.fork (.fork
      (.leaf 0x2b7d15e805) (.leaf 0x16f5)) (.leaf 0xf05))) (.fork (.fork (.fork (.leaf 0x300b803)
      (.leaf 0x20868b5)) (.leaf 0x1800b744161c509c9)) (.fork (.leaf 0x5b8d5b6aa9)
      (.leaf 0x3689801bf72f19710b804dc2560ed0725)))) (.fork (.fork (.fork (.fork (.leaf 0x1e6ef35)
      (.leaf 0x5ffeddb16e45a22b8f4c76b)) (.leaf 0x6cf6feb7eb)) (.fork (.leaf 0x1c429c3)
      (.leaf 0x8b8328d71495a))) (.fork (.fork (.fork (.leaf 0x179276b) (.leaf 0x16f0821bc45552a52))
      (.leaf 0x1e98f38701)) (.fork (.leaf 0x3c65c02da7) (.leaf 0x826410970271e))))))

/-- A part of `db63c2`. -/
def db63c2_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed2767) (.leaf 0x600535e897))
      (.leaf 0x7185c52e1f)) (.fork (.fork (.leaf 0x4504ed272f) (.leaf 0x89baacd38682e))
      (.leaf 0xec12fe15c09c8))) (.fork (.fork (.fork (.leaf 0x226b133)
      (.leaf 0x2ffd7f1821af115588af44ea2190587a63ce9d98ec872a)) (.leaf 0x1bc0dd66dc36b96d4823))
      (.fork (.leaf 0x2fe29b7) (.leaf 0xc8c)))) (.fork (.fork (.fork (.fork (.leaf 0x1782bbd)
      (.leaf 0x82b2df8f42724)) (.leaf 0x5bde2fb137)) (.fork (.fork (.leaf 0x20ca8bf) (.leaf 0xdb1))
      (.leaf 0x343715b))) (.fork (.fork (.fork (.leaf 0xda5) (.leaf 0x32477d8b79af551267a3))
      (.leaf 0x1a20c844581e60acd)) (.fork (.leaf 0x451d79eb89) (.leaf 0x18015efa6b912c79d)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x128e945) (.leaf 0xcfd5682b28f0672f))
      (.leaf 0x4546072fe9)) (.fork (.fork (.leaf 0x71a4f4278d) (.leaf 0x6499e22e0d))
      (.leaf 0x105e825))) (.fork (.fork (.fork (.leaf 0xbf85fbafd97ea)
      (.leaf 0xe2f5b5ada0f4479bbcb9c42e1670129512be829)) (.leaf 0x2da09b7)) (.fork
      (.leaf 0x2282ab1) (.leaf 0x113280d2ee90f0876)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7843c19e08f02) (.leaf 0x40f2064a6c)) (.leaf 0x71bedef6e3)) (.fork
      (.leaf 0x719d17e8a7) (.leaf 0xb705b59776876))) (.fork (.fork (.fork (.leaf 0x267cede6e3)
      (.leaf 0x410e064ad1)) (.leaf 0x1912c842f55118774)) (.fork (.leaf 0x5fb59facdf)
      (.leaf 0x343acfd)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x105e82d)
      (.leaf 0x45f22811364ad2560e54728)) (.leaf 0x5bdde9ef09)) (.fork (.fork (.leaf 0x5f5cede765)
      (.leaf 0x44dde82f06)) (.leaf 0x1034702))) (.fork (.fork (.fork (.leaf 0x16c4b615b02d7d6bc)
      (.leaf 0x21f10e4818)) (.leaf 0xaae55229a14a891f)) (.fork (.leaf 0x36c54d2a55)
      (.leaf 0xb7644de0b905a82b38d554c9c74aca2b9052805)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b7edbb) (.leaf 0x411d36a9a843a2090f4675c)) (.leaf 0x6d462f315b)) (.fork
      (.leaf 0x5f5d10e87d) (.leaf 0x456a08489b))) (.fork (.fork (.fork (.leaf 0x1397)
      (.leaf 0x17e5821c0c96fe764)) (.leaf 0xe1e70a32116da824)) (.fork (.leaf 0x3446bdf)
      (.leaf 0x2285140))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14d2a67) (.leaf 0x2dd6f43))
      (.leaf 0x68a60a703d)) (.fork (.fork (.leaf 0x369d05e825) (.leaf 0x3d35714a6d))
      (.leaf 0x2de6e33))) (.fork (.fork (.fork (.leaf 0x324b921) (.leaf 0x2fff0435ef29b52bc94b))
      (.leaf 0x9a84cf256128891d)) (.fork (.leaf 0x3202acd) (.leaf 0x8bcb6b96d4a52)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1fd4fe8) (.leaf 0x5bb4f4c76b)) (.leaf 0x6d5f24f909)) (.fork
      (.leaf 0x207a9af) (.leaf 0xd1c68b97b09a8))) (.fork (.fork (.fork (.leaf 0x1c06775)
      (.leaf 0x410de94cfb)) (.leaf 0x106282c3265700a68)) (.fork (.leaf 0x5addbeeded)
      (.leaf 0xc045ff9788aac))))))

/-- A part of `db63c2`. -/
def db63c2_17 : Bank ℕ :=
  .fork db63c2_15 db63c2_16

/-- A part of `db63c2`. -/
def db63c2_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e729)
      (.leaf 0x1a24d0e6006feaf347962f6d55e8af44e9e34ee8703)) (.leaf 0x68e5c62e09)) (.fork (.fork
      (.leaf 0x415cf2e71f) (.leaf 0x2b6d5668ae)) (.leaf 0x1a3ed1a33cd7bc9ae))) (.fork (.fork (.fork
      (.leaf 0x20bb057) (.leaf 0xd9ea29d13678d)) (.leaf 0x270526a79138297b477f)) (.fork
      (.leaf 0x2dc29c3) (.leaf 0x1b62c85)))) (.fork (.fork (.fork (.fork (.leaf 0x16eeb75)
      (.leaf 0x68c32477ff5bb257d162770)) (.leaf 0x5b462b7137)) (.fork (.fork (.leaf 0x3d2d17682f)
      (.leaf 0xf4f)) (.leaf 0x2fe7053))) (.fork (.fork (.fork (.leaf 0x36abb53)
      (.leaf 0x1a28d0f2f797b877c)) (.leaf 0x17e4bed4501e20aaf)) (.fork (.leaf 0x3d057f2b77)
      (.leaf 0x641adbb13282840cd79e876))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x116a8af)
      (.leaf 0x413208471e)) (.leaf 0x7185e82f37)) (.fork (.fork (.leaf 0x68d4f3a77f)
      (.leaf 0x1805)) (.leaf 0xdec))) (.fork (.fork (.fork (.leaf 0x2fb77d7)
      (.leaf 0x117c8b94569e98ab3)) (.leaf 0x17e6b6740f9c1c9ab)) (.fork (.leaf 0x410d596a67)
      (.leaf 0x7606de95dca6245e20c90578193d31e90e34)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c6ae31) (.leaf 0x830ae056daa52)) (.leaf 0x68e6de36c9)) (.fork (.leaf 0x68e5172891)
      (.leaf 0xd0d45699f4ad1))) (.fork (.fork (.fork (.leaf 0x201cdde6db)
      (.leaf 0x10438192ab14cc87c)) (.leaf 0x17fabf82f1d10476a)) (.fork (.leaf 0x45259d2ca3)
      (.leaf 0x203acd5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x100c804)
      (.leaf 0xc00dbcd14a79d)) (.leaf 0x5b8de76f09)) (.fork (.fork (.leaf 0x5b3cefe761)
      (.leaf 0x89badad5467a6)) (.leaf 0x30197f8bf24dc24b1140))) (.fork (.fork (.fork
      (.leaf 0x22e7171) (.leaf 0xbfd410d9f4bc455622d10fa764)) (.leaf 0x87c43920890307fb)) (.fork
      (.leaf 0x76053a29c7) (.leaf 0x45e22bc95f)))) (.fork (.fork (.fork (.fork (.leaf 0x19f8cfa)
      (.leaf 0x1804b7b5bd2de16d8823bcb1788bba56ba96136a9a845fa1d4f3a75c)) (.leaf 0x688e2d7151))
      (.fork (.fork (.leaf 0x5b3512e877) (.leaf 0x116b)) (.leaf 0x7683b196e882f))) (.fork (.fork
      (.fork (.leaf 0x1167)
      (.leaf 0x5fe2fcd7e082840f9e70d065efaf193849c04dea6a510c78f3bf9da0eca75c))
      (.leaf 0x1a3ac9145e9e94aeb)) (.fork (.leaf 0x3202bcf) (.leaf 0x3861c2ce14))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13929c7) (.leaf 0x16de70f34193849c0)) (.leaf 0x64760b7033))
      (.fork (.fork (.leaf 0x334d0e6819) (.leaf 0x3ce5e60a6c)) (.leaf 0x1beadaf))) (.fork (.fork
      (.fork (.leaf 0x322390f) (.leaf 0xb624161e72bdf5dd2ac94d894b45a22c912c76b))
      (.leaf 0x3bf1dd0e5c6ed)) (.fork (.leaf 0x5fb559aaaf) (.leaf 0x3d09296833)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e8af43) (.leaf 0x2fff16f45fa1f0ed6725)) (.leaf 0x71bf01f7fb)) (.fork
      (.leaf 0x3cc537294b) (.leaf 0xda833ed5949b2))) (.fork (.fork (.fork (.leaf 0x337cece703)
      (.leaf 0x8b9c10de94b8b)) (.leaf 0xe32714320d6d8a54)) (.fork (.leaf 0x4135c3adaf)
      (.leaf 0x3d216e8944))))))

/-- A part of `db63c2`. -/
def db63c2_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe779) (.leaf 0x17f1b6a411dc289b3))
      (.leaf 0x414de76ecd)) (.fork (.fork (.leaf 0x45e4f42729) (.leaf 0x226e9c2))
      (.leaf 0x8ba4582270dbe))) (.fork (.fork (.fork (.leaf 0x2291146)
      (.leaf 0x345f05a821af115588af453a21905872a)) (.leaf 0x2b2547a8994069774879)) (.fork
      (.leaf 0x64253729a5) (.leaf 0x20b105282432594d0a66)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5ef2f717b4bd8) (.leaf 0x45c208f01a7a638d579c9a14ac251115c82f)) (.leaf 0x5fe62d3141))
      (.fork (.fork (.leaf 0x2912883) (.leaf 0xe21)) (.leaf 0x78737d978c765))) (.fork (.fork (.fork
      (.leaf 0xef9) (.leaf 0x457226910c819)) (.leaf 0x344d90e8b33cd9a0cad7)) (.fork
      (.leaf 0x2da2bc1) (.leaf 0x6005e84f11))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x134299f) (.leaf 0xc88643adc16c55de2a9103478f)) (.leaf 0x5ba60b301d)) (.fork (.fork
      (.leaf 0x27251627fd) (.leaf 0x1e82e33)) (.leaf 0x177ab6d))) (.fork (.fork (.fork
      (.leaf 0x2ff77f5) (.leaf 0x821af2d2be8b5)) (.leaf 0x17fab714149c449bf)) (.fork
      (.leaf 0x5add55eaa5) (.leaf 0x4d726912bc94a)))) (.fork (.fork (.fork (.fork (.leaf 0x1e26f11)
      (.leaf 0x16ed81e22d0f4c76b)) (.leaf 0x6896feb7e1)) (.fork (.leaf 0x1b7a95f)
      (.leaf 0xe2f2fdd15c796))) (.fork (.fork (.fork (.leaf 0x2b2cf066ed) (.leaf 0x410e06476a))
      (.leaf 0x1c5eda32fdd15c796)) (.fork (.leaf 0x68759facf3) (.leaf 0x3831c04a55)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10f2877)
      (.leaf 0x68a2ff516e8ad2f615acad4566a70917e89040c9e58e526e5)) (.leaf 0x600de86f11)) (.fork
      (.fork (.leaf 0x6014f3a76b) (.leaf 0x8b5)) (.leaf 0x12bc72e))) (.fork (.fork (.fork
      (.leaf 0x16d8b6b5b52da56d0) (.leaf 0x648179c99e)) (.leaf 0x7883c19d94945)) (.fork
      (.leaf 0x388d5b6a59) (.leaf 0xd1864622e0f40)))) (.fork (.fork (.fork (.fork (.leaf 0x1c1ae0b)
      (.leaf 0x89b2f19700724)) (.leaf 0x71be2ff16b)) (.fork (.leaf 0x603d17e883)
      (.leaf 0x17e0b6438219e09ab))) (.fork (.fork (.fork (.leaf 0x15bb)
      (.leaf 0x2fff7f28b5c10d4cc9b94529e3cf0a765)) (.leaf 0x104c821325970271e)) (.fork
      (.leaf 0x37b59aac85) (.leaf 0x603b019808))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x155eaad) (.leaf 0x17e6bf05b3a2850327893c2178cbba4d5a1d8ed0725))
      (.leaf 0x68f60cf03d)) (.fork (.fork (.leaf 0x385513a825) (.leaf 0x1051)) (.leaf 0x321ef37)))
      (.fork (.fork (.fork (.leaf 0x3453a25) (.leaf 0xbf05b3a2850327842f7d796bba53626ad0ec768))
      (.leaf 0xbda5e82e296eca41)) (.fork (.leaf 0x6d255c2acd)
      (.leaf 0x345f919819bd35e8af105e82258f4c7a0)))) (.fork (.fork (.fork (.fork (.leaf 0x206b033)
      (.leaf 0x2b6d050824)) (.leaf 0x71b747fa29)) (.fork (.leaf 0x451d33e959) (.leaf 0x345d16e)))
      (.fork (.fork (.fork (.leaf 0x1e0e761) (.leaf 0x2086ab2)) (.leaf 0x16f6b76334d780aa8)) (.fork
      (.leaf 0x5fcdc3edf5) (.leaf 0x2df94cc71e))))))

/-- A part of `db63c2`. -/
def db63c2_20 : Bank ℕ :=
  .fork db63c2_18 db63c2_19

/-- A part of `db63c2`. -/
def db63c2_21 : Bank ℕ :=
  .fork db63c2_17 db63c2_20

/-- A part of `db63c2`. -/
def db63c2_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a71f)
      (.leaf 0x34538018bfbcd9c5ae034d7a26d06482c3d19e34ec0703)) (.leaf 0x6885c32e0f)) (.fork (.fork
      (.leaf 0x40d4eea725) (.leaf 0xf07559a70d15c79d)) (.leaf 0x1a38d1733c57b09a8))) (.fork (.fork
      (.fork (.leaf 0x20a7051) (.leaf
      (words [0x8bf44da064f2c78d, 0xa0caa84e0252928e, 0x56a26d06482d40cd, 0x875ffaff57f18b74,
      0xc]))) (.leaf 0x26dd25678737d978c76b)) (.fork (.leaf 0x2da29b3) (.leaf 0x1e6ce1e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15d4ae8) (.leaf 0x68c32477ffbfd2f7d710b764afa2c5066770))
      (.leaf 0x719e0c3053)) (.fork (.fork (.leaf 0x3c8d12682f) (.leaf 0x832)) (.leaf 0x2fbf03d)))
      (.fork (.fork (.fork (.leaf 0x3697b49) (.leaf 0x22c3043788b831796725))
      (.leaf 0x16ceb6244e1e10aa5)) (.fork (.leaf 0x3b45712b75)
      (.leaf 0x191cbec45e6066f4e7a63d29c40b8b4d72258ef8778))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x113a89b) (.leaf 0x1915)) (.leaf 0x6d15e8af2d)) (.fork (.fork (.leaf 0x6874f0a77b)
      (.leaf 0x797)) (.leaf 0x116879c))) (.fork (.fork (.fork (.leaf 0x2deb6f3)
      (.leaf 0xbffc5fd15c7a7)) (.leaf 0x2fc16c881c38219e09a9)) (.fork (.leaf 0x406d546a67)
      (.leaf 0x45922b4728)))) (.fork (.fork (.fork (.fork (.leaf 0x1c56e29)
      (.leaf 0x2dda8b443c1e98ed6724)) (.leaf 0x6886db36cf)) (.fork (.leaf 0x689514a891)
      (.leaf 0x16cab6044d19a8aa5))) (.fork (.fork (.fork (.leaf 0x1b47)
      (.leaf 0x324790ec7cc10dc18cfa5e82ef15b6aa44e12700f4678d3bc1dd0eca703))
      (.leaf 0x2fe97ea66e2f150f8764)) (.fork (.leaf 0x40759aac99) (.leaf 0x105a819)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a1) (.leaf 0x450226c95e))
      (.leaf 0x5b5de5ef09)) (.fork (.fork (.leaf 0x5ad4eca75b) (.leaf 0x5bce26ebc15dd2dad5467a6))
      (.leaf 0x7a73ce9e24ecc))) (.fork (.fork (.fork (.leaf 0x8ba45ca2e116e)
      (.leaf 0x30057fabfa41453808b44572240efc729)) (.leaf 0x7663ae1c80e046e3)) (.fork
      (.leaf 0x68c53929ab) (.leaf 0x6d491747a2)))) (.fork (.fork (.fork (.fork (.leaf 0x19a8cd2)
      (.leaf 0x22dd056823b8d52b28b0)) (.leaf 0x64362cb147)) (.fork (.fork (.leaf 0x5b0d11a877)
      (.leaf 0xbde)) (.leaf 0x6dc36b96d4823))) (.fork (.fork (.fork (.leaf 0x110d)
      (.leaf 0x1804bfd2ac917e767)) (.leaf 0x1a38c9045e1e90ae9)) (.fork (.leaf 0x5ffd7eebc5)
      (.leaf 0x22090fc87c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e1270137c9bc)
      (.leaf 0x5b7adb916b71033f57be89d4442090ee06d9)) (.leaf 0x64460a3033)) (.fork (.fork
      (.leaf 0x1792883) (.leaf 0xf3979829b135c95e)) (.leaf 0x1e6ee1f))) (.fork (.fork (.fork
      (.leaf 0x1908c836413205900) (.leaf 0x5efa9b135e832)) (.leaf 0x1808b784181c609d3)) (.fork
      (.leaf 0x2fb6ab3) (.leaf 0x3247919c00dbb6dd16d6819b34d7a0aeb5522a8d16889643b1e8cf3a760))))
      (.fork (.fork (.fork (.fork (.leaf 0x1e76f39) (.leaf 0x2fff6ed45a22b8f4c76b))
      (.leaf 0x717efff7f5)) (.fork (.leaf 0x1e2294b) (.leaf 0xc00337d78caae))) (.fork (.fork (.fork
      (.leaf 0x3264e42703) (.leaf 0x10437a5b3ed5649b9)) (.leaf 0x22f9168819)) (.fork
      (.leaf 0x3d2dc66da7) (.leaf 0x1a24d0d2f6d120778))))))

/-- A part of `db63c2`. -/
def db63c2_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea771)
      (.leaf 0xd1ee48f00313471ab351774897)) (.leaf 0x719dc6ae1f)) (.fork (.fork
      (.leaf 0x456cf06729) (.leaf 0x45f626e9c2)) (.leaf 0xf427973c19df8ef2))) (.fork (.fork (.fork
      (.leaf 0x2273135) (.leaf 0xd9ea29d13a81b)) (.leaf 0x1df0eee7683b196e882f)) (.fork
      (.leaf 0x2ff29c3) (.leaf 0xbfdc509e70f365efaf55796b8b5bb26e52b2728)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1796bc7) (.leaf 0xf4d7192e292967a3)) (.leaf 0x5fc62bf141)) (.fork (.fork
      (.leaf 0x22e68b3) (.leaf 0x1e6e9c2)) (.leaf 0x3473179))) (.fork (.fork (.fork (.leaf 0xdff)
      (.leaf 0x2086724)) (.leaf 0x344990c8b23cd1a08ad5)) (.fork (.leaf 0x45c57f2b8b)
      (.leaf 0x6006ded6f0784b87d55aa5845a22b905e79d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12b6959) (.leaf 0x19265ea269111879d)) (.leaf 0x45e60c2fe9)) (.fork (.fork
      (.leaf 0x26ad1267fd) (.leaf 0x3246f4179b3835b74ada)) (.leaf 0x1352959))) (.fork (.fork (.fork
      (.leaf 0x2fe37ef) (.leaf 0x1c5e8afc10d16a797)) (.leaf 0x17f8b704141c409bd)) (.fork
      (.leaf 0x22bead1) (.leaf 0x5ed2f41714b76)))) (.fork (.fork (.fork (.fork (.leaf 0x1e22f0d)
      (.leaf 0x5ffe0b9058819a2d111287d)) (.leaf 0x64770077db)) (.fork (.leaf 0x2f6d356929)
      (.leaf 0xc88641979e88a))) (.fork (.fork (.fork (.leaf 0x26fcf1e6e5)
      (.leaf 0xbf6410d9f69b93c79dc0ecc765)) (.leaf 0x3449a1a6782f6d120778)) (.fork
      (.leaf 0x63ed9e6ce9) (.leaf 0x450226c95b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10ea873) (.leaf 0xcd2)) (.leaf 0x5fc5e5ef11)) (.fork (.fork (.leaf 0x5fb4f0a767)
      (.leaf 0x116f)) (.leaf 0x1294832))) (.fork (.fork (.fork (.leaf 0x2d9b6c9)
      (.leaf 0xb655b02268aa5)) (.leaf 0x2f29780927)) (.fork (.leaf 0x1c06a59)
      (.leaf 0xb7b5bb226edb85e32e010fa829)))) (.fork (.fork (.fork (.fork (.leaf 0x1c0ae03)
      (.leaf 0x10474daa5650e875c)) (.leaf 0x718e2e7169)) (.fork (.leaf 0x5fb513a87f)
      (.leaf 0x8b741597ec8b5))) (.fork (.fork (.fork (.leaf 0x14a3) (.leaf 0x410dc2ce0d))
      (.leaf 0xf3679632396ee82e)) (.fork (.leaf 0x7605802bf7) (.leaf 0xb6c5b5ada96d0))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x154aaa3) (.leaf 0xd184192066e16702a579294725))
      (.leaf 0x68ae0a703f)) (.fork (.fork (.leaf 0x37dd0fe825) (.leaf 0x71f)) (.leaf 0x2d7af09)))
      (.fork (.fork (.fork (.leaf 0x343fa1b) (.leaf 0x821af7934895e)) (.leaf 0x9aa4d0256928c91f))
      (.fork (.leaf 0x343ead1) (.leaf 0x600556471e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x206702f) (.leaf 0x7153859c04829)) (.leaf 0x6d47473a1b)) (.fork (.leaf 0x20a29c1)
      (.leaf 0xe3471795a89bc))) (.fork (.fork (.fork (.leaf 0x1c6a7a5) (.leaf 0x410de96f07))
      (.leaf 0x117a8b8328d71495a)) (.fork (.leaf 0x5b95c5aded) (.leaf 0x38d1c40e0c))))))

/-- A part of `db63c2`. -/
def db63c2_24 : Bank ℕ :=
  .fork db63c2_22 db63c2_23

/-- A part of `db63c2`. -/
def db63c2_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b51da0ecc764)
      (.leaf 0x1801b625b0226ef4a7a43c4178cbba551a1e10ec768)) (.leaf 0x6d35c5ae19)) (.fork (.fork
      (.leaf 0x221e72f) (.leaf 0x1566778)) (.leaf 0x1c68e2f34155a89bc))) (.fork (.fork (.fork
      (.leaf 0x83341920c5060) (.leaf 0x1b3dbf541720b504c71526d914e89b))
      (.leaf 0x27552927a538c98047a1)) (.fork (.leaf 0x2fbe9af) (.leaf 0x79b3cb191c82e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1716b89) (.leaf 0x22090f0828)) (.leaf 0x5bae2e7137)) (.fork
      (.fork (.leaf 0x207a897) (.leaf 0xa55)) (.leaf 0x2d93133))) (.fork (.fork (.fork
      (.leaf 0x38c7c61) (.leaf 0x10437882f797b8adb3d19df0ef4702)) (.leaf 0x1a20c844581e60acb))
      (.fork (.leaf 0x409578ab7f) (.leaf 0x300271e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x117e8bb) (.leaf 0x36a37eb67eaf11558783)) (.leaf 0x71b5e9af39)) (.fork (.fork
      (.leaf 0x6cfcf1e785) (.leaf 0xf4a7a03ce1e20f06)) (.leaf 0x1150))) (.fork (.fork (.fork
      (.leaf 0x17e6bf25f8afc17de) (.leaf 0x410d16a79d)) (.leaf 0x17f0b6c4121c309b3)) (.fork
      (.leaf 0x415d5bea67) (.leaf 0x11375dd1d80eb871f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d9aec7) (.leaf 0x5ba22f11367883885702724)) (.leaf 0x6d4ede76d5)) (.fork
      (.leaf 0x6d2516289d) (.leaf 0x68ba2dcadf))) (.fork (.fork (.fork (.leaf 0x226cf066d9)
      (.leaf 0xbf3c5e20870327a6bd2956676a)) (.leaf 0x321d9046742f3d110770)) (.fork
      (.leaf 0x5add9becd5) (.leaf 0x2d6ecd5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x104a823) (.leaf 0x1801)) (.leaf 0x5bade86f09)) (.fork (.fork (.leaf 0x5ba4f3275d)
      (.leaf 0x226eaa2)) (.leaf 0x3811bb8dc86da))) (.fork (.fork (.fork (.leaf 0x22fb179)
      (.leaf 0xeb6701)) (.leaf 0xaac55129994a491d)) (.fork (.leaf 0x2fe55c2a41) (.leaf 0xe4871e))))
      (.fork (.fork (.fork (.fork (.leaf 0x1b4cda4) (.leaf
      (words [0x8b14192090eb871f, 0x564ab04daa51917e, 0xcc5e20f096fbaf11, 0x745b62daf0477a13,
      0x6d12fff7f4b]))) (.leaf 0x6cf62cb15b)) (.fork (.leaf 0x5ba5162875) (.leaf 0x8994069774879)))
      (.fork (.fork (.fork (.leaf 0x127f) (.leaf 0x17e5821c0c96fe75c)) (.leaf 0x2b695a0a3f)) (.fork
      (.leaf 0x64657f2bd1) (.leaf 0x3d11e84f40))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14aaa53) (.leaf 0x45aa2c072e)) (.leaf 0x687e08f03f)) (.fork (.fork
      (.leaf 0x33ed136819) (.leaf 0x79cbcb14d8959)) (.leaf 0x2daae15))) (.fork (.fork (.fork
      (.leaf 0x323b919) (.leaf 0x45e209903d7882f78f3a725)) (.leaf 0x89244420b9034805)) (.fork
      (.leaf 0x5fed5b6ab3) (.leaf 0x1801819aac929671e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e9ef49) (.leaf 0xc7da24d11888a)) (.leaf 0x6d2f237907)) (.fork (.leaf 0x20669a3)
      (.leaf 0x15b4ad0))) (.fork (.fork (.fork (.leaf 0x33f4f0a703) (.leaf 0x3b41d8cb74))
      (.leaf 0xf4879f32356e8944)) (.fork (.leaf 0x45a5c42dbf) (.leaf 0x4161700a68))))))

/-- A part of `db63c2`. -/
def db63c2_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782) (.leaf 0x6005e9a79d))
      (.leaf 0x4545e42ed1)) (.fork (.fork (.leaf 0x24c6775) (.leaf 0x11375e529b51047a6))
      (.leaf 0x6d2b2356eaae952e9e84e2a))) (.fork (.fork (.fork (.leaf 0x22bf15b)
      (.leaf 0x5feafe89c3)) (.leaf 0x2b4d48e8a340b979c88d)) (.fork (.leaf 0x64653929a1)
      (.leaf 0xecb)))) (.fork (.fork (.fork (.fork (.leaf 0x17bebdb)
      (.leaf 0x2ded16f8af41720acb8945a22c1104872)) (.leaf 0x600e2e7141)) (.fork (.fork
      (.leaf 0x298a8bf) (.leaf 0xaa9)) (.leaf 0x79138297b477b))) (.fork (.fork (.fork (.leaf 0xf3f)
      (.leaf 0x10438192e215a289a)) (.leaf 0x344990c8b23cd1a08adb)) (.fork (.leaf 0x5f757aabcb)
      (.leaf 0x190e79b34195b4ad8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13569a9)
      (.leaf 0xc8745ade10e0c5efaef1774ad0556299903478f)) (.leaf 0x5f7e07f025)) (.fork (.fork
      (.leaf 0x2abd0fe807) (.leaf 0x1c66e21)) (.leaf 0x19aac85))) (.fork (.fork (.fork
      (.leaf 0x30077ff) (.leaf 0x17be8924481e64ef0725)) (.leaf 0x17feb734159c4c9c7)) (.fork
      (.leaf 0x5b5559aaa5) (.leaf 0x17ffbfc5fb955a8bf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e5ef2d) (.leaf 0x38814b2824)) (.leaf 0x68bf0037df)) (.fork (.leaf 0x1c1a9af)
      (.leaf 0x718320d6d4a52))) (.fork (.fork (.fork (.leaf 0x2b7cf2e6ed) (.leaf 0x410d56476b))
      (.leaf 0x1c6ada930051747a2)) (.fork (.leaf 0x38ced05) (.leaf 0x70f38516d6824)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1112887) (.leaf 0x18045e52ac917e76a))
      (.leaf 0x6415e5af19)) (.fork (.fork (.leaf 0x63ecef6771) (.leaf 0x79c))
      (.leaf 0x5e52ac910476a))) (.fork (.fork (.fork (.leaf 0x2dc76dd) (.leaf 0x64620b7033))
      (.leaf 0x8a144e1b7c959)) (.fork (.leaf 0x1e0eaa9) (.leaf 0xbffc109788ada56c26d515e764))))
      (.fork (.fork (.fork (.fork (.leaf 0x1c32e15) (.leaf 0x2ddb13743c1e98ed6724))
      (.leaf 0x6426daf6c3)) (.fork (.leaf 0x643514a887) (.leaf 0xb6f3879a0c9bd))) (.fork (.fork
      (.fork (.leaf 0x16e7) (.leaf 0x6d234577f4bf3c5e608703270633ed598785))
      (.leaf 0x11648ad3281716728)) (.fork (.leaf 0x3875a0ac83) (.leaf 0x68fb479a38))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x159aacb) (.leaf 0xec1e8e5c3ee097012ef17748b4))
      (.leaf 0x6cf609b043)) (.fork (.fork (.leaf 0x38dd17e829) (.leaf 0x897)) (.leaf 0x113d)))
      (.fork (.fork (.fork (.leaf 0x346ba2f) (.leaf 0x45bd5a28b4457a2090fe833))
      (.leaf 0x81e40c9d94a67)) (.fork (.leaf 0x760d5d6ae1) (.leaf 0x5bc1774aa2)))) (.fork (.fork
      (.fork (.fork (.leaf 0x208b043) (.leaf 0xd17dbd2dd31787a6bc1d546a55)) (.leaf 0x760f6a7b49))
      (.fork (.leaf 0x458537295f) (.leaf 0xec1f18b46516f71938a139279d))) (.fork (.fork (.fork
      (.leaf 0x1e9a7a5) (.leaf 0x1161)) (.leaf 0x180ec023375794ab2)) (.fork (.leaf 0x6425c32e05)
      (.leaf 0xd18b881c16e02))))))

/-- A part of `db63c2`. -/
def db63c2_27 : Bank ℕ :=
  .fork db63c2_25 db63c2_26

/-- A part of `db63c2`. -/
def db63c2_28 : Bank ℕ :=
  .fork db63c2_24 db63c2_27

/-- A part of `db63c2`. -/
def db63c2_29 : Bank ℕ :=
  .fork db63c2_21 db63c2_28

/-- A part of `db63c2`. -/
def db63c2_30 : Bank ℕ :=
  .fork db63c2_14 db63c2_29

/-- A part of `db63c2`. -/
def db63c2_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0x3002f3944b1e74ec0702))
      (.leaf 0x646dc5ae03)) (.fork (.fork (.leaf 0x1fee725) (.leaf 0x2acd15e778))
      (.leaf 0x180ec02337d794ab2))) (.fork (.fork (.fork (.leaf 0x208f045) (.leaf 0x6cfd14e78f))
      (.leaf 0x1ffcff476436c1700725)) (.fork (.leaf 0x45bd38e959) (.leaf 0x2fdd5be9c7)))) (.fork
      (.fork (.fork (.fork (.leaf 0x56d2b615acad4) (.leaf 0x1141830415a036b775562aa154c945))
      (.leaf 0x6d560cf047)) (.fork (.fork (.leaf 0x3c1d0ee833) (.leaf 0xf0f)) (.leaf 0x22cb04d)))
      (.fork (.fork (.fork (.leaf 0x1a3ed1e68eb471a36) (.leaf 0x410d7be95e))
      (.leaf 0x81f40d1d98a69)) (.fork (.leaf 0x36c5702b6d) (.leaf 0x30031797a72fe4f4071e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x111a88b) (.leaf 0xc044181c6a9d1))
      (.leaf 0x648de96f19)) (.fork (.fork (.leaf 0x643cf1e771) (.leaf 0x1a35))
      (.leaf 0xcf05ec26a1120778))) (.fork (.fork (.fork (.leaf 0x16ecb755ba2dcd6e4)
      (.leaf 0x2fff7fa5e5af115588ae)) (.leaf 0x17dab6140c9c0499f)) (.fork (.leaf 0x1e22ab3)
      (.leaf 0x2b853928b1)))) (.fork (.fork (.fork (.fork (.leaf 0x1c42e1d)
      (.leaf 0x5ffede56e871b2f056fc824)) (.leaf 0x644edc76c5)) (.fork (.leaf 0x646d16688d)
      (.leaf 0x5ffa0ac9c7))) (.fork (.fork (.fork (.leaf 0x180b) (.leaf 0x5fea0b704367d2f110fa6d9))
      (.leaf 0x16e0b6b2eed0ec75e)) (.fork (.leaf 0x3c659d2c8f) (.leaf 0xe42703)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xf32797) (.leaf 0xc00dbcde9479d)) (.leaf 0x45e5e92ed1))
      (.fork (.fork (.leaf 0x26ce761) (.leaf 0x44dd4d87a6)) (.leaf 0xf4478e3bd1d98e54720))) (.fork
      (.fork (.fork (.leaf 0x22c315f) (.leaf 0x17f18be45aa2d115f)) (.leaf 0x15baa51456a08489d))
      (.fork (.leaf 0x687536a9ab) (.leaf 0x22b5042)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1804c00) (.leaf 0x82b411de84f2c71aae252967a3)) (.leaf 0x60362fb141)) (.fork (.fork
      (.leaf 0x2b6a897) (.leaf 0x824)) (.leaf 0x3cd9c3c78f))) (.fork (.fork (.fork (.leaf 0xfff)
      (.leaf 0x1804bf8410d564767)) (.leaf 0x1a30c8c45c1e80adf)) (.fork (.leaf 0x2fe2bc9)
      (.leaf 0x3002f3944b1e74f1e703))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x135e9ab)
      (.leaf 0x2ded16f8af22bd104872)) (.leaf 0x5fce0a7025)) (.fork (.fork (.leaf 0x2b5d14e807)
      (.leaf 0x16f1)) (.leaf 0x19e2ca1))) (.fork (.fork (.fork (.leaf 0x300b801)
      (.leaf 0x410d2be8b5)) (.leaf 0x17feb734159c4c9c9)) (.fork (.leaf 0x5b7d5aeaa5)
      (.leaf 0x6005564a67)))) (.fork (.fork (.fork (.fork (.leaf 0x79d3ce1e6cf34)
      (.leaf 0x1136823b8a1550a6c)) (.leaf 0x68ff01f7e7)) (.fork (.leaf 0x1c429c1)
      (.leaf 0x82c3265700a68))) (.fork (.fork (.fork (.leaf 0x2bacf466ef) (.leaf 0x821bd2d564a58))
      (.leaf 0x7a23cc1c04ddc6e4)) (.fork (.leaf 0x3c3dbeeda7) (.leaf 0x82641096fe71e))))))

/-- A part of `db63c2`. -/
def db63c2_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6765) (.leaf 0x600512c79d))
      (.leaf 0x6d55c6ae19)) (.fork (.fork (.leaf 0x44e4ec272f)
      (.leaf 0x345f6c089a40f5794aa855322e915e878)) (.leaf 0x1c6ae30341d5ac9be))) (.fork (.fork
      (.fork (.leaf 0x89c44da269132) (.leaf 0x68be2b4bdf4d2252915e72a))
      (.leaf 0x27552927a538c98047a7)) (.fork (.leaf 0x2fde9b9) (.leaf 0xc8f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1782bbb) (.leaf 0xb6cbd09e0c9b8)) (.leaf 0x5bd62ff137)) (.fork (.fork
      (.leaf 0x20ba8b3) (.leaf 0x101c)) (.leaf 0x31f3147))) (.fork (.fork (.fork (.leaf 0x3b05d80)
      (.leaf 0x343504381ebc417bc725)) (.leaf 0x1a1ec834579e5cacd)) (.fork (.leaf 0x44d577ab8b)
      (.leaf 0x1c61d1460062d6d0656aa0ccf3a78f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x252928c944) (.leaf 0x2ff0cfd5682b28f0672f)) (.leaf 0x44f604afe9)) (.fork (.fork
      (.leaf 0x717cf2e78d) (.leaf 0x7a53d01e0ce21)) (.leaf 0xef2729))) (.fork (.fork (.fork
      (.leaf 0x2fcf7e5) (.leaf 0x40c1e94f0c55929b14b08b54161e9cece764))
      (.leaf 0x17f0b6c4121c309b5)) (.fork (.leaf 0x226eaa9) (.leaf 0x38c14b2824)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1da6ed1) (.leaf 0x41914da725)) (.leaf 0x718eddb6e1)) (.fork
      (.leaf 0x719d17e8a5) (.leaf 0x6489e94aeb))) (.fork (.fork (.fork (.leaf 0x229cf1e6db)
      (.leaf 0x17fabf3c5e60870327a53d21c18ad05599dc0ed4768)) (.leaf 0x1910c832f45114772)) (.fork
      (.leaf 0x2dcacd3) (.leaf 0x31f6ce9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20c905c82c) (.leaf 0x8231e9cf3a71e)) (.leaf 0x5bdde9af07)) (.fork (.fork
      (.leaf 0x5bccf4675d) (.leaf 0x5f82d90e0d)) (.leaf 0x1030700))) (.fork (.fork (.fork
      (.leaf 0x2d6d6b4) (.leaf 0x110e819)) (.leaf 0xaac55129994a491f)) (.fork (.leaf 0x36bd4cea53)
      (.leaf 0x1a37)))) (.fork (.fork (.fork (.fork (.leaf 0x1b7edb9)
      (.leaf 0xb79c11d36a9a843a2090f4675c)) (.leaf 0x6d2e2e7161)) (.fork (.leaf 0x5bdd17e879)
      (.leaf 0x8a340b979c88d))) (.fork (.fork (.fork (.leaf 0x1383) (.leaf 0x30097fa55922fcf1a765))
      (.leaf 0x71138616d6828)) (.fork (.leaf 0x3446bdb) (.leaf 0x419a0c9060))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x29b14d0a66) (.leaf 0x64622eaf40)) (.leaf 0x68a60a303d)) (.fork
      (.fork (.leaf 0x341d14e81b) (.leaf 0xf39)) (.leaf 0x2dd2e29))) (.fork (.fork (.fork
      (.leaf 0x3247921) (.leaf 0xb7b41860b0f367962f11702ad74dc22d116275c)) (.leaf 0x44b2231064807))
      (.fork (.leaf 0x3202acb) (.leaf 0x36e1b5cb6a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e9ef4d) (.leaf 0xb76c11cf4c76b)) (.leaf 0x6d4f247905)) (.fork (.leaf 0x207a9ad)
      (.leaf 0x3455a205ef2f7112c77e))) (.fork (.fork (.fork (.leaf 0x1b7a72f)
      (.leaf 0xc91dbdade96c4821b80cf48760)) (.leaf 0x106082b32656fca66)) (.fork
      (.leaf 0x45fdc6edbf) (.leaf 0x45c171495a))))))

/-- A part of `db63c2`. -/
def db63c2_33 : Bank ℕ :=
  .fork db63c2_31 db63c2_32

/-- A part of `db63c2`. -/
def db63c2_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe56729) (.leaf 0x682a274f1a703))
      (.leaf 0x68cdc5ae0d)) (.fork (.fork (.leaf 0x410cf0671f) (.leaf 0x3c1d5668ae))
      (.leaf 0x1a3ad1833cd7b49aa))) (.fork (.fork (.fork (.leaf 0x20b7057)
      (.leaf 0x1b3fbfd5fd6fe287d)) (.leaf 0x270526a79138297b477b)) (.fork (.leaf 0x2dae9b9)
      (.leaf 0x71ab8a14a8a52)))) (.fork (.fork (.fork (.fork (.leaf 0x16ecb74)
      (.leaf 0xd18648effeb885bb257d162770)) (.leaf 0x5b262a3133)) (.fork (.fork
      (.leaf 0x3d1516a833) (.leaf 0x82f)) (.leaf 0x2fe7051))) (.fork (.fork (.fork
      (.leaf 0x36abb51) (.leaf 0x5fe9796764)) (.leaf 0x2fc17d689e3c319b8aaf)) (.fork
      (.leaf 0x3c8d7b6b77) (.leaf 0x1b567a5bcb5e44e205c5a6e136c9ae44b20b8ef8778))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11628af) (.leaf 0x17eebf52ab10f8767)) (.leaf 0x6d4de96f2d))
      (.fork (.fork (.leaf 0x68c4f3277b) (.leaf 0x17fe)) (.leaf 0xda6))) (.fork (.fork (.fork
      (.leaf 0x2fb37d7) (.leaf 0x68fa2f3066)) (.leaf 0x17e4b6640f1c189ab)) (.fork (.leaf 0x207aa6d)
      (.leaf 0xd1c64822f0f48)))) (.fork (.fork (.fork (.fork (.leaf 0x1c66e31)
      (.leaf 0x830ae054b2824)) (.leaf 0x68ceddb6cd)) (.fork (.leaf 0x68cd166897)
      (.leaf 0xd0d45699f4acd))) (.fork (.fork (.fork (.leaf 0x2014dda6d9) (.leaf
      (words [0x7a33c69dd0eca760, 0x558a664e022590fe, 0x10d778bba5682b39, 0xfcdbdade91648ae4,
      0x324790eb]))) (.leaf 0x17f8bf72f1d100768)) (.fork (.leaf 0x451d9ceca1)
      (.leaf 0x1e6ad05)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xffa7fb)
      (.leaf 0x1c61c00dbcd14e79d)) (.leaf 0x5b8de72f07)) (.fork (.fork (.leaf 0x5b2cef675d)
      (.leaf 0x11375dd2dad5467a6)) (.leaf 0x2de96e0b664d9a49d136))) (.fork (.fork (.fork
      (.leaf 0x22eb16f) (.leaf 0x1803bf8c5f22d115a5e52f11558890)) (.leaf 0x3b51d80e486e5)) (.fork
      (.leaf 0x6d453a29b3) (.leaf 0xca2)))) (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0)
      (.leaf 0x345f804b5bc5d208ee1456baac917e89b44121d4eb8724)) (.leaf 0x686e2b7151)) (.fork (.fork
      (.leaf 0x5b2d126875) (.leaf 0xada)) (.leaf 0x7683b196e882d))) (.fork (.fork (.fork
      (.leaf 0x1153) (.leaf 0x5f8228cf385eaaabd33c886)) (.leaf 0x1a38c9045e1e90aeb)) (.fork
      (.leaf 0x63ed7b6bd1) (.leaf 0x1c08e02))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13909c6) (.leaf 0x321f16b67ea27511078f)) (.leaf 0x646e0b7033)) (.fork (.fork
      (.leaf 0x323505a819) (.leaf 0x3ce57129ab)) (.leaf 0x203adb1))) (.fork (.fork (.fork
      (.leaf 0x322790d) (.leaf 0xd1a68cafff1425efaf55796ab253626b134895e4a5a234f3a768))
      (.leaf 0x77a3b81ca8e046ed)) (.fork (.leaf 0x2fcaab3) (.leaf 0xc04e006dd904381a2dfd2b2725))))
      (.fork (.fork (.fork (.fork (.leaf 0x1e8af41) (.leaf 0x8b929b137076b)) (.leaf 0x71b701b7f9))
      (.fork (.leaf 0x3cb536a947) (.leaf 0xd1833cd7b49aa))) (.fork (.fork (.fork
      (.leaf 0x3354eba703) (.leaf 0x457a086f4a)) (.leaf 0xe30713320d6d4a52)) (.fork
      (.leaf 0x4115c2adb1) (.leaf 0x38d9c58a58))))))

/-- A part of `db63c2`. -/
def db63c2_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefa779) (.leaf 0x600626e79d))
      (.leaf 0x4145e72ecd)) (.fork (.fork (.leaf 0x45d4f3a72f) (.leaf 0x44dd7969c2))
      (.leaf 0x8b9457a26cdbc))) (.fork (.fork (.fork (.leaf 0x2287141) (.leaf 0x33ed14e818))
      (.leaf 0x2b2547a8994069774875)) (.fork (.leaf 0x641536a9a1) (.leaf 0x600178caae)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17aabd1) (.leaf 0x32496e089bc069e98e35)) (.leaf 0x5fce2cb141))
      (.fork (.fork (.leaf 0x22fa8bf) (.leaf 0xf2c)) (.leaf 0x76936e971472f))) (.fork (.fork (.fork
      (.leaf 0xeef) (.leaf 0x8ad33e915c891)) (.leaf 0x1a2ac8945a9e74ad5)) (.fork (.leaf 0x2da2bbb)
      (.leaf 0x68e22f0f4d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4d2268934099e)
      (.leaf 0x5fe6ded6f4b793879778aa352c9c80e066ef)) (.leaf 0x5b7609b01b)) (.fork (.fork
      (.leaf 0x271d15e7fb) (.leaf 0x3d05c66e0d)) (.leaf 0x16eeb6d))) (.fork (.fork (.fork
      (.leaf 0x2ff37f5) (.leaf 0x5faa2f10307862ac94d89bf4d2257d2948b53d39e64ed0767))
      (.leaf 0x2fed6de8273879a0c9bf)) (.fork (.leaf 0x5ad555aaa3) (.leaf 0x17ee8b5c50578e72f))))
      (.fork (.fork (.fork (.fork (.leaf 0x1e26f0f) (.leaf 0x1c5fc8c600a2df15a8a3c168f3a770))
      (.leaf 0x6886fe37e7)) (.fork (.leaf 0x300d3a6929) (.leaf 0xd1468797b677c))) (.fork (.fork
      (.fork (.leaf 0x2abcece6ef) (.leaf 0x821c0c9e9476a)) (.leaf 0x3444bdd)) (.fork
      (.leaf 0x322ace7) (.leaf 0x3831c04a53)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10f2875) (.leaf 0x68a2ff516e8ad415a07abd856b2b355589c240c9e58e526e5))
      (.leaf 0x6005e82f0f)) (.fork (.fork (.leaf 0x6004f32767) (.leaf 0x8b3))
      (.leaf 0x6502e212b0728))) (.fork (.fork (.fork (.leaf 0x2d9f6cb) (.leaf 0x178caae))
      (.leaf 0x2f29780929)) (.fork (.leaf 0x387d5aea55) (.leaf 0x89bc0690ea760)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1c1ee09) (.leaf 0x16e882baaa14da8bf)) (.leaf 0x71b62ff169)) (.fork
      (.leaf 0x602517287d) (.leaf 0x17e0b6438219e09a9))) (.fork (.fork (.fork (.leaf 0x15a7)
      (.leaf 0x5ffedbd6dc8ba45ae086f3a5e5a99937288343c1e14edc75d)) (.leaf 0x82941216fe724)) (.fork
      (.leaf 0x36c5932c85) (.leaf 0xbfd5fe2fe97f2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5592ac155caac) (.leaf 0x17e6bf04509e22aaf)) (.leaf 0x68f60cb03d)) (.fork (.fork
      (.leaf 0x383d12e829) (.leaf 0x104c)) (.leaf 0x320af2d))) (.fork (.fork (.fork
      (.leaf 0x1a2ad14689b449a22) (.leaf 0x6012fc1142788af7d5648bf)) (.leaf 0x2f797a8a3f)) (.fork
      (.leaf 0x3452adb) (.leaf 0xc9364717a89a4)))) (.fork (.fork (.fork (.fork (.leaf 0x206b031)
      (.leaf 0xbfd5b8a0a2e22)) (.leaf 0x71b747ba29)) (.fork (.leaf 0x228295f)
      (.leaf 0x45f92bc79d))) (.fork (.fork (.fork (.leaf 0x1d96725) (.leaf 0x2086f4c))
      (.leaf 0x16f2b74334d778aa4)) (.fork (.leaf 0x5fb5c2adf7) (.leaf 0x2dd928c82e))))))

/-- A part of `db63c2`. -/
def db63c2_36 : Bank ℕ :=
  .fork db63c2_34 db63c2_35

/-- A part of `db63c2`. -/
def db63c2_37 : Bank ℕ :=
  .fork db63c2_33 db63c2_36

/-- A part of `db63c2`. -/
def db63c2_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4271f)
      (.leaf 0x6d3367fa29c00db922fee1f6833351778bbb5572a9135e8a741920b0f4678d))
      (.leaf 0x6885c2ee0d)) (.fork (.fork (.leaf 0x40bcede71f)
      (.leaf 0x8b7bd35e0ee2056baacd15c79d)) (.leaf 0x1926c8e33a57a89a4))) (.fork (.fork (.fork
      (.leaf 0x20a704d) (.leaf 0x190ebfd5fc62dd15a89b4192066d064e0257d28e8bf44da064f2c78d))
      (.leaf 0x26dd25678737d978c767)) (.fork (.leaf 0x2d9a9af) (.leaf 0x3bd1dc0e54702)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15c0ade) (.leaf 0x3246e215e82220f3a770)) (.leaf 0x71b60cf051))
      (.fork (.fork (.leaf 0x3c6511282f) (.leaf 0xbca)) (.leaf 0x2faf02f))) (.fork (.fork (.fork
      (.leaf 0x1b4cda56d2368db44) (.leaf 0x208672f)) (.leaf 0x16ccb6144d9e0caa5)) (.fork
      (.leaf 0x38cd806b6d) (.leaf 0x1a2fc8cc0cde9af457882258f4c7a0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x113889a) (.leaf 0xce6)) (.leaf 0x6cfde6ef2d)) (.fork (.fork
      (.leaf 0x686cf06779) (.leaf 0x117d)) (.leaf 0x15b49c2))) (.fork (.fork (.fork
      (.leaf 0x2de76f1) (.leaf 0x68c6fff17c8b922b8f38725)) (.leaf 0x2d789a3)) (.fork
      (.leaf 0x1e72adb) (.leaf 0x1a345ef26b917e77e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x71638a9c50e26) (.leaf 0x16ed89b3c41c6cbc15bf2090f4c724)) (.leaf 0x6886daf6cd))
      (.fork (.leaf 0x687513a893) (.leaf 0x16cab6044d19a8aa3))) (.fork (.fork (.fork (.leaf 0x1a3b)
      (.leaf 0x3226e0c5dd2ab1544a66)) (.leaf 0x16e2b6c2f050f0760)) (.fork (.leaf 0x406d9a6c97)
      (.leaf 0x1046819)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf467a1)
      (.leaf 0xc00b41914a79d)) (.leaf 0x5b5de62f07)) (.fork (.fork (.leaf 0x275a7a5)
      (.leaf 0x5bce26ef065e0adad5467a6)) (.leaf 0x7a63ce1e20eca))) (.fork (.fork (.fork
      (.leaf 0x22d7169) (.leaf 0x410d9f4bdf45a22410fa703)) (.leaf 0x8bd)) (.fork
      (.leaf 0x68bd38e9a9) (.leaf 0x1807)))) (.fork (.fork (.fork (.fork (.leaf 0x1944ca0)
      (.leaf 0x1c62d19600916679d)) (.leaf 0x63e62a3147)) (.fork (.fork (.leaf 0x5add0fe875)
      (.leaf 0xe18)) (.leaf 0x7a538c98047a7))) (.fork (.fork (.fork (.leaf 0x1063)
      (.leaf 0x8ad33e912281b)) (.leaf 0x1a34c8e45d1e88ae1)) (.fork (.leaf 0x2ff2bcb)
      (.leaf 0x1e70f30796))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13729b5)
      (.leaf 0x5b7adb96d08bc45ae2bd14182138d57b4bc4556227512082440c9da0ecc6d9))
      (.leaf 0x6406087033)) (.fork (.fork (.leaf 0x1782877) (.leaf 0x17f8bfa26ad15e882))
      (.leaf 0x1e5ae15))) (.fork (.fork (.fork (.leaf 0x31f58f8) (.leaf 0x300904353626912bc94a))
      (.leaf 0x180eb7b4199c6c9d1)) (.fork (.leaf 0x5bcd5d6aa5) (.leaf 0x451a066bce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1e76f37) (.leaf 0xe317182fff6e88b7b8a135c8b144b1e98ed6725))
      (.leaf 0x7186fff7f3)) (.fork (.leaf 0x1e0e94b) (.leaf 0xc00337578caae))) (.fork (.fork (.fork
      (.leaf 0x17be77d) (.leaf 0x2086f4b67daac8ef0766)) (.leaf 0x8ba458206500c7fc)) (.fork
      (.leaf 0x3d05c52da7) (.leaf 0x17f4bf52f2d0f8764))))))

/-- A part of `db63c2`. -/
def db63c2_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba1dc8ee076e)
      (.leaf 0x6492de96e0aee5311e98bbb55421e10ec79d)) (.leaf 0x7195c56e21)) (.fork (.fork
      (.leaf 0x4544ef2729) (.leaf 0xab3)) (.leaf 0xe2a70b3809bc8dda))) (.fork (.fork (.fork
      (.leaf 0x226f135) (.leaf 0x823)) (.leaf 0x1df0eee7683b196e882d)) (.fork (.leaf 0x2ff29c1)
      (.leaf 0x343cf35796bb457169b94d626a128e728)))) (.fork (.fork (.fork (.fork (.leaf 0x1796bc5)
      (.leaf 0x22f104281ebcb1c64e305c4a52cf4679d)) (.leaf 0x5fbe2c3141)) (.fork (.fork
      (.leaf 0x2282883) (.leaf 0x1e6e8ae)) (.leaf 0x345f16f))) (.fork (.fork (.fork (.leaf 0xdeb)
      (.leaf 0x2086bde)) (.leaf 0x34399048ae3cb19f8ad1)) (.fork (.leaf 0x45bd7eeb89)
      (.leaf 0x5572a914d0a54))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x25792b4958)
      (.leaf 0x68c7241904c80600afe33a294545ca066e2a5ed2f5578277f)) (.leaf 0x45be0aefe9)) (.fork
      (.fork (.leaf 0x26a51227fb) (.leaf 0x3d3de88e33)) (.leaf 0x1342947))) (.fork (.fork (.fork
      (.leaf 0x2fe37ed) (.leaf 0x38bd043568257d16a797)) (.leaf 0x2fed6de8273879a0c9bd)) (.fork
      (.leaf 0x22beacf) (.leaf 0x3ce9e60832)))) (.fork (.fork (.fork (.fork (.leaf 0x1e1ef0d)
      (.leaf 0x17eebf52ab10f876b)) (.leaf 0x64670037d9)) (.fork (.leaf 0x2bad3a691f)
      (.leaf 0xbfc5fb978e768))) (.fork (.fork (.fork (.leaf 0x26f4f1a6e3)
      (.leaf 0x20870327a6bd2956676a)) (.leaf 0x1a2ad102f6512c77e)) (.fork (.leaf 0x63e59e2ce7)
      (.leaf 0x450226c959)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x43c21d90e8872)
      (.leaf 0xcd5)) (.leaf 0x5fbde5ef11)) (.fork (.fork (.leaf 0x5facf06765) (.leaf 0x1172))
      (.leaf 0x6472dd928c82e))) (.fork (.fork (.fork (.leaf 0x2d976c9) (.leaf 0xb655b02268aa3))
      (.leaf 0xbc65de2e016d8927)) (.fork (.leaf 0x37dd55ea55) (.leaf 0x5e32ef1700b6c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7023809c00dfe) (.leaf 0x2ded6e0784b8c977aaa843b21d0f4e75c))
      (.leaf 0x717e2df165)) (.fork (.leaf 0x5fad13687d) (.leaf 0x8b741597ec8b1))) (.fork (.fork
      (.fork (.leaf 0x148f) (.leaf 0x821b8d4eca75d)) (.leaf 0x79d3cc16ea832)) (.fork
      (.leaf 0x368abf9) (.leaf 0xb625b0ad816bc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5542a99548aa2) (.leaf 0x3d0de1095f)) (.leaf 0x68a60a303f)) (.fork (.fork
      (.leaf 0x37b50ea825) (.leaf 0x724)) (.leaf 0x2d7af07))) (.fork (.fork (.fork
      (.leaf 0xd10687b439a1a) (.leaf 0x8b2c192066bd555926912bc94a)) (.leaf 0x9a84cf256128891f))
      (.fork (.leaf 0x3222adb) (.leaf 0xc00aac935c71e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x206302f) (.leaf 0x2282e2a70b2aa14d8878)) (.leaf 0x6cf744ba1b)) (.fork
      (.leaf 0x208e9b9) (.leaf 0x6d415949b2))) (.fork (.fork (.fork (.leaf 0x1c5679d)
      (.leaf 0x821bd31e0e75b)) (.leaf 0x11788b7328d710958)) (.fork (.leaf 0x5b7dc3eded)
      (.leaf 0x45ca2bd136))))))

/-- A part of `db63c2`. -/
def db63c2_40 : Bank ℕ :=
  .fork db63c2_38 db63c2_39

/-- A part of `db63c2`. -/
def db63c2_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xec275d) (.leaf 0xc00a258f3a761))
      (.leaf 0x6d25c52e15)) (.fork (.fork (.leaf 0x419cf4e725)
      (.leaf 0xb79c4d1e74f095e0a0bcf4477b)) (.leaf 0x1b50da333f55949b2))) (.fork (.fork (.fork
      (.leaf 0x20bb05b) (.leaf 0x82e4132066e2a67d229d13678f)) (.leaf 0x79b)) (.fork
      (.leaf 0x2fbe9ab) (.leaf 0x17bcbd4)))) (.fork (.fork (.fork (.fork (.leaf 0x1714b88)
      (.leaf 0xd1845f22bf06482d2aa12bc94a)) (.leaf 0x5b8e2d7139)) (.fork (.fork (.leaf 0x206688d)
      (.leaf 0x16b7)) (.leaf 0x3013061))) (.fork (.fork (.fork (.leaf 0x38c7c5f)
      (.leaf 0x104381ebc457bca6c)) (.leaf 0x34359028ad3ca99f4acb)) (.fork (.leaf 0x407577ab81)
      (.leaf 0x10337a126b92bc896))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x117e8b9)
      (.leaf 0x2ff117d67eab41594783)) (.leaf 0x7195e86f39)) (.fork (.fork (.leaf 0x6cf4f1a783)
      (.leaf 0x769)) (.leaf 0x1024))) (.fork (.fork (.fork (.leaf 0x2fbb7d9) (.leaf 0x3d392948b5))
      (.leaf 0x2fd96d482238519f89b3)) (.fork (.leaf 0x414d5b6a6d) (.leaf 0xb7b5bb1780aa8)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1c6ee35) (.leaf 0x16f6b76c4d978087643a1e98ed6724))
      (.leaf 0x6d46de76d1)) (.fork (.leaf 0x6cfd14e89d) (.leaf 0xc873cd9a0cadb))) (.fork (.fork
      (.fork (.leaf 0x2244ef26d9) (.leaf 0x410e064a66)) (.leaf 0x17fabf82f2d10476a)) (.fork
      (.leaf 0x5ad59bacd3) (.leaf 0x22bacfd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20a1048822) (.leaf 0x3b31d70e40702)) (.leaf 0x5bb5e86f07)) (.fork (.fork
      (.leaf 0x5b7cf1e75d) (.leaf 0x44dde94aa2)) (.leaf 0x71b347980c9d64a522f9064))) (.fork (.fork
      (.fork (.leaf 0x8bf45f22f5178) (.leaf 0x60130057fe)) (.leaf 0x44121e10507fd)) (.fork
      (.leaf 0x2fdd5bea3f) (.leaf 0x68c17b49aa)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0ed05)
      (.leaf 0x104781ea6d53589a8)) (.leaf 0x68e62f3151)) (.fork (.leaf 0x5b7d14e875)
      (.leaf 0x8994069774875))) (.fork (.fork (.fork (.leaf 0x126b)
      (.leaf 0x5f960870325c426f928e75c)) (.leaf 0x2709370929)) (.fork (.leaf 0x3222bd5)
      (.leaf 0x3cc1e5cf2c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x29614a8a52)
      (.leaf 0x43e21c9044818)) (.leaf 0x688608f03d)) (.fork (.fork (.leaf 0x33cd12681b)
      (.leaf 0x68e1e72b89)) (.leaf 0x2d96e0b))) (.fork (.fork (.fork (.leaf 0x3237919)
      (.leaf 0x2fff0435efa9b134895e)) (.leaf 0x89044320b1030805)) (.fork (.leaf 0x5fcd5b6aaf)
      (.leaf 0xc00c0c96fe9ae)))) (.fork (.fork (.fork (.fork (.leaf 0x1e9af49) (.leaf 0x3007173))
      (.leaf 0x6cff21f905)) (.fork (.leaf 0x3d2d3a6947) (.leaf 0xe30341d5ac9be))) (.fork (.fork
      (.fork (.leaf 0x33ecf06701) (.leaf 0x410d9f6ab2)) (.leaf 0xe3271432156d8a54)) (.fork
      (.leaf 0x4545c12db9) (.leaf 0x83041596fca66))))))

/-- A part of `db63c2`. -/
def db63c2_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe77d) (.leaf 0x1801b79bcd8f4479d))
      (.leaf 0x4525e32ed3)) (.fork (.fork (.leaf 0x24b2769) (.leaf 0x226ebca536a2090327a6))
      (.leaf 0x3465a1eb6656d2938e0c))) (.fork (.fork (.fork (.leaf 0x22bb15b)
      (.leaf 0x1805bfd5fb2fd51738b0af1110479d)) (.leaf 0x2b4d48e8a340b979c889)) (.fork
      (.leaf 0x644d3869a5) (.leaf 0x3457a21bf35b3a064eca70ca6e53589a8)))) (.fork (.fork (.fork
      (.fork (.leaf 0x17babdb) (.leaf 0x344ae285c4a2c50ea796)) (.leaf 0x5fee2d7143)) (.fork (.fork
      (.leaf 0x29768b3) (.leaf 0xf06)) (.leaf 0x79138297b4779))) (.fork (.fork (.fork (.leaf 0xf2b)
      (.leaf 0x1a3fd15e012fe97e0828410d710acc4d5a2c515c89a448a2190587a0)) (.leaf 0x3444ad9)) (.fork
      (.leaf 0x5bcd806bbd) (.leaf 0x180179ca25906679d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4d726b13549a8) (.leaf 0xc88643a2d6f087062f7d782bbc556299903478f))
      (.leaf 0x5f7e07b025)) (.fork (.fork (.leaf 0x2ab50fa805) (.leaf 0x3ce1c6695e))
      (.leaf 0x17b2b89))) (.fork (.fork (.fork (.leaf 0x30037ff) (.leaf 0x6d4747315a565a6d0f32701))
      (.leaf 0x2fed6de8273879a0c9c3)) (.fork (.leaf 0x2d9aaa9) (.leaf 0x8324142078725)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7983cb9e58f2a) (.leaf 0xc8d641934a88d)) (.leaf 0x68aeff77e7))
      (.fork (.leaf 0x1c1a9ad) (.leaf 0xda9300d1747a2))) (.fork (.fork (.fork (.leaf 0x2b5cf1e6ef)
      (.leaf 0x821af2956476b)) (.leaf 0x1c60da42fe5160798)) (.fork (.leaf 0x6cfda0ecfd)
      (.leaf 0xbf05f59e18aaf)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4462229110886) (.leaf 0x1804bfd5fe2fe57ee55622fd0f878d)) (.leaf 0x63ede46f19))
      (.fork (.fork (.leaf 0x63e4ef276f) (.leaf 0x8be)) (.leaf 0xcdc5e22ab10f8764))) (.fork (.fork
      (.fork (.leaf 0xb715b82dbd6dc) (.leaf 0x5e82681110770)) (.leaf 0x8a044d9b78959)) (.fork
      (.leaf 0x1e0eaa7) (.leaf 0x2e01354724)))) (.fork (.fork (.fork (.fork (.leaf 0x70c3859c28e12)
      (.leaf 0x16ed5bf9e98ed6724)) (.leaf 0x6416dab6c1)) (.fork (.leaf 0x641513a889)
      (.leaf 0xbf541099f49b9))) (.fork (.fork (.fork (.leaf 0x16d3)
      (.leaf 0x38ddc66e31717f6a77f9bf3db522df043819380d9f8bca5e3ae211047a2))
      (.leaf 0x8b5458171272e)) (.fork (.leaf 0x382d9e6c85) (.leaf 0xd1568a3449a22))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x5682b39598aca)
      (.leaf 0xd1cdffefc101a71038097749ab45a22c9104876)) (.leaf 0x68fe0cf03f)) (.fork (.fork
      (.leaf 0x38b516a829) (.leaf 0x103c)) (.leaf 0x226701b))) (.fork (.fork (.fork
      (.leaf 0x3467a2f) (.leaf 0x1e84f39702aac94d8833)) (.leaf 0x7063809b78a55)) (.fork
      (.leaf 0x76055d2adf) (.leaf 0x36a5b4ac00dfc2fd56e08994121e5ae2a5fcaf2d598876)))) (.fork
      (.fork (.fork (.fork (.leaf 0x824411a089042) (.leaf 0x10465e22ab14da8af))
      (.leaf 0x71a76a3b3d)) (.fork (.leaf 0x456d366959) (.leaf 0x19e6ca1))) (.fork (.fork (.fork
      (.leaf 0x1e8679d) (.leaf 0x115f)) (.leaf 0x180ac00337578caae)) (.fork (.leaf 0x6425c2ee03)
      (.leaf 0x5ec26a1120778))))))

/-- A part of `db63c2`. -/
def db63c2_43 : Bank ℕ :=
  .fork db63c2_41 db63c2_42

/-- A part of `db63c2`. -/
def db63c2_44 : Bank ℕ :=
  .fork db63c2_40 db63c2_43

/-- A part of `db63c2`. -/
def db63c2_45 : Bank ℕ :=
  .fork db63c2_37 db63c2_44

/-- A part of `db63c2`. -/
def db63c2_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe04700) (.leaf 0x823a26d0fa819))
      (.leaf 0x6495c6ae03)) (.fork (.fork (.leaf 0x406ceb671f) (.leaf 0x1c5fd17c1355669c3))
      (.leaf 0x1922c8c339d7a09a0))) (.fork (.fork (.fork (.leaf 0x829414209d04c)
      (.leaf 0xbf8bd09e0c833)) (.leaf 0x75f)) (.fork (.leaf 0x2d7a9a5)
      (.leaf 0x38bf80ebffdfeafe4ab2)))) (.fork (.fork (.fork (.fork (.leaf 0x15b6ad5)
      (.leaf 0x1924c885f6a064775)) (.leaf 0x718e0b7053)) (.fork (.fork (.leaf 0x3c350fa82d)
      (.leaf 0x76b)) (.leaf 0x22f3061))) (.fork (.fork (.fork (.leaf 0x347fa39) (.leaf 0x208695e))
      (.leaf 0x16ceb6244e1e10aa3)) (.fork (.leaf 0x37d578ab6b)
      (.leaf 0x45e626c95a4ac22e8f4271e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1126891)
      (.leaf 0x3834ef4778)) (.leaf 0x68c5e82f23)) (.fork (.fork (.leaf 0x6474f3a775) (.leaf 0x8bb))
      (.leaf 0x15a09b8))) (.fork (.fork (.fork (.leaf 0x2ddb6eb) (.leaf 0x45d12bc7a7))
      (.leaf 0x2fad6be81737f99cc9a1)) (.fork (.leaf 0x1e5ead1)
      (.leaf 0x36a515e82b388155e9ab4d425790fa79c)))) (.fork (.fork (.fork (.fork (.leaf 0x1c46e1f)
      (.leaf 0xbffdba22ff06171b2f056fcab04121e8cec071f)) (.leaf 0x6476ddb6c5)) (.fork
      (.leaf 0x649d17e88d) (.leaf 0x5bc9c649d1))) (.fork (.fork (.fork (.leaf 0x1917)
      (.leaf 0x17ffbf72ab517e76a)) (.leaf 0x16e0b6b2ef50ec75e)) (.fork (.leaf 0x3c8d9e6c8f)
      (.leaf 0xece703)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799)
      (.leaf 0x341d14e78f)) (.leaf 0x5af5e32f09)) (.fork (.fork (.leaf 0x26f6775)
      (.leaf 0x5bcedad1375c09e98f487a2)) (.leaf 0x71a3881c18dbc))) (.fork (.fork (.fork
      (.leaf 0x22d3165) (.leaf 0x17fabfa45ce086cfa5e22ab116887d)) (.leaf 0x2b9d4b68b741597ec8b1))
      (.fork (.leaf 0x689537a9a9) (.leaf 0xcdd)))) (.fork (.fork (.fork (.fork (.leaf 0x191cc8c)
      (.leaf 0x17ff823b8d578895945822bd120882)) (.leaf 0x60362fb143)) (.fork (.fork
      (.leaf 0x2bba8bf) (.leaf 0x829)) (.leaf 0x7a538c98047a3))) (.fork (.fork (.fork
      (.leaf 0x103b) (.leaf 0x2fcb6d9b64458207cbdf5682b39558a664d5a1e0edc75d))
      (.leaf 0x1a2ec8b45b9e7cae1)) (.fork (.leaf 0x2fe6bc7) (.leaf 0x1d80eb875a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x136a9b3) (.leaf 0x5fbe084cfd)) (.leaf 0x5ffe0af025)) (.fork
      (.fork (.leaf 0x2b85162807) (.leaf 0x16f7)) (.leaf 0x1e1edf7))) (.fork (.fork (.fork
      (.leaf 0x180ec06602b011806) (.leaf 0x8b2c146066e0c5eaaac94d8833))
      (.leaf 0x1808b784181c609d1)) (.fork (.leaf 0x5ba55c2aa5) (.leaf 0x78737d978c768)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1e72f35) (.leaf 0x89bb8814d876b)) (.leaf 0x6d270037ed)) (.fork
      (.leaf 0x3b452b2945) (.leaf 0xb78334d774aa2))) (.fork (.fork (.fork (.leaf 0x1796769)
      (.leaf 0xb79c10de98f11783380955076a)) (.leaf 0x7a03cb1c0cdd86e2)) (.fork (.leaf 0x3cb5c2ada7)
      (.leaf 0x17f4bf52f150f8764))))))

/-- A part of `db63c2`. -/
def db63c2_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6767) (.leaf 0x1a39c91e005e9a79d))
      (.leaf 0x718dc56e21)) (.fork (.fork (.leaf 0x450ced672f) (.leaf 0x44dd5669c3))
      (.leaf 0x115c89a44321c9058822))) (.fork (.fork (.fork (.leaf 0x226f133)
      (.leaf 0xd9edfd6fe2bc455621f4f3a764)) (.leaf 0x1bc0dd66dc36b96d4825)) (.fork
      (.leaf 0x2fe69bf) (.leaf 0xbf35f72284f12)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e52f2178cbc4) (.leaf 0x8bc3d357a0b8a4d7251112c79d)) (.leaf 0x5f7e2a3141)) (.fork
      (.fork (.leaf 0x226e877) (.leaf 0xdae)) (.leaf 0x344716b))) (.fork (.fork (.fork
      (.leaf 0xdd7) (.leaf 0x821c0f57bca6c)) (.leaf 0x3200acf)) (.fork (.leaf 0x45257a2b8b)
      (.leaf 0xec1f18746117079b33a17a0bce56aa220f1e703))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1296945) (.leaf 0x2b2d136783)) (.leaf 0x456e086fe9)) (.fork (.fork
      (.leaf 0x247500a7fb) (.leaf 0x3d01e0ce33)) (.leaf 0x10ea825))) (.fork (.fork (.fork
      (.leaf 0x2fdf7eb) (.leaf 0x3889c30828)) (.leaf 0x2fd56d282138499f49b9)) (.fork
      (.leaf 0x2282ab3) (.leaf 0x32356ea45a22c115c79d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1e12f07) (.leaf 0x180ebffdfeafe56ed8b94166078db15e229a4f3a764))
      (.leaf 0x760ede76e9)) (.fork (.leaf 0x2b7d38e91d) (.leaf 0xb705b5977a876))) (.fork (.fork
      (.fork (.leaf 0x26acef66e5) (.leaf 0x5f9e0870327a6bd2956676a))
      (.leaf 0x3449a1a6782f65120778)) (.fork (.leaf 0x5fcda0acdf) (.leaf 0x3c41e0c945)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x106682d)
      (.leaf 0x68a2ff516e82b2f615589c24579df0ef06e5)) (.leaf 0x5f65e32f0f)) (.fork (.fork
      (.leaf 0x5f64ee2767) (.leaf 0x226ef06)) (.leaf 0x6422db14a8824))) (.fork (.fork (.fork
      (.leaf 0x2d8b6c1) (.leaf 0xbec5b0206099f)) (.leaf 0xab255429b14b091f)) (.fork
      (.leaf 0x37b554aa55) (.leaf 0xb804d7a1f4ffa724)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1bd8dea) (.leaf 0x411dc6aaa54aca2c0f3a75c)) (.leaf 0x6d562fb15f)) (.fork
      (.leaf 0x5f6511287f) (.leaf 0x456a08489d))) (.fork (.fork (.fork (.leaf 0x13ab)
      (.leaf 0x229503478f)) (.leaf 0x71138616da828)) (.fork (.leaf 0x3452bdf)
      (.leaf 0x45aa2d1164))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14daa67)
      (.leaf 0xf1278436c16fe725)) (.leaf 0x68ae0a303d)) (.fork (.fork (.leaf 0x1bb6829)
      (.leaf 0x1e22724)) (.leaf 0x2292ed3))) (.fork (.fork (.fork (.leaf 0x324b923)
      (.leaf 0x68ab448bdf)) (.leaf 0x9aa4d0256928c91d)) (.fork (.leaf 0x3202ad1)
      (.leaf 0xd17e4671f6f4d7a2bc417a0bce45a2258f4c7a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x203901a) (.leaf 0xe2fe03afff7fabf95fbab41488)) (.leaf 0x718723390f)) (.fork
      (.leaf 0x207e9ad) (.leaf 0xdbd))) (.fork (.fork (.fork (.leaf 0x1c1a77d) (.leaf 0x2086cfb))
      (.leaf 0x8334171932a6c)) (.fork (.leaf 0x5b2dc16ded) (.leaf 0xd1f68d17bc9ae))))))

/-- A part of `db63c2`. -/
def db63c2_48 : Bank ℕ :=
  .fork db63c2_46 db63c2_47

/-- A part of `db63c2`. -/
def db63c2_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e72b) (.leaf 0x180179ca258f3a760))
      (.leaf 0x68f5c6ae0d)) (.fork (.fork (.leaf 0x4174f3a725) (.leaf 0xe2fbd095668ae))
      (.leaf 0x1b50da333ed5949b2))) (.fork (.fork (.fork (.leaf 0x20b7059) (.leaf 0xc8764320a3033))
      (.leaf 0x139693f3cd9c3c78d)) (.fork (.leaf 0x2dca9c7) (.leaf 0xc85)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1700b7e) (.leaf 0x68c32470465bb257d162770)) (.leaf 0x5b862d7137)) (.fork
      (.fork (.leaf 0x3d3d17e833) (.leaf 0xaae)) (.leaf 0x2feb04d))) (.fork (.fork (.fork
      (.leaf 0xe32718b8c1c5e) (.leaf 0x33ed14e78f)) (.leaf 0x17e6bee4509e24aaf)) (.fork
      (.leaf 0x3d25802b75) (.leaf 0x60062f271e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x116a8b1) (.leaf 0x17f98a0b3f55a0aca)) (.leaf 0x718de86f39)) (.fork (.fork
      (.leaf 0x68e4f42779) (.leaf 0x1057)) (.leaf 0xf18))) (.fork (.fork (.fork (.leaf 0x2fbb7d7)
      (.leaf 0x117279cb8d1564a6c)) (.leaf 0x2fbc9ad)) (.fork (.leaf 0x41255a2a6d)
      (.leaf 0x38d3a39d1a68ab4449ae)))) (.fork (.fork (.fork (.fork (.leaf 0x1c6ae33)
      (.leaf 0xb744185b5eb8155221d0f4c7a0)) (.leaf 0x6d2edd76d7)) (.fork (.leaf 0x68fd17e897)
      (.leaf 0xc873cd9a0cad5))) (.fork (.fork (.fork (.leaf 0x2064e026d9) (.leaf 0x821c0c94cc87c))
      (.leaf 0x2fe4bc9)) (.fork (.leaf 0x45459e2ca1) (.leaf 0x208acfd)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1034818) (.leaf 0x6006de679d)) (.leaf 0x5bade86f07)) (.fork
      (.fork (.leaf 0x5b54f0a75d) (.leaf 0x44dd5467a6)) (.leaf 0x3249910bed4dea4c5032))) (.fork
      (.fork (.fork (.leaf 0x22eb171) (.leaf 0x1050824)) (.leaf 0x44121e10507fb)) (.fork
      (.leaf 0x760d3a69c9) (.leaf 0x600afdd5c2a3f)))) (.fork (.fork (.fork (.fork (.leaf 0x19facfb)
      (.leaf 0x6d12fff6e8b6bc11de84f31784b851beeab255826d528c8b143ea090eb8720))
      (.leaf 0x68962cb151)) (.fork (.fork (.leaf 0x5b5513a875) (.leaf 0x1169))
      (.leaf 0x7683b196e8833))) (.fork (.fork (.fork (.leaf 0x117b)
      (.leaf 0xbf8db59e84e1e6832f197009c24e0251914e82c)) (.leaf 0x1a3ec9345f9e9caeb)) (.fork
      (.leaf 0x3202bd5) (.leaf 0x38b1c54e28))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13a49d0) (.leaf 0x70f34195489c24e021d8f1e765)) (.leaf 0x64960cf033)) (.fork (.fork
      (.leaf 0x337d0fe81b) (.leaf 0x3ce5e5ab7e)) (.leaf 0x1c12db9))) (.fork (.fork (.fork
      (.leaf 0x322790f) (.leaf 0x1a34d195ffe2850585efaf55564a6c4d626912bc94b45a22c911a768))
      (.leaf 0x77a3b81ca8e046ef)) (.fork (.leaf 0x5fc55a2ab3)
      (.leaf 0xc04e006066bcb5bfab7d2b271e)))) (.fork (.fork (.fork (.fork (.leaf 0x7a73d31e94f48)
      (.leaf 0x2fdcbc743e1dace5e71e)) (.leaf 0x76070137ff)) (.fork (.leaf 0x3cdd37e947)
      (.leaf 0xda833f55949b2))) (.fork (.fork (.fork (.leaf 0x339cede701) (.leaf 0x821b3ed5648af))
      (.leaf 0x71b38b1906a58)) (.fork (.leaf 0x4165c52db1) (.leaf 0x7a53d016ec946))))))

/-- A part of `db63c2`. -/
def db63c2_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefa77b) (.leaf 0x7a13cc138694b))
      (.leaf 0x4185e92ec7)) (.fork (.fork (.leaf 0x45fcf4e72f) (.leaf 0x11378232f294da7a6))
      (.leaf 0x30057eebed5682910f10))) (.fork (.fork (.fork (.leaf 0x22a5150)
      (.leaf 0x2feacfb5e22ab10fa764)) (.leaf 0x881)) (.fork (.leaf 0x643537a99f) (.leaf 0xc97))))
      (.fork (.fork (.fork (.fork (.leaf 0x17b6bd9) (.leaf 0x17ee9d04e4a2e11627a0))
      (.leaf 0x5fe62d7141)) (.fork (.fork (.leaf 0x292688d) (.leaf 0xe23))
      (.leaf 0x78737d978c767))) (.fork (.fork (.fork (.leaf 0xf03) (.leaf 0x45e571682d))
      (.leaf 0x1a28c8845a1e70ad7)) (.fork (.leaf 0x2daebc1) (.leaf 0xc00a6b912c79d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x134a99f) (.leaf 0x67ea274f1a783)) (.leaf 0x5bc60c301b))
      (.fork (.fork (.leaf 0x2a8d0e6805) (.leaf 0xd1c4505e70bdf)) (.leaf 0x1712b7f))) (.fork (.fork
      (.fork (.leaf 0x2ff77f9) (.leaf 0x821af192be8b5)) (.leaf 0x2fe49c1)) (.fork (.leaf 0x2d7aaa9)
      (.leaf 0x8beaf6938495e)))) (.fork (.fork (.fork (.fork (.leaf 0x1e30f16)
      (.leaf 0x1e88f1044b2230f4c725)) (.leaf 0x68a6ff77e5)) (.fork (.leaf 0x1c069a3)
      (.leaf 0xe2f2fe515c796))) (.fork (.fork (.fork (.leaf 0x2b34f0a6ef) (.leaf 0x2087032))
      (.leaf 0x1c60da42fdd160798)) (.fork (.leaf 0x346ecf3) (.leaf 0x40f2064a67)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x44122010fc87c) (.leaf 0x11748b040ca018dda6e5))
      (.leaf 0x600de8af11)) (.fork (.fork (.leaf 0x6024f42765) (.leaf 0x1803))
      (.leaf 0xcd45de2a910e875c))) (.fork (.fork (.fork (.leaf 0x2daf6d5)
      (.leaf 0x8ae44d22190e482c)) (.leaf 0x7883c19d94947)) (.fork (.leaf 0x38cd5d6a55)
      (.leaf 0x10424daa26d0fa819)))) (.fork (.fork (.fork (.fork (.leaf 0x1c1ee0b)
      (.leaf 0xb76c15d4da7a6)) (.leaf 0x76062f316f)) (.fork (.leaf 0x63e5122887)
      (.leaf 0xbf541099f49b3))) (.fork (.fork (.fork (.leaf 0x15cf)
      (.leaf 0x5ffefdd0435e3af110f8764)) (.leaf 0x8294121702724)) (.fork (.leaf 0x37d59bac83)
      (.leaf 0xc84641b209900))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1566aad)
      (.leaf 0x8994069774876)) (.leaf 0x68fe0cb03d)) (.fork (.fork (.leaf 0x387d14e825)
      (.leaf 0x1165)) (.leaf 0x3232f41))) (.fork (.fork (.fork (.leaf 0xd1a68cb461a2e)
      (.leaf 0xbf6c10d794bc85e32b4159c71e)) (.leaf 0x2f797a8a41)) (.fork (.leaf 0x71855c2ad7)
      (.leaf 0x300303e7a72fe56fe9ae4afa258f4071e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x81f40f2075038) (.leaf 0xb675b12270f08)) (.leaf 0x7607473a2f)) (.fork
      (.leaf 0x452534295b) (.leaf 0x8be45a228072f))) (.fork (.fork (.fork (.leaf 0x1e22769)
      (.leaf 0x1043)) (.leaf 0x16f0b733355774aa2)) (.fork (.leaf 0x6005c52df7)
      (.leaf 0x2e212b0728))))))

/-- A part of `db63c2`. -/
def db63c2_51 : Bank ℕ :=
  .fork db63c2_49 db63c2_50

/-- A part of `db63c2`. -/
def db63c2_52 : Bank ℕ :=
  .fork db63c2_48 db63c2_51

/-- A part of `db63c2`. -/
def db63c2_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a721) (.leaf 0x89bc0690e4760))
      (.leaf 0x688dc3ee0d)) (.fork (.fork (.leaf 0x40f4efa725) (.leaf 0x783aacd3708ae))
      (.leaf 0x1a3ad1833c57b49aa))) (.fork (.fork (.fork (.leaf 0x82e416a0b1056)
      (.leaf 0x2ff57f182bc13208cf426832aa13808bf453a26cf2c78d)) (.leaf 0x773)) (.fork
      (.leaf 0x2da29b5) (.leaf 0x1a31710382dc04cf3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x16d8b6a) (.leaf 0x7a52dd928c8b1)) (.leaf 0x71be0cf053)) (.fork (.fork
      (.leaf 0x3cdd14e82f) (.leaf 0xbc7)) (.leaf 0x2fbf03f))) (.fork (.fork (.fork
      (.leaf 0xdab6d536a5b50) (.leaf 0x2086f11719af78efe725)) (.leaf 0x2d78aa7)) (.fork
      (.leaf 0x3b4d716b77) (.leaf 0x324d924c9164722f3033))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x114c8a4) (.leaf 0x1e3cf0a703)) (.leaf 0x6d25e82f2d)) (.fork (.fork
      (.leaf 0x6894f1a779) (.leaf 0xe2b)) (.leaf 0xc0057427411707a0))) (.fork (.fork (.fork
      (.leaf 0x2def6f3) (.leaf 0xbfdc5f22e495f)) (.leaf 0x17e6b6740f9c1c9a9)) (.fork
      (.leaf 0x409555aa67) (.leaf 0x16f47199e98f447a0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c5ae29) (.leaf 0x2fff6f6b7444da0c2bcb5bf2db50e88293d31e80ed6724))
      (.leaf 0x6896dbb6c9)) (.fork (.leaf 0x68bd15e891) (.leaf 0x17e0beb3c319b8aaf))) (.fork (.fork
      (.fork (.leaf 0x1c6b) (.leaf 0xc015fb9566883)) (.leaf 0x17f8bf72f15100768)) (.fork
      (.leaf 0x40959bac97) (.leaf 0x10fe81b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf4e7a3) (.leaf 0x4482219058818)) (.leaf 0x5b65e62f09)) (.fork (.fork
      (.leaf 0x5adcece75d) (.leaf 0x2def6e07883c1d546a55)) (.leaf 0x106482840f2000ff6))) (.fork
      (.fork (.fork (.leaf 0x22e316f) (.leaf 0x1802bfd5fd2fe31728ae456a0789c045a22b9120725))
      (.leaf 0x3b51d80e486e3)) (.fork (.leaf 0x68e53a29a9) (.leaf 0xe306d21160798)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19bccdc) (.leaf 0x5b620ad04771aa56516075c)) (.leaf 0x64562e7147))
      (.fork (.fork (.leaf 0x5b1511a879) (.leaf 0xad1)) (.leaf 0x6dc36b96d4825))) (.fork (.fork
      (.fork (.leaf 0x1117) (.leaf 0x104381922b9032778)) (.leaf 0x1a3ac9145e9e94ae9)) (.fork
      (.leaf 0x60057f2bc7) (.leaf 0x2259124890))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13869bd) (.leaf 0x1921c8edf722bd1417142f197888af43e9da0ecc6d9))
      (.leaf 0x64460a7033)) (.fork (.fork (.leaf 0x17aa88b) (.leaf 0x3ce57be95e))
      (.leaf 0x1e82e29))) (.fork (.fork (.fork (.leaf 0x320f905) (.leaf 0x68ae086a6c4d2252d11872f))
      (.leaf 0x180ab794189c649d3)) (.fork (.leaf 0x2fbeaaf) (.leaf 0x18015592abd2b071e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7a23d09e80f3e) (.leaf 0xbfa5fa90f876b)) (.leaf 0x718f00b7f9))
      (.fork (.leaf 0x3c65342947) (.leaf 0xc90339d79c99e))) (.fork (.fork (.fork
      (.leaf 0x328ce56703) (.leaf 0x821bd2d9f6ab2)) (.leaf 0x8b8457206d0087fa)) (.fork
      (.leaf 0x4075bdadb1) (.leaf 0x38c16d4a52))))))

/-- A part of `db63c2`. -/
def db63c2_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bf1df0ef4778) (.leaf 0xc91e00626e79d))
      (.leaf 0x760dc66e29)) (.fork (.fork (.leaf 0x4594f1a729) (.leaf 0x44dd3847a7))
      (.leaf 0x82d411a064eca))) (.fork (.fork (.fork (.leaf 0x2273137) (.leaf 0xd9ea2b914e89a))
      (.leaf 0x1df0eee7683b196e8833)) (.fork (.leaf 0x63e535299f) (.leaf 0x3244f4a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x17a2bcf) (.leaf 0x648e08ebd05c4a220f4679d))
      (.leaf 0x5fbe2bf143)) (.fork (.fork (.leaf 0x22e68b5) (.leaf 0xf37))
      (.leaf 0x76436c170071f))) (.fork (.fork (.fork (.leaf 0xe13)
      (.leaf 0x38819f6acc4d5a2c514a7a63d01e3cef06ee)) (.leaf 0x344d90e8b33cd9a0cad5)) (.fork
      (.leaf 0x5b157aabc1) (.leaf 0x3449a1a5ef2f71120778))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12be959) (.leaf 0x5562a894cca52)) (.leaf 0x5ad604b01b)) (.fork (.fork
      (.leaf 0x26cd1367fb) (.leaf 0x7a53d11c1aadb)) (.leaf 0x154aa55))) (.fork (.fork (.fork
      (.leaf 0x17fabfc5fdafe97f2) (.leaf 0xbffc5f62b49c24d2257929487d40c1e9cf2e71e))
      (.leaf 0x17fab714149c449bd)) (.fork (.leaf 0x22d2ad9) (.leaf 0x13849b8)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1e26f0d) (.leaf
      (words [0x9b945a21f4f4c76b, 0xe90ec65672b294ce, 0x1720b1046819bd29, 0x3368e6dd117f8b44,
      0x1c6ce]))) (.leaf 0x64870137d7)) (.fork (.leaf 0x2fdd38e927) (.leaf 0xc8864197a288a)))
      (.fork (.fork (.fork (.leaf 0x2a8ceb66ed) (.leaf 0xd0de49b24992081938595b69a944b1e74eea770))
      (.leaf 0x1a28d0f2f6d12877c)) (.fork (.leaf 0x64059face7) (.leaf 0xbf05b21c109a9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10f2873) (.leaf 0x16e5)) (.leaf 0x5fc5e62f13))
      (.fork (.fork (.leaf 0x5fd4f1a765) (.leaf 0x1171)) (.leaf 0x64b2df94cc71e))) (.fork (.fork
      (.fork (.leaf 0x2d9f6c9) (.leaf 0x16deb6a2eed0e875c)) (.leaf 0xbc45dd2df96d4929)) (.fork
      (.leaf 0x1c1aa59) (.leaf 0x1d6ce3e701)))) (.fork (.fork (.fork (.fork (.leaf 0x1c16e09)
      (.leaf 0x22d0f4e725)) (.leaf 0x71962e7169)) (.fork (.leaf 0x5fd514a87d)
      (.leaf 0x17d8b6040c19d099f))) (.fork (.fork (.fork (.leaf 0x14b7)
      (.leaf 0x16deb6e45d22d7160821b85978caac53321e0eea760)) (.leaf 0x79d3cc16ee832)) (.fork
      (.leaf 0x760d806bf9) (.leaf 0xb765baadd16e4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1552aa3) (.leaf 0x6423208bd5)) (.leaf 0x68ce0b703d)) (.fork (.fork
      (.leaf 0x380d116829) (.leaf 0x721)) (.leaf 0x2fb2f0f))) (.fork (.fork (.fork
      (.leaf 0x3443a1d) (.leaf 0x410d34895e)) (.leaf 0x9ae4d2257929491f)) (.fork (.leaf 0x3446ad7)
      (.leaf 0x22fd06781e3d39e20725)))) (.fork (.fork (.fork (.fork (.leaf 0x206b02f)
      (.leaf 0xe31b8a9c50a59)) (.leaf 0x717f45fa25)) (.fork (.leaf 0x20a29c3)
      (.leaf 0x71815ac9be))) (.fork (.fork (.fork (.leaf 0x1c6a7a7) (.leaf 0x410de96ab2))
      (.leaf 0x8bf45d194695e)) (.fork (.leaf 0x5ba5c52ded) (.leaf 0x3d31e70f10))))))

/-- A part of `db63c2`. -/
def db63c2_55 : Bank ℕ :=
  .fork db63c2_53 db63c2_54

/-- A part of `db63c2`. -/
def db63c2_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xece765)
      (.leaf 0xc8c6006de16c07a73d29e90f105eaaf19788aa844b21e0ed0760)) (.leaf 0x6d4dc66e15)) (.fork
      (.fork (.leaf 0x223272f) (.leaf 0x8baaacd38672f)) (.leaf 0x1c6ae3034155ac9be))) (.fork (.fork
      (.fork (.leaf 0x20cf061) (.leaf 0xbf541099f49b6)) (.leaf 0x27552927a538c98047a3)) (.fork
      (.leaf 0x2fca9af) (.leaf 0xbfdae2d37272e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e02ef9778bba) (.leaf 0x2ffd15e4141e74ed672f)) (.leaf 0x5bb62e7137)) (.fork (.fork
      (.leaf 0x20b68b3) (.leaf 0x16b4)) (.leaf 0x2fbf141))) (.fork (.fork (.fork
      (.leaf 0x1c6ee3671ab8d1c66) (.leaf 0x410e07af1067daf78f1e725))
      (.leaf 0x34359028ad3ca99f4acd)) (.fork (.leaf 0x415d7eeb7f)
      (.leaf 0x60062d4d0656aa29d06482c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x123c91c)
      (.leaf 0xbf0dad62bcbda5ec21f4ef0760)) (.leaf 0x760de96f41)) (.fork (.fork
      (.leaf 0x6d24f32785) (.leaf 0x22d0bcb4dca69129471e)) (.leaf 0xe5271f))) (.fork (.fork (.fork
      (.leaf 0x2fcb7e1) (.leaf 0x17ff8bf45e22e515a79cb8d14d88ae)) (.leaf 0x2fd56d282138499f49b5))
      (.fork (.leaf 0x41655c2a69) (.leaf 0x11375e0aabd0e875c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d9aec9) (.leaf 0x5ffedd10615e0adf95608bf4149e8cec071f)) (.leaf 0x6d56def6d7))
      (.fork (.leaf 0x6d4d17689d) (.leaf 0x68ba2dcae1))) (.fork (.fork (.fork (.leaf 0x2274f0a6db)
      (.leaf 0x2fd904370638099f8acd55729a137289d)) (.leaf 0x1910c832f3d114772)) (.fork
      (.leaf 0x5b459facd3) (.leaf 0x2fdacfd)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1052823) (.leaf 0x11724dc1e9cf2e77a)) (.leaf 0x5bb5e8af09)) (.fork (.fork
      (.leaf 0x5bb4f3a761) (.leaf 0x301b17d)) (.leaf 0x147c926))) (.fork (.fork (.fork
      (.leaf 0x22ff179) (.leaf 0xede701)) (.leaf 0xaae55229a14a891d)) (.fork (.leaf 0x30055d2a3f)
      (.leaf 0xcf1)))) (.fork (.fork (.fork (.fork (.leaf 0x1b60dae) (.leaf
      (words [0x8b143aa0c8f3a75c, 0x7889b54d4251917e, 0xd09e62f10784b8c1, 0x7b5bd2de16d8823b,
      0x17ffb]))) (.leaf 0x6d162e715b)) (.fork (.leaf 0x5bb516a879) (.leaf 0x8a340b979c887)))
      (.fork (.fork (.fork (.leaf 0x1293) (.leaf 0x116b821b8595b69c04539e3ceba72a))
      (.leaf 0x2b695a0a41)) (.fork (.leaf 0x648d806bd1) (.leaf 0x207d03c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x14b2a53) (.leaf 0x68d135c8bf44b9de8ef0725)) (.leaf 0x688609303f))
      (.fork (.fork (.leaf 0x33f513a81b) (.leaf 0x3ce5e58959)) (.leaf 0x2dbee1f))) (.fork (.fork
      (.fork (.leaf 0x323b91b) (.leaf 0x17ff821a9b134895e)) (.leaf 0x44b2231064805)) (.fork
      (.leaf 0x5ffd5beaad) (.leaf 0xd1f649a2fcf4e)))) (.fork (.fork (.fork (.fork (.leaf 0x1e9af4b)
      (.leaf 0xb76a2d0f4c76b)) (.leaf 0x6d37237907)) (.fork (.leaf 0x20669a5) (.leaf 0xf4c79c)))
      (.fork (.fork (.fork (.leaf 0x3414f1a701) (.leaf 0x410d340832)) (.leaf 0xf4a7a032356ec946))
      (.fork (.leaf 0x45adc46dbf) (.leaf 0x419a0b8a6c))))))

/-- A part of `db63c2`. -/
def db63c2_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0xd1a64722e8f44))
      (.leaf 0x4595e6aed1)) (.fork (.fork (.leaf 0x251679d) (.leaf 0x89baf294da7a6))
      (.leaf 0x6d532496f4aee5311e98e34))) (.fork (.fork (.fork (.leaf 0x22c315b)
      (.leaf 0xd0ddfeafe97ea8b9c58626ccfd5e22ab116887d)) (.leaf 0x895)) (.fork (.leaf 0x64853a299f)
      (.leaf 0x64055a0ace)))) (.fork (.fork (.fork (.fork (.leaf 0x17f0bf6)
      (.leaf 0xc075bda0cce36)) (.leaf 0x60162e7141)) (.fork (.fork (.leaf 0x2b42883) (.leaf 0xa58))
      (.leaf 0x79138297b477f))) (.fork (.fork (.fork (.leaf 0xfeb)
      (.leaf 0x347fa2bbfa5f822e10438192b2938476e)) (.leaf 0x344d90e8b33cd9a0cadb)) (.fork
      (.leaf 0x5f9d7bebcb) (.leaf 0x4d426792b0944))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x135e9a9) (.leaf 0x22d6e205efa2bd1108864149de8e5c72a)) (.leaf 0x5fae087025)) (.fork
      (.fork (.leaf 0x2b2d136805) (.leaf 0xe33)) (.leaf 0x19d2c8f))) (.fork (.fork (.fork
      (.leaf 0x300b7ff) (.leaf 0x1b56daa68e62b4bdf5c5ab2d3689a44d122f915c8874171e64ef0725))
      (.leaf 0x1800b744161c509c7)) (.fork (.leaf 0x5b655a2aa9) (.leaf 0xc022ac917e769)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1e62f2d) (.leaf 0x38b14b08bf)) (.leaf 0x68befff7e1)) (.fork
      (.leaf 0x1c2e9b7) (.leaf 0x71832156d4a52))) (.fork (.fork (.fork (.leaf 0x2b84f326ef)
      (.leaf 0x410de72ab2)) (.leaf 0x1c68da8300d1707a0)) (.fork (.leaf 0x38ced07)
      (.leaf 0x70f38516da824)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x111a887)
      (.leaf 0xc8c64520b7033)) (.leaf 0x643de6ef19)) (.fork (.fork (.leaf 0x6414f0a771)
      (.leaf 0x1a31)) (.leaf 0xce85e82681110770))) (.fork (.fork (.fork (.leaf 0x2dc36df)
      (.leaf 0xbf8c5f22e51688ad3ce1c2cbd853626ad348890)) (.leaf 0x8a044d9b7895b)) (.fork
      (.leaf 0x1e12aa7) (.leaf 0xc025fe2fe8bc75e222fd0f8764)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7113881c3ce1c) (.leaf 0xbffdba226d06178838d1782b813d31e88f40724))
      (.leaf 0x6426db36c5)) (.fork (.leaf 0x643d14e889) (.leaf 0xb6f3879a0c9bf))) (.fork (.fork
      (.fork (.leaf 0x17e3) (.leaf 0x2fd904467e2ef1558a664dca275050785)) (.leaf 0x8b5458171672e))
      (.fork (.leaf 0x3b45942c8d) (.leaf 0xda66d2b691b44))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15a2acb) (.leaf 0xd17e41e2ff1748a140c9e5ae1f5672ac93729a54a52208ed0728))
      (.leaf 0x6d160af047)) (.fork (.fork (.leaf 0x1de6833) (.leaf 0x1e2094b)) (.leaf 0x1039)))
      (.fork (.fork (.fork (.leaf 0x3467a31) (.leaf 0x10435efa9b12bc94a)) (.leaf 0x81f40d1d98a67))
      (.fork (.leaf 0x369d6eeb6d) (.leaf 0xc8ce0062f30337a72fe4f4071e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x208f043) (.leaf 0x2ffd6e9b7045fe2bcf075e5adf95b4aa85332090f3a724))
      (.leaf 0x76078d3c5f)) (.fork (.leaf 0x459537a959) (.leaf 0x2de4e32))) (.fork (.fork (.fork
      (.leaf 0x1e9a7a7) (.leaf 0x1a1b)) (.leaf 0x1808bff337d788aac)) (.fork (.leaf 0x644dc42e03)
      (.leaf 0x105882941214d0a66))))))

/-- A part of `db63c2`. -/
def db63c2_58 : Bank ℕ :=
  .fork db63c2_56 db63c2_57

/-- A part of `db63c2`. -/
def db63c2_59 : Bank ℕ :=
  .fork db63c2_55 db63c2_58

/-- A part of `db63c2`. -/
def db63c2_60 : Bank ℕ :=
  .fork db63c2_52 db63c2_59

/-- A part of `db63c2`. -/
def db63c2_61 : Bank ℕ :=
  .fork db63c2_45 db63c2_60

/-- A part of `db63c2`. -/
def db63c2_62 : Bank ℕ :=
  .fork db63c2_30 db63c2_61

/-- The clauses of the refutation of the board 63c2. -/
def db63c2 : Bank ℕ :=
  db63c2_62

end RACatalog.S4N0.RA2997
