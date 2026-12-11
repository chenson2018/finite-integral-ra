/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_31 of $2997_{3013}$

The board of the chart 31 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_31.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_31. -/
def board8_31 : Board :=
  ⟨28,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b584420828318, 0x7bdef7bdef7ad6b5,
        0xb588410448f7bdef, 0xef7bdef7ad6b5ad6, 0x8208888f7bdef7bd, 0xbdef7ad6b5ad6b58,
        0x1088f7bdef7bdef7, 0xf7ad6b5ad6b58411, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58222104,
        0xbdef7bdef7bdef7a, 0x20c6306d6b5ad0f7, 0x31ac6358d6321083, 0x609ad6b5ad031bc8,
        0xd631ad641908418c, 0xad6b5ad03191e318, 0x2108b58c8318c131, 0xb5ad0f1bdeb1ad64,
        0x8b59063182631ad6, 0xd037bdeb210835ac, 0x8c6304c6322d6b5a, 0x7bc645ac8b591641,
        0x98c641ad6b5ad0f, 0xe45916b22d6320c6, 0xc8422d6b5ad0f78d, 0x2d6318c6318c1318,
        0x22d6b5ad0f20c6b2, 0x45ac631826319064, 0xef7bc6478c6b18c6, 0xdef04c641ad6323d,
        0xbc6f7bc6378def1b, 0xf8c6322d641bdef7, 0xf78de37bc6f78de0, 0x6b5908b5bdef7bc6,
        0xdef18c6318c1f78c, 0x2c8b1bdef7bc6f7b, 0x7bc63182637ac6b2, 0x35bdef7bc6f7bde3,
        0xe304c6f1ac645ac8, 0xdef7bc6f7bde378d, 0x8c6f7906b58c831b, 0x7bc637bdef7bde09,
        0x378d6b2116b1bdef, 0x6f7bde318c1f78c6, 0xd64591635bdef7bc, 0xbde31826f1bc6f18,
        0x590631bdef7bc6f7, 0xf04c6f7bc6f78c8b, 0x631bdef7bc6f1bde, 0xc6f18de31ad6422d,
        0x3def7bc6f7bde0f8, 0x7bdef18c6f1bdef2, 0xf7bc6fffe1f7bdef, 0xe378c637bde47bde,
        0xc6ffc3ff7bdef7bd, 0xbc8f7bc631bdef7b, 0x87fff1bdef7bdef7, 0xf78de31bdef7bc6f,
        0xff7bde37bdef791e, 0xfff]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x10074000000000, 0x0, 0xb8000000000000, 0x2, 0x0, 0xf1, 0x0, 0x712000, 0x0, 0x928040000,
        0x0, 0xa44080000000, 0x0, 0x44001c0000000000, 0x0, 0x2c0000000000000, 0x808])⟩

/-- A part of `db8_31`. -/
def db8_31_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x49b221cb93)) (.fork
      (.leaf 0x370d726b6b) (.leaf 0x94549b14da95e))) (.fork (.fork (.leaf 0x1bc4de0)
      (.leaf 0x29d92bc09b)) (.fork (.leaf 0x294c749) (.leaf 0x531e75f297)))) (.fork (.fork (.fork
      (.leaf 0x14eea73) (.leaf 0x8ba4531b7295e)) (.fork (.leaf 0x31faced) (.leaf 0xdeb))) (.fork
      (.fork (.leaf 0x24ee9b9) (.leaf 0x1391)) (.leaf 0xeee7723b69b48947)))) (.fork (.fork (.fork
      (.fork (.leaf 0x100c804) (.leaf 0xc7e524a064ce7)) (.fork (.leaf 0x649d80ebd5)
      (.leaf 0x1db8da6))) (.fork (.fork (.leaf 0x298f4c1) (.leaf 0x8a0)) (.fork
      (.leaf 0x4a0221c84d) (.leaf 0x954)))) (.fork (.fork (.fork (.leaf 0x32c1958caa)
      (.leaf 0x347999cc8d)) (.fork (.leaf 0x649e98f495) (.leaf 0x45fe24895e))) (.fork (.fork
      (.leaf 0x45d55caa77) (.leaf 0x138495e)) (.leaf 0xce666932a9918a4b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xdde6ed) (.leaf 0x1a3eb7b4eba2fcc03)) (.fork (.leaf 0x26f6bd5)
      (.leaf 0x180eb7b347d9dacb1))) (.fork (.fork (.leaf 0x1db8eda) (.leaf 0x14a7)) (.fork
      (.leaf 0x27092bc7fd) (.leaf 0xced)))) (.fork (.fork (.fork (.leaf 0x1796bc7)
      (.leaf 0x68cb1f8e09)) (.fork (.leaf 0x4a5e0ceff9) (.leaf 0x128b))) (.fork (.fork
      (.leaf 0x3fbd4eea6d) (.leaf 0xee5)) (.leaf 0xad652526f899f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x128c944) (.leaf 0x15c8a53)) (.fork (.leaf 0x4a5da3ecb1) (.leaf 0x19d8bd4))) (.fork
      (.fork (.leaf 0x4e4514285b) (.leaf 0x1399)) (.leaf 0xcc865a32a9904931))) (.fork (.fork (.fork
      (.leaf 0x19dace7) (.leaf 0x2988ef1)) (.fork (.leaf 0x1a00701) (.leaf 0x531a0ccd1e))) (.fork
      (.fork (.leaf 0x320d6d6b61) (.leaf 0x32b5724b63)) (.leaf 0x1926c075bda52cae9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf 0x4dc2280bc7)) (.fork
      (.leaf 0x2246bad) (.leaf 0x45019cccaa6462f41728b63))) (.fork (.fork (.leaf 0x1bf6df5)
      (.leaf 0x33b17a80e1)) (.fork (.leaf 0x2fdc767) (.leaf 0x15c1)))) (.fork (.fork (.fork
      (.leaf 0x16d8b6a) (.leaf 0x2dd4deb)) (.fork (.leaf 0x603dc6edfb) (.leaf 0x16f7))) (.fork
      (.fork (.leaf 0x298a9d7) (.leaf 0x9d6)) (.leaf 0x896448a21c959)))) (.fork (.fork (.fork
      (.fork (.leaf 0x21690ac854) (.leaf 0x1a3ec07531a0ccd19)) (.fork (.leaf 0x3b7595ac8f)
      (.leaf 0x44b224495e))) (.fork (.fork (.leaf 0x4a0cf26739) (.leaf 0x792))
      (.leaf 0xae544b999c869))) (.fork (.fork (.fork (.leaf 0x199eccb) (.leaf 0x1c6cda7)) (.fork
      (.leaf 0x26e12a86e3) (.leaf 0x15a295e))) (.fork (.fork (.leaf 0x2dd6ae5)
      (.leaf 0x88732a972ab63)) (.leaf 0x4dea6e0a85))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1d30e90746) (.leaf 0x3839bf4c83)) (.fork (.leaf 0x572d7e6bb7) (.leaf 0xe36))) (.fork
      (.fork (.leaf 0x252f291) (.leaf 0x765)) (.fork (.leaf 0x17e4811) (.leaf 0x1016)))) (.fork
      (.fork (.fork (.leaf 0x1908c82) (.leaf 0x13ac945)) (.fork (.leaf 0x524e29b123)
      (.leaf 0xdf5))) (.fork (.fork (.leaf 0x41755caa6d) (.leaf 0xd1a63f9c1c9ae))
      (.leaf 0xbd05e32e516eca3f)))) (.fork (.fork (.fork (.fork (.leaf 0x1480a3e)
      (.leaf 0x34519d8c83)) (.fork (.leaf 0x294ed01) (.leaf 0xd1f531a0cce0e))) (.fork (.fork
      (.leaf 0x419d3ae955) (.leaf 0x873)) (.leaf 0xcca65b32b1908933))) (.fork (.fork (.fork
      (.leaf 0x1b4cda4) (.leaf 0x94a4a2a5012769364439fec0a5)) (.fork (.leaf 0x49d9fec733)
      (.leaf 0x95e))) (.fork (.fork (.leaf 0x32b572ab63) (.leaf 0x3455052))
      (.leaf 0x3361974b61))))))

/-- A part of `db8_31`. -/
def db8_31_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x49b221cb95)) (.fork
      (.leaf 0x3785762b6b) (.leaf 0x6733349954c8c))) (.fork (.fork (.leaf 0x1be2deb)
      (.leaf 0x333976c0c3)) (.fork (.leaf 0xae0405976c753) (.leaf 0x3339974cb0)))) (.fork (.fork
      (.fork (.leaf 0x15d4ae8) (.leaf 0x5752b58de1)) (.fork (.leaf 0x3466d15) (.leaf 0xdf0)))
      (.fork (.fork (.leaf 0x252a9d7) (.leaf 0x15b4a76)) (.leaf 0x80a4001fec94f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1070836) (.leaf 0x1a2abfd52ca0a4d05)) (.fork (.leaf 0x369591ac83)
      (.leaf 0x199cbb6))) (.fork (.fork (.leaf 0x2bb75d9) (.leaf 0x180cbb6)) (.fork
      (.leaf 0x2730855) (.leaf 0x1067)))) (.fork (.fork (.fork (.leaf 0x1976cb7) (.leaf 0x1c6cda5))
      (.fork (.leaf 0x11406d9) (.leaf 0x22fe95e))) (.fork (.fork (.leaf 0x2502adb)
      (.leaf 0x6fa37a9b84da4)) (.leaf 0xdf46f53709b48a53))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe54728) (.leaf 0x1a3eb7b4eba2fcc07)) (.fork (.leaf 0x52557aabad)
      (.leaf 0x37edbe2ced6553235908b6d))) (.fork (.fork (.leaf 0x224b123) (.leaf 0x747)) (.fork
      (.leaf 0x2b694ec807) (.leaf 0xbd4)))) (.fork (.fork (.fork (.leaf 0x17c8be2)
      (.leaf 0x68cb1f8e0b)) (.fork (.leaf 0x649e0cf035) (.leaf 0x18fd))) (.fork (.fork
      (.leaf 0x2066a6d) (.leaf 0xeef)) (.leaf 0x2bb14c09d44a41c609d7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x25792b4958) (.leaf 0x2ff17a8b6b)) (.fork (.leaf 0x4df59dacbb)
      (.leaf 0x66432d1954c82))) (.fork (.fork (.leaf 0x1fee955) (.leaf 0x855))
      (.leaf 0x66732e9960931))) (.fork (.fork (.fork (.leaf 0x1a0cd04) (.leaf 0x649ab58f19)) (.fork
      (.leaf 0x4581fdc729) (.leaf 0x572a25ccce))) (.fork (.fork (.leaf 0x323d6eeb63)
      (.leaf 0x14ec95e)) (.leaf 0xac054229c147e6ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xdc86e2) (.leaf 0x1a20b6c4e422c0be5)) (.fork (.leaf 0x24dab99) (.leaf 0x1db4da4)))
      (.fork (.fork (.leaf 0x1c6ee31) (.leaf 0x1c1cdfa)) (.fork (.leaf 0xf246db)
      (.leaf 0x298d066)))) (.fork (.fork (.fork (.leaf 0x2e61728b92) (.leaf 0x3004df5)) (.fork
      (.leaf 0x68fdc6ee0f) (.leaf 0x45d229895e))) (.fork (.fork (.leaf 0x2dad4a6a3f)
      (.leaf 0x13ad)) (.leaf 0x896448a21c95b)))) (.fork (.fork (.fork (.fork (.leaf 0x21e10e8872)
      (.leaf 0xd1d)) (.fork (.leaf 0x202accf) (.leaf 0x70732117aab94))) (.fork (.fork
      (.leaf 0x5fecf2676b) (.leaf 0x14b3)) (.leaf 0x2dc0873))) (.fork (.fork (.fork
      (.leaf 0x19b2cd5) (.leaf 0x2758ee7)) (.fork (.leaf 0x2b414d86ed) (.leaf 0x419976c95e)))
      (.fork (.fork (.leaf 0x68855a2ac7) (.leaf 0x14d8954)) (.leaf 0x63f24d8ac1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1da8ecc764) (.leaf 0x49b1feccab)) (.fork (.leaf 0x2dc2bf3)
      (.leaf 0xe33))) (.fork (.fork (.leaf 0x275f3a9) (.leaf 0x74c)) (.fork (.leaf 0x4149fdc839)
      (.leaf 0x1035)))) (.fork (.fork (.fork (.leaf 0x191cc8c) (.leaf 0x301976cb75)) (.fork
      (.leaf 0x649e2ff14d) (.leaf 0xdfa))) (.fork (.fork (.leaf 0x2282a77) (.leaf 0x3695906b6b))
      (.leaf 0xce666932a9918a49)))) (.fork (.fork (.fork (.fork (.leaf 0x14a8a52)
      (.leaf 0x82e40d1b5e954)) (.fork (.leaf 0x5705a02ccf) (.leaf 0xae4))) (.fork (.fork
      (.leaf 0x45fd3ae95f) (.leaf 0x85a)) (.leaf 0xeee7723b69b48945))) (.fork (.fork (.fork
      (.leaf 0x1b74db8) (.leaf 0x29b12a8091)) (.fork (.leaf 0x93c3fe1730739) (.leaf 0x324ecce)))
      (.fork (.fork (.leaf 0x36956eab6b) (.leaf 0x1370954)) (.leaf 0x3839be0b6b))))))

/-- A part of `db8_31`. -/
def db8_31_2 : Bank ℕ :=
  .fork db8_31_0 db8_31_1

/-- A part of `db8_31`. -/
def db8_31_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x9374441726738)) (.fork
      (.leaf 0x371572ab6d) (.leaf 0x26f4ce865632396c6ac256029c94e0a4b))) (.fork (.fork
      (.leaf 0x37c1bd8dea) (.leaf 0x333976c0c1)) (.fork (.leaf 0xae0405976c751) (.leaf 0x13ae))))
      (.fork (.fork (.fork (.leaf 0x2b19584ac0) (.leaf 0x8ba4531b7695e)) (.fork
      (.leaf 0x649da3eced) (.leaf 0xded))) (.fork (.fork (.leaf 0x25029c3) (.leaf 0x16d9))
      (.leaf 0xef07733b71b4c947)))) (.fork (.fork (.fork (.fork (.leaf 0x102080e)
      (.leaf 0xc7e524a064ce9)) (.fork (.leaf 0x3466bfd) (.leaf 0x37edbe2ced6553211728b6d))) (.fork
      (.fork (.leaf 0x298f4c3) (.leaf 0x1a3ccce)) (.fork (.leaf 0x9414441960851) (.leaf 0x14c7))))
      (.fork (.fork (.fork (.leaf 0x1976cb5) (.leaf 0x347999cc8f)) (.fork (.leaf 0x68ff24f8ff)
      (.leaf 0x444172695e))) (.fork (.fork (.leaf 0x24eead1) (.leaf 0x22c0fee))
      (.leaf 0xce866a32b191ca4b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xe04700)
      (.leaf 0xc05)) (.fork (.leaf 0x2732bf3) (.leaf 0x6743351958c8e))) (.fork (.fork
      (.leaf 0x1e30f16) (.leaf 0x17ef)) (.fork (.leaf 0x2b694ec805) (.leaf 0xbb7)))) (.fork (.fork
      (.fork (.leaf 0x17aabd1) (.leaf 0xd1a63f9c129ae)) (.fork (.leaf 0x56b606b017)
      (.leaf 0x1803))) (.fork (.fork (.leaf 0x1feea6d) (.leaf 0xee7)) (.leaf 0xad652526f89a1))))
      (.fork (.fork (.fork (.fork (.leaf 0x25512a094e) (.leaf 0x15c8a55)) (.fork (.leaf 0x26e2cbb)
      (.leaf 0x1c1cbd4))) (.fork (.fork (.leaf 0x5b65142879) (.leaf 0x16e1))
      (.leaf 0xcca65b32b1908931))) (.fork (.fork (.fork (.leaf 0x19dace9) (.leaf 0x649ab58f17))
      (.fork (.leaf 0x1a00703) (.leaf 0x15ac8bf41999dabb7))) (.fork (.fork (.leaf 0x32356eab61)
      (.leaf 0x128a94049da4d910e)) (.leaf 0x1926c075bda52caeb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xdb46d8) (.leaf 0x1a20b6c4e422c0be3)) (.fork (.leaf 0x225abb7)
      (.leaf 0x70732117aab6b))) (.fork (.fork (.leaf 0x3839c14e08) (.leaf 0x17f8bd4)) (.fork
      (.leaf 0xf246d9) (.leaf 0x2b5abb7)))) (.fork (.fork (.fork (.leaf 0x16ecb74)
      (.leaf 0x2dd4ded)) (.fork (.leaf 0x31fae0f) (.leaf 0x22fce0e))) (.fork (.fork
      (.leaf 0x2d8d496a41) (.leaf 0x1295)) (.leaf 0x8974492220959)))) (.fork (.fork (.fork (.fork
      (.leaf 0x10d4868) (.leaf 0x1a3ec07531a0ccd1b)) (.fork (.leaf 0x2002cbb)
      (.leaf 0x56b292937c))) (.fork (.fork (.leaf 0x52ccf2674d) (.leaf 0x17fb))
      (.leaf 0xae544b999c86b))) (.fork (.fork (.fork (.leaf 0x19b2cd3) (.leaf 0x2758ee5)) (.fork
      (.leaf 0x26e12a86e5) (.leaf 0x570202cbb6))) (.fork (.fork (.leaf 0x3006ae5)
      (.leaf 0x66532d9958c84)) (.leaf 0x4dea6e0a87))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xea4750) (.leaf 0x3839bf4c85)) (.fork (.leaf 0x57557fabb7) (.leaf 0xe31))) (.fork
      (.fork (.leaf 0x252f293) (.leaf 0x767)) (.fork (.leaf 0x4149fdc837) (.leaf 0x1927)))) (.fork
      (.fork (.fork (.leaf 0x190ac83) (.leaf 0x13ac947)) (.fork (.leaf 0x56b629b12f)
      (.leaf 0xdf7))) (.fork (.fork (.leaf 0x221ea77) (.leaf 0x324d5ac))
      (.leaf 0xbd05e32e516eca41)))) (.fork (.fork (.fork (.fork (.leaf 0x1494a48)
      (.leaf 0x34519d8c85)) (.fork (.leaf 0x56b59daccf) (.leaf 0x4172068954))) (.fork (.fork
      (.leaf 0x221e95f) (.leaf 0x875)) (.leaf 0x66732e9960933))) (.fork (.fork (.fork
      (.leaf 0x1b60dae) (.leaf 0x29b12a808f)) (.fork (.leaf 0x49d9fec735) (.leaf 0x117f))) (.fork
      (.fork (.leaf 0x332d766b63) (.leaf 0x2b6d58ea6d)) (.leaf 0x3361974b63))))))

/-- A part of `db8_31`. -/
def db8_31_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x937444172a738)) (.fork
      (.leaf 0x3b6d726b75) (.leaf 0x5e82f19728b76))) (.fork (.fork (.leaf 0x37e9becdf4)
      (.leaf 0x33b17a80df)) (.fork (.leaf 0x2fdc765) (.leaf 0xcce)))) (.fork (.fork (.fork
      (.leaf 0x16c4b60) (.leaf 0x5752b58de3)) (.fork (.leaf 0x5bddc6edf1) (.leaf 0x324f067)))
      (.fork (.fork (.leaf 0x275a9d7) (.leaf 0x3441160)) (.leaf 0x80a4001fec951)))) (.fork (.fork
      (.fork (.fork (.leaf 0x214109884a) (.leaf 0x1a2abfd52ca0a4d07)) (.fork (.leaf 0x370d956c83)
      (.leaf 0x33b599cbd5))) (.fork (.fork (.leaf 0x346ba33) (.leaf 0x15a0a6c)) (.fork
      (.leaf 0x2730857) (.leaf 0x0)))) (.fork (.fork (.fork (.leaf 0x199ecc9)
      (.leaf 0x7183781b4ea52)) (.fork (.leaf 0x11406db) (.leaf 0x24d895e))) (.fork (.fork
      (.leaf 0x2516ae5) (.leaf 0x320d6d6a53)) (.leaf 0xdf46f53709b48a55))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1ce0e68732) (.leaf 0x2f29758b63)) (.fork (.leaf 0x56b57aabb7)
      (.leaf 0x19b0cba))) (.fork (.fork (.leaf 0x24df26d) (.leaf 0x749)) (.fork (.leaf 0x17e480f)
      (.leaf 0xc06)))) (.fork (.fork (.fork (.leaf 0x6033011804c00) (.leaf 0xd1a63f9c169ae)) (.fork
      (.leaf 0x4a5e2ff111) (.leaf 0x1a3f))) (.fork (.fork (.leaf 0x414d5b6a6d) (.leaf 0xef1))
      (.leaf 0x2bb54c29d54a49c649d7)))) (.fork (.fork (.fork (.fork (.leaf 0x134099e)
      (.leaf 0x2ff17a8b6d)) (.fork (.leaf 0x4ebda3ecbb) (.leaf 0x24d8e0e))) (.fork (.fork
      (.leaf 0x414d386955) (.leaf 0x857)) (.leaf 0xcc865a32a9904933))) (.fork (.fork (.fork
      (.leaf 0x68f3471a34d18) (.leaf 0x94a4a2a5012769364439fec0a3)) (.fork (.leaf 0x4581fdc72b)
      (.leaf 0x20cc95e))) (.fork (.fork (.leaf 0x32ad726b61) (.leaf 0x94549b15a2ac7))
      (.leaf 0xac254329c947e6ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xddc6ec)
      (.leaf 0x1a3eb7b4eba2fcc01)) (.fork (.leaf 0x4a5d80eb99) (.leaf 0xc93603aded296))) (.fork
      (.fork (.leaf 0x1c6ee33) (.leaf 0xd00)) (.fork (.leaf 0x27092bc7fb) (.leaf 0x15ac)))) (.fork
      (.fork (.fork (.leaf 0x2ed9764bb0) (.leaf 0x3004df7)) (.fork (.leaf 0x4445ff2fef)
      (.leaf 0xe0e))) (.fork (.fork (.leaf 0x320d4a6a49) (.leaf 0x14c5)) (.leaf 0x897449222095b))))
      (.fork (.fork (.fork (.fork (.leaf 0x1264930) (.leaf 0x1a3ec07531a0ccd1f)) (.fork
      (.leaf 0x24dacb1) (.leaf 0x3839908bd5))) (.fork (.fork (.leaf 0x49e5142851) (.leaf 0xbf2))
      (.leaf 0x2dc0875))) (.fork (.fork (.fork (.leaf 0x33b19d0ce6) (.leaf 0x2988eef)) (.fork
      (.leaf 0x2b414d86ef) (.leaf 0x2ba95ac))) (.fork (.fork (.leaf 0x68ad5b6ac7) (.leaf 0xff7))
      (.leaf 0x63f24d8ac3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa)
      (.leaf 0x49b1feccad)) (.fork (.leaf 0x31fabd5) (.leaf 0x603adecced65b32b1954c84))) (.fork
      (.fork (.leaf 0x275f3ab) (.leaf 0x76a)) (.fork (.leaf 0x4a0221c84b) (.leaf 0x1296)))) (.fork
      (.fork (.fork (.leaf 0x191ec8d) (.leaf 0x301976cb77)) (.fork (.leaf 0x649e75f37d)
      (.leaf 0x180f))) (.fork (.fork (.leaf 0x45855a2a77) (.leaf 0x68cb1f8e0e))
      (.leaf 0xce866a32b191ca49)))) (.fork (.fork (.fork (.fork (.leaf 0x14eea71)
      (.leaf 0x82e40d1b62954)) (.fork (.leaf 0x2fded01) (.leaf 0x16eb))) (.fork (.fork
      (.leaf 0x24da9af) (.leaf 0x878)) (.leaf 0xef07733b71b4c945))) (.fork (.fork (.fork
      (.leaf 0x1b88dc2) (.leaf 0x29d92bc099)) (.fork (.leaf 0x294c747) (.leaf 0x275cc06))) (.fork
      (.fork (.leaf 0x369d6eeb6d) (.leaf 0x20a4fee)) (.leaf 0x3839be0b6d))))))

/-- A part of `db8_31`. -/
def db8_31_5 : Bank ℕ :=
  .fork db8_31_3 db8_31_4

/-- A part of `db8_31`. -/
def db8_31_6 : Bank ℕ :=
  .fork db8_31_2 db8_31_5

/-- The clauses of the refutation of the board 8_31. -/
def db8_31 : Bank ℕ :=
  db8_31_6

end RACatalog.S4N0.RA2997
