/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_69 of $2997_{3013}$

The board of the chart 69 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_69.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_69. -/
def board8_69 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0x358c8420c8318c1b, 0x6818c6f7bde418c6,
        0xc6420c6304d6b5ad, 0x8c6f211e358d6b22, 0x18c131ad6b5ad0f7, 0xf7bc6b2108b20c64,
        0x635ad6b5a1ef78de, 0xc835916b2106304c, 0xad6b40c63791ef7a, 0x5906318c1318c8b5,
        0x87bdef7bde321164, 0x8304c6420d6b5ad6, 0xc8f18de458c6318c, 0x906422d6b5ad031b,
        0x18d6322c6318c131, 0x45ad6b5a1ef23c63, 0x6b58d6304c8320c6, 0xdef1908f18def18c,
        0xbc1318c6b22c8f7b, 0x7bdef7bde37bc631, 0x31916b20def7bde3, 0xef18de31bc6f07d6,
        0x8b5bdef7bc6f7bd, 0xbde318c1f18c6359, 0x7bdef78def7bc6f7, 0x304c635ac6459163,
        0xef1bdef7bdef78c6, 0xc6b20d6320c6f7bd, 0xbc6f7bdef7bc131b, 0x5908b58def7bde37,
        0x37bde307c631bc63, 0x631bdef7bc6f7bde, 0xc1378de378d6422c, 0xbdef78def78def7b,
        0x7bde318de37bde47, 0xf1bffffffff87def, 0xef18def791ef7bde, 0xffffcc1ffbdef78d,
        0xbdef23def7bde37f, 0x84dff7bdef1bde31, 0xf7bdef7bc6ffffff, 0xe37bc6f78c6f791e,
        0xdef78dffffe1ffff, 0xbdef1bc8f78c6f7b, 0x1bfff87ffffcdef7, 0xf23de378c6f7bdef,
        0x1fffffffbc6f7bde, 0xc6f78def7bde37fe, 0xffff7bdef7bc8f1b, 0x1bdef7bc6307ffff,
        0xf7bdef791e378def, 0x137fffffffe]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x40e80, 0x0, 0x3026000000, 0x0, 0x3a40000000000, 0x0, 0x3000000000000000, 0x109, 0x0,
        0x350080, 0x0, 0x84086000000, 0x0, 0x2020160000000000, 0x0, 0xa400000000000000, 0x18000])⟩

/-- A part of `db8_69`. -/
def db8_69_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x869b1314108e6))
      (.leaf 0x54a21409d3)) (.fork (.leaf 0x25f29eb) (.leaf 0x1adcc4c5042398f880f3))) (.fork (.fork
      (.leaf 0x1cb4e58) (.leaf 0x2cd1604aa5)) (.fork (.leaf 0x3d12eaf) (.leaf 0x2a548b4)))) (.fork
      (.fork (.fork (.fork (.leaf 0x51828b9458a2a) (.leaf 0x1eb2ac6)) (.leaf 0x5e7a5dcaff)) (.fork
      (.leaf 0x4cb58c2bfd) (.leaf 0x1323))) (.fork (.fork (.leaf 0x283b419)
      (.leaf 0xf4a5611d6a90e)) (.fork (.leaf 0x1aa073d) (.leaf 0x17c8b53518a43cc74))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xfbc7dc) (.leaf 0x31d6a31)) (.leaf 0x1584a314d021f8a31))
      (.fork (.leaf 0x21a6ac7) (.leaf 0xd37))) (.fork (.fork (.leaf 0x1f8efc3)
      (.leaf 0x7e03dc1c3e872)) (.fork (.leaf 0x638666f2fb) (.leaf 0x11688a0)))) (.fork (.fork
      (.fork (.fork (.leaf 0x178cbc4) (.leaf 0x90f)) (.leaf 0x3db1eb0bdb)) (.fork
      (.leaf 0x711d8d6c4d) (.leaf 0x46ea34d07a))) (.fork (.fork (.leaf 0x23ea8e7)
      (.leaf 0xa315161edaae4)) (.fork (.leaf 0x18e08793ab98d47dd) (.leaf 0x8a0)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xe54728) (.leaf 0x54ae871337996bf19d5cac6))
      (.leaf 0x1566a224c8a1bca0d)) (.fork (.leaf 0x5a9d4629d7) (.leaf 0xfc5))) (.fork (.fork
      (.leaf 0x1eb2f55) (.leaf 0x143898d)) (.fork (.leaf 0x48761fb079) (.leaf 0x31810d2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15d4ae8) (.leaf 0x18c0)) (.leaf 0x1c50b534d01d70b4f)) (.fork
      (.leaf 0x2a66c11) (.leaf 0x1eecc10))) (.fork (.fork (.leaf 0x3d17e89) (.leaf 0x3ae1d5ce1d))
      (.fork (.leaf 0x4be97f8775) (.leaf 0xac2518a6810fc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x131898a) (.leaf 0x2a509d3)) (.leaf 0x434a140ac3)) (.fork (.leaf 0x3176b0d)
      (.leaf 0x1661))) (.fork (.fork (.leaf 0x21ab0d3) (.leaf 0x5ecaa64e65)) (.fork
      (.leaf 0x6306f3f783) (.leaf 0x47d2348ad0)))) (.fork (.fork (.fork (.fork (.leaf 0x1a34d18)
      (.leaf 0x0)) (.leaf 0xc69)) (.fork (.leaf 0x70f5b06d6f) (.leaf 0x1618ac6))) (.fork (.fork
      (.leaf 0x285e8a1) (.leaf 0xf497a21f82d80)) (.fork (.leaf 0x30417f8977)
      (.leaf 0x54ae3750787aa3d495caac7))))))

/-- A part of `db8_69`. -/
def db8_69_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224110) (.leaf 0x70f2658fc6))
      (.leaf 0x2a7541897b42c9a989eb)) (.fork (.leaf 0x28c2a31) (.leaf 0xeb863a28c121c11b))) (.fork
      (.fork (.leaf 0x75c3ad9d68eb2) (.leaf 0x9914bc1a36896)) (.fork (.leaf 0x28aef6d)
      (.leaf 0x25e0896)))) (.fork (.fork (.fork (.fork (.leaf 0x2b41598aca) (.leaf 0xae5))
      (.leaf 0x1c3cb494cb1f8cb3b)) (.fork (.leaf 0x2886c57) (.leaf 0xe47))) (.fork (.fork
      (.leaf 0x2a7f53b) (.leaf 0x28c144c995)) (.fork (.leaf 0x11d283a3d49c60767)
      (.leaf 0x7a4bd10fc6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10e8872)
      (.leaf 0x28b2eaf)) (.leaf 0x3e01e38ee072b)) (.fork (.leaf 0x2872ae5) (.leaf 0xd50))) (.fork
      (.fork (.leaf 0x20f7077) (.leaf 0x2898e47)) (.fork (.leaf 0x5e0ea7f535) (.leaf 0x283ab0d))))
      (.fork (.fork (.fork (.fork (.leaf 0x6263129890c46) (.leaf 0xc75))
      (.leaf 0x179ea1c47d18927c2)) (.fork (.leaf 0x2f3ed6f) (.leaf 0xabcc6edee2c11))) (.fork (.fork
      (.leaf 0x4cdd20a897) (.leaf 0x5612af4f73)) (.fork (.leaf 0x4502259104841)
      (.leaf 0x2a571a683d41e1eb29ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1dd0ee076e) (.leaf 0x2899444a20)) (.leaf 0xa25)) (.fork (.leaf 0x7a2d44ea1d)
      (.leaf 0x18e8c6a))) (.fork (.fork (.leaf 0x1eeef73) (.leaf 0x1b04cf3)) (.fork
      (.leaf 0x561643f1bb) (.leaf 0x15c8ac6)))) (.fork (.fork (.fork (.fork (.leaf 0x5862c29610b06)
      (.leaf 0x2439212)) (.leaf 0xafe5702b3153272a)) (.fork (.leaf 0x56158eac11)
      (.leaf 0x63021a4729))) (.fork (.fork (.leaf 0x428d16a883) (.leaf 0x4872424f53)) (.fork
      (.leaf 0xc6143518987bf) (.leaf 0x121c904))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13b89da) (.leaf 0x1e94ac23ae1d6c90e)) (.leaf 0x2870ae1)) (.fork (.leaf 0x23eac4d)
      (.leaf 0x141b))) (.fork (.fork (.leaf 0x23b31d5) (.leaf 0xf4555e9d56904)) (.fork
      (.leaf 0x13d471f) (.leaf 0x23eb0d2)))) (.fork (.fork (.fork (.leaf 0x1b06d81)
      (.leaf 0x17c8b53518a43cc75)) (.fork (.leaf 0x2b06eb9) (.leaf 0x518a8b0ae4))) (.fork (.fork
      (.leaf 0x5a9d21e8b5) (.leaf 0x2b1910408f)) (.fork (.leaf 0x8dc46920f09ab)
      (.leaf 0x3f1dee4f70))))))

/-- A part of `db8_69`. -/
def db8_69_2 : Bank ℕ :=
  .fork db8_69_0 db8_69_1

/-- A part of `db8_69`. -/
def db8_69_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x152b8d24349eb2ae5))
      (.leaf 0xa9a4bc21589dd)) (.fork (.leaf 0x289aa1d) (.leaf 0xeae6352899208111))) (.fork (.fork
      (.leaf 0x1cdce6c) (.leaf 0x18acbc7)) (.fork (.leaf 0x3d26eb9) (.leaf 0xab32cd55caac7))))
      (.fork (.fork (.fork (.fork (.leaf 0x1548aa2) (.leaf 0xf6c)) (.leaf 0xc6159825f4b09)) (.fork
      (.leaf 0x4d058eabfd) (.leaf 0x144d))) (.fork (.fork (.leaf 0x2a57529) (.leaf 0x2439208873))
      (.fork (.leaf 0x11d283a3d49c60765) (.leaf 0xe285a9a680eb8))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1084840) (.leaf 0x3d2aa31)) (.leaf 0x3e01e38ee0729)) (.fork
      (.leaf 0x476561aad1) (.leaf 0xd3c))) (.fork (.fork (.leaf 0x20f7075) (.leaf 0x3f19eece1f))
      (.fork (.leaf 0x5a76af752b) (.leaf 0x1820bfc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17b4bd8) (.leaf 0x1213)) (.leaf 0x1782b3050723b0c2b)) (.fork (.leaf 0x5985aa2d3d)
      (.leaf 0x560aaf0f76))) (.fork (.fork (.leaf 0x243a90f) (.leaf 0x5612af4f71)) (.fork
      (.leaf 0x18ea87e3ae18e87e7) (.leaf 0x142f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe7c73c) (.leaf 0xf4554ae66f1ba7bbbab98d6ac6)) (.leaf 0x157aa2c4cda1e4a21)) (.fork
      (.leaf 0x63ad4629eb) (.leaf 0x7ce))) (.fork (.fork (.leaf 0x3dd9ee4f70) (.leaf 0x3181820bd1))
      (.fork (.leaf 0x4bee3b31a7) (.leaf 0xd6e62628211cc7c4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1606afd) (.leaf 0x11d8)) (.leaf 0x22d1140857)) (.fork (.leaf 0x559d8aec11)
      (.leaf 0x1f8cf76))) (.fork (.fork (.leaf 0x4c8cf9e775) (.leaf 0x87e43c9e92ac6)) (.fork
      (.leaf 0x598214478f) (.leaf 0x75731a944c904))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x26b93549a8) (.leaf 0x2a64e65)) (.leaf 0x47d2348acd)) (.fork (.leaf 0x234abfd)
      (.leaf 0x9ea))) (.fork (.fork (.leaf 0x23771b9) (.leaf 0x18d6a9f39bd6188c8)) (.fork
      (.leaf 0x2321104715) (.leaf 0xa95c6960f4f59)))) (.fork (.fork (.fork (.leaf 0x1aa2d4b)
      (.leaf 0x17c8b53518a43cc71)) (.fork (.leaf 0x518dd72e4b) (.leaf 0x5f22f7cb02))) (.fork (.fork
      (.leaf 0x516520a8a1) (.leaf 0x1460a2b5132885438a1750928340ad)) (.fork (.leaf 0x8dc46920f09a9)
      (.leaf 0x3d24ead))))))

/-- A part of `db8_69`. -/
def db8_69_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x2871337996bae57fa883))
      (.leaf 0x155ca1d4351adca05)) (.fork (.leaf 0x2b06a31) (.leaf 0xd82))) (.fork (.fork
      (.leaf 0x3d61ea8f52) (.leaf 0x2d0cd39)) (.fork (.leaf 0x3d06fc7) (.leaf 0x2f071a5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x15caadf) (.leaf 0x1783)) (.leaf 0x1c46b4e4cd9d5cb45)) (.fork
      (.leaf 0x28c2c75) (.leaf 0x75c31d146090e))) (.fork (.fork (.leaf 0x2b0b583)
      (.leaf 0x31d18d4bd9)) (.fork (.leaf 0x25f076f) (.leaf 0x2a54f59))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x12dc96c) (.leaf 0x25f4bfc)) (.leaf 0x31317f8a9b)) (.fork
      (.leaf 0x5e0d61ab03) (.leaf 0xd4d))) (.fork (.fork (.leaf 0x21470a1) (.leaf 0xb4954a9cb68b4))
      (.fork (.leaf 0x711eaf755d) (.leaf 0x5e7a5dcb02)))) (.fork (.fork (.fork (.fork
      (.leaf 0x63a31c98e0c6e) (.leaf 0xa30)) (.leaf 0x17beb4e5162428c65)) (.fork
      (.leaf 0x630daded51) (.leaf 0x46edee6eaf))) (.fork (.fork (.leaf 0x50751928a1)
      (.leaf 0xbe45ef9f0ab02)) (.fork (.leaf 0x2b9158c96d) (.leaf 0x51828ad438)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xf1e78d) (.leaf 0x28b2905)) (.leaf 0x1584a314d021f8a2d))
      (.fork (.leaf 0x41ed5a2ac7) (.leaf 0x1443))) (.fork (.fork (.leaf 0x7e33f11f84fc0)
      (.leaf 0x7e13dc9c3a874)) (.fork (.leaf 0x5e0e5f72f1) (.leaf 0x228112c882)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1688b42) (.leaf 0x1462)) (.leaf 0xafe5702b3153672a)) (.fork
      (.leaf 0x2f3ec4d) (.leaf 0x10a2))) (.fork (.fork (.leaf 0x43f521e883)
      (.leaf 0xa315161eceae4)) (.fork (.leaf 0xc6143518987c1) (.leaf 0x47660f0ae4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x141ca0c) (.leaf 0x3d658d4ac6)) (.leaf 0xaae54a9eecaeb))
      (.fork (.leaf 0x243ac75) (.leaf 0x771))) (.fork (.fork (.leaf 0x25f72f7)
      (.leaf 0xf4555e9d5e904)) (.fork (.leaf 0x2c3158c729) (.leaf 0x5572a54f76)))) (.fork (.fork
      (.fork (.leaf 0x1c66e31) (.leaf 0xf9c73f)) (.fork (.leaf 0x5f25d72e69) (.leaf 0x1ed8f58)))
      (.fork (.fork (.leaf 0x21a6a09) (.leaf 0x3dd98200b7)) (.fork (.leaf 0x8dd469a0f49af)
      (.leaf 0xe235a7266ceae))))))

/-- A part of `db8_69`. -/
def db8_69_5 : Bank ℕ :=
  .fork db8_69_3 db8_69_4

/-- A part of `db8_69`. -/
def db8_69_6 : Bank ℕ :=
  .fork db8_69_2 db8_69_5

/-- A part of `db8_69`. -/
def db8_69_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x1c47a95bab98d6ae5))
      (.leaf 0xa9a4bc21589db)) (.fork (.leaf 0x28369eb) (.leaf 0x1adcc4c5042398f880f5))) (.fork
      (.fork (.leaf 0x39a1cc8e62) (.leaf 0x18acbc5)) (.fork (.leaf 0x3d26eb7)
      (.leaf 0x559a8890de)))) (.fork (.fork (.fork (.fork (.leaf 0x1534a98) (.leaf 0xf59))
      (.leaf 0xc6159825f4b07)) (.fork (.leaf 0x4cdd8d6bfd) (.leaf 0xa1c))) (.fork (.fork
      (.leaf 0x28b3457) (.leaf 0xf4a5611d7290e)) (.fork (.leaf 0x1aa073f)
      (.leaf 0xbe45a9a8c521e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xfd07e6)
      (.leaf 0x3d16a27)) (.leaf 0x3df1e30edc729)) (.fork (.leaf 0x437d66aac7) (.leaf 0xd39)))
      (.fork (.fork (.leaf 0x20f3075) (.leaf 0x7e13dc9c3e874)) (.fork (.leaf 0x630687341d)
      (.leaf 0x1140896)))) (.fork (.fork (.fork (.fork (.leaf 0x17a0bce) (.leaf 0x904))
      (.leaf 0x1782b3050723b0c29)) (.fork (.leaf 0x1f8ad83) (.leaf 0x5e0a8391d8))) (.fork (.fork
      (.leaf 0x2426905) (.leaf 0x560aaf0f71)) (.fork (.leaf 0x18e08793ab98d47df)
      (.leaf 0x1425)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe56729)
      (.leaf 0x2870f6d)) (.leaf 0x1566a224c8a1bca0f)) (.fork (.leaf 0x638544e9eb) (.leaf 0x17b3)))
      (.fork (.fork (.leaf 0x3db1ed0f66) (.leaf 0x3181820bcf)) (.fork (.leaf 0x487e1fb07b)
      (.leaf 0x1898bfc)))) (.fork (.fork (.fork (.fork (.leaf 0x2c095fcafc) (.leaf 0x141d))
      (.leaf 0x22d1140855)) (.fork (.leaf 0x557589ac11) (.leaf 0x55e1ee2c6b))) (.fork (.fork
      (.leaf 0x21a67c5) (.leaf 0x3ae1d5ce1f)) (.fork (.leaf 0x598214478d)
      (.leaf 0xc7043c9d5cc6a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x132c994)
      (.leaf 0x2a64e63)) (.leaf 0x47d2348acb)) (.fork (.leaf 0x3182b0d) (.leaf 0x1460a26))) (.fork
      (.fork (.leaf 0x234f1a5) (.leaf 0x18d6a9f39b56188c8)) (.fork (.leaf 0x63aef93783)
      (.leaf 0x47d61a6d6e)))) (.fork (.fork (.fork (.leaf 0x34f1a70d36)
      (.leaf 0x17c8b53518a43cc6f)) (.fork (.leaf 0x5165d5ee4b) (.leaf 0x43f21e4ac6))) (.fork (.fork
      (.leaf 0x50ed1ce8a1) (.leaf 0xf497a21f86d80)) (.fork (.leaf 0x30417f8979)
      (.leaf 0x6309898b0d))))))

/-- A part of `db8_69`. -/
def db8_69_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23811a) (.leaf 0xe23d4add5cae5))
      (.leaf 0x155ca1d4351adca03)) (.fork (.leaf 0x2af2a27) (.leaf 0xeb863a28c121c11d))) (.fork
      (.fork (.leaf 0x1e94f48) (.leaf 0x2d0cd37)) (.fork (.leaf 0x28c2f6d) (.leaf 0x1190882))))
      (.fork (.fork (.fork (.fork (.leaf 0x2b915c0ade) (.leaf 0xac6)) (.leaf 0x1c46b4e4cd9d5cb43))
      (.fork (.leaf 0x28aec6b) (.leaf 0xe4a))) (.fork (.fork (.leaf 0x2af7579)
      (.leaf 0x28c144c997)) (.fork (.leaf 0x11d483b3d51c64767) (.leaf 0x23b307683a3d51ea4767)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ea873) (.leaf 0x28c6eb9)) (.leaf 0x31317f8a99))
      (.fork (.leaf 0x511566aae5) (.leaf 0xd4b))) (.fork (.fork (.leaf 0x20f7079)
      (.leaf 0xb4954a9cb28b4)) (.fork (.leaf 0x5e7eabb533) (.leaf 0x2a7d41d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x63531a18ccc64) (.leaf 0x10fd)) (.leaf 0xc4b)) (.fork (.leaf 0x2f66d83)
      (.leaf 0x46edee2c11))) (.fork (.fork (.leaf 0x4d0521e897) (.leaf 0x5612af4f77)) (.fork
      (.leaf 0x4502259104843) (.leaf 0x2a571d98d341e1ea8f52)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xf1c78c) (.leaf 0x3131890c46)) (.leaf 0x1584a314d021f8a2b)) (.fork
      (.leaf 0x7a55462a1d) (.leaf 0xc56))) (.fork (.fork (.leaf 0x1f0cf84) (.leaf 0x7e03dc1c3a872))
      (.fork (.leaf 0x63063eb1d9) (.leaf 0x46edee4f59)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1674b38) (.leaf 0x1459)) (.leaf 0xafc56f2b29536728)) (.fork (.leaf 0x2d0ec57)
      (.leaf 0x1584a314d021f8a30))) (.fork (.fork (.leaf 0x43cd20a883) (.leaf 0x4872424f55)) (.fork
      (.leaf 0xc6043498947c1) (.leaf 0xafe57e2b95598aca))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5042819408a02) (.leaf 0xb5356168710d37e33ae18ea7c2)) (.leaf 0xaae54a9eecae9)) (.fork
      (.leaf 0x2426c6b) (.leaf 0x76f))) (.fork (.fork (.leaf 0x25f72f5) (.leaf 0x3d04ead)) (.fork
      (.leaf 0x13d4721) (.leaf 0x8dc46920f09ae)))) (.fork (.fork (.fork (.leaf 0x1c3ce1c)
      (.leaf 0xf9c73d)) (.fork (.leaf 0x5efdd5ee69) (.leaf 0x57e2b79594728))) (.fork (.fork
      (.leaf 0x711d20a8e7) (.leaf 0x2b19104091)) (.fork (.leaf 0x8dd469a0f49ab)
      (.leaf 0xf4555e9d5c904))))))

/-- A part of `db8_69`. -/
def db8_69_9 : Bank ℕ :=
  .fork db8_69_7 db8_69_8

/-- A part of `db8_69`. -/
def db8_69_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e80f2) (.leaf 0xa95c349eb2ae5))
      (.leaf 0x2a7141697a42c1a949eb)) (.fork (.leaf 0x28aea27) (.leaf 0xeae6352899208113))) (.fork
      (.fork (.leaf 0x7573ab1d54ea8) (.leaf 0x9914bc1a32896)) (.fork (.leaf 0x46edeeef59)
      (.leaf 0x1566572ab31594ac7)))) (.fork (.fork (.fork (.fork (.leaf 0x2b19584ac0)
      (.leaf 0x1438)) (.leaf 0x1c3cb494cb1f8cb39)) (.fork (.leaf 0x2872c4d) (.leaf 0xe45))) (.fork
      (.fork (.leaf 0x2a7f539) (.leaf 0x2439208875)) (.fork (.leaf 0x11d483b3d51c64765)
      (.leaf 0xc7543f1d70c74))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ac854)
      (.leaf 0x387ad6f)) (.leaf 0x3df1e30edc72b)) (.fork (.leaf 0x507561aae5) (.leaf 0x1693)))
      (.fork (.fork (.leaf 0x20f3077) (.leaf 0x2898e45)) (.fork (.leaf 0x5a9eb0b52b)
      (.leaf 0x234e882)))) (.fork (.fork (.fork (.fork (.leaf 0x1854c28) (.leaf 0x121c))
      (.leaf 0x179ea1c47d188e7c2)) (.fork (.leaf 0x5a4db06d3d) (.leaf 0x1d70eae))) (.fork (.fork
      (.leaf 0x4bed192897) (.leaf 0x560aaf0f73)) (.fork (.leaf 0x18ea87e3ae18e87e9)
      (.leaf 0x152b83cbab95ca904)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xecc764)
      (.leaf 0x2a5743899bc34df8ceae)) (.leaf 0x157aa2c4cda1e4a23)) (.fork (.leaf 0x711d44ea09)
      (.leaf 0x1668b02))) (.fork (.fork (.leaf 0x1eeef71) (.leaf 0x1b04cf1)) (.fork
      (.leaf 0x55ee42b1bb) (.leaf 0x54d25e10ac)))) (.fork (.fork (.fork (.fork (.leaf 0x1606aff)
      (.leaf 0x1078)) (.leaf 0xafc56f2b29532728)) (.fork (.leaf 0x55ed8d6c11)
      (.leaf 0x54f96188c8))) (.fork (.fork (.leaf 0x20f2883) (.leaf 0x87e43c9e96ac6)) (.fork
      (.leaf 0xc6043498947bf) (.leaf 0x909c1e5d5c904))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27593a49d0) (.leaf 0x152b869bab98d4ac6)) (.leaf 0x2870adf)) (.fork (.leaf 0x2372c11)
      (.leaf 0x12f9))) (.fork (.fork (.leaf 0x23b31d3) (.leaf 0xf4555e9d52904)) (.fork
      (.leaf 0x2321104717) (.leaf 0x283b2fb)))) (.fork (.fork (.fork (.leaf 0x1aa2d4d)
      (.leaf 0xc73)) (.fork (.leaf 0x2af2eaf) (.leaf 0x57f2b8159872a))) (.fork (.fork
      (.leaf 0x518d21e8a1) (.leaf 0x1460a2b5132885438a1750928340af)) (.fork (.leaf 0x8dd469a0f49a9)
      (.leaf 0x3f09ee4874))))))

/-- A part of `db8_69`. -/
def db8_69_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0x18e0a1c3ab98d4883))
      (.leaf 0xa07)) (.fork (.leaf 0x5a7544e9d7) (.leaf 0xd81))) (.fork (.fork (.leaf 0x1eb2f53)
      (.leaf 0x143898b)) (.fork (.leaf 0x484e1e7079) (.leaf 0xc614be9618b0a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x15caae1) (.leaf 0x10d3)) (.leaf 0x1c50b534d01d70b4d)) (.fork
      (.leaf 0x2a52c11) (.leaf 0x3f01ee0872))) (.fork (.fork (.leaf 0x31878c1)
      (.leaf 0x31d18d4bdb)) (.fork (.leaf 0x25f0771) (.leaf 0x2870ae4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x12f0976) (.leaf 0x2a509d1)) (.leaf 0x434a140ac1)) (.fork
      (.leaf 0x3182b0b) (.leaf 0x18d7))) (.fork (.fork (.leaf 0x21670b1) (.leaf 0x5ecaa64e63))
      (.fork (.leaf 0x7146b0b55d) (.leaf 0x5e7eab90d3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19e4cf0) (.leaf 0x18ea)) (.leaf 0x17beb4e5162428c67)) (.fork (.leaf 0x635db06d51)
      (.leaf 0x46edeecf72))) (.fork (.fork (.leaf 0x284a8a1) (.leaf 0xbe45ef9f0eb02)) (.fork
      (.leaf 0x2b9158c96f) (.leaf 0x54ae3751a683c3d51ea4ac7)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3e21f08f807be) (.leaf 0x28c690f)) (.leaf 0xa2f)) (.fork
      (.leaf 0x42b5606ac7) (.leaf 0x1687))) (.fork (.fork (.leaf 0x1f8efc1) (.leaf 0x3f19eece1d))
      (.fork (.leaf 0x5efe66f2f1) (.leaf 0x18c0c10)))) (.fork (.fork (.fork (.fork
      (.leaf 0x169cb4c) (.leaf 0xeb9)) (.leaf 0x3db1eb0bd9)) (.fork (.leaf 0x70f58c2c4d)
      (.leaf 0x10a1))) (.fork (.fork (.leaf 0x234a897) (.leaf 0xa315161ed2ae4)) (.fork
      (.leaf 0x31747c3) (.leaf 0x2f06ae4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5132891444a20) (.leaf 0x869bae18d6ac6)) (.leaf 0x5e7a5dcafd)) (.fork
      (.leaf 0x25debfd) (.leaf 0x774))) (.fork (.fork (.leaf 0x283b417) (.leaf 0xf4a5611d6690e))
      (.fork (.leaf 0x2c3158c72b) (.leaf 0x2a54f76)))) (.fork (.fork (.fork (.leaf 0x3929c8ce44)
      (.leaf 0x2cd1604aa3)) (.fork (.leaf 0x3d12ead) (.leaf 0x158c882))) (.fork (.fork
      (.leaf 0x47653d69af) (.leaf 0x3dd98200b9)) (.fork (.leaf 0x54a21409d1)
      (.leaf 0x388f52b75731ad5ca904))))))

/-- A part of `db8_69`. -/
def db8_69_12 : Bank ℕ :=
  .fork db8_69_10 db8_69_11

/-- A part of `db8_69`. -/
def db8_69_13 : Bank ℕ :=
  .fork db8_69_9 db8_69_12

/-- A part of `db8_69`. -/
def db8_69_14 : Bank ℕ :=
  .fork db8_69_6 db8_69_13

/-- The clauses of the refutation of the board 8_69. -/
def db8_69 : Bank ℕ :=
  db8_69_14

end RACatalog.S4N0.RA2997
