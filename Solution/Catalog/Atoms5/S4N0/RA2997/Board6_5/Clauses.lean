/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_5 of $2997_{3013}$

The board of the chart 5 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db6_5.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_5. -/
def board6_5 : Board :=
  ⟨24,
    (words [0x6842108410842101, 0x28318c6318c6318c, 0xbdeb5ad6b5844208, 0x448f7bdef7bdef7,
        0xf7bdeb5ad6b58841, 0x208888f7bdef7bde, 0xdef7bdeb5ad6b588, 0x84111088f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xb582221048f7bdef, 0xef7bdef7bdeb5ad6, 0x6306d6b5ad0f7bd,
        0x8d6358d642108319, 0x20c609ad6b5ad0b1, 0x358c6b2108b1ac83, 0x6418c131ad6b5ad0,
        0xd031ac841ac83591, 0x8c631826322d6b5a, 0x5ad0b21164591631, 0xb22c6304c641ad6b,
        0x6b5ad045908b18c6, 0xc6458d6098c831ad, 0x3def7bc6422c6322, 0x18c6318c1b18d642,
        0xb23def7bc6f7bdef, 0x637bc631826358c8, 0xd6323def7bc6f7bc, 0x8c6f7bde304c6b20,
        0x58c6b23def7bc637, 0x31bdef1bde098c64, 0x631ac845bdef7bc6, 0xc6f7bc6318c1f78c,
        0xbc6b191641bdef7b, 0x7bc6f18de31826f7, 0x37bc641ac645bdef, 0xef7bc631bdef04c6,
        0xc6f78de35908b1bd, 0xbdef7bc6f18c60f8, 0x7bc6f18de322c835, 0x31bdef7bc6378c13,
        0x6378def1bdeb2116, 0x6b1bdef7bc63182, 0x4de318de37bde459, 0x22c635bdef7bc630,
        0x98c6f1bde31bde4]),
    (words [0x0, 0x3e00, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf200000000, 0x0,
        0x714000000, 0x0, 0x19280000, 0x0, 0x6a0040, 0x8000000000000000, 0xb040,
        0x8100000000000000, 0xc4])⟩

/-- A part of `db6_5`. -/
def db6_5_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf807a)
      (.leaf 0x4ea273d2b8958c72a18eef077337601ae0b9)) (.leaf 0x42a507282f)) (.fork (.fork
      (.leaf 0x257f2bb) (.leaf 0x1bfe76f)) (.leaf 0x562693348f))) (.fork (.fork (.fork
      (.leaf 0x6853421a0cd04) (.leaf 0x158b862b73d9e60af)) (.leaf 0x3b9da0eccb)) (.fork
      (.leaf 0x4aec1d60c3) (.leaf 0x25752a694e378944e752)))) (.fork (.fork (.fork (.fork
      (.leaf 0x125a929) (.leaf 0x2b1749b)) (.leaf 0x433d47ea0d)) (.fork (.fork (.leaf 0x37d41aa08f)
      (.leaf 0xef9)) (.leaf 0x13aa95d3fa9a3486b))) (.fork (.fork (.fork (.leaf 0x1df4ef8)
      (.leaf 0x10c20df)) (.leaf 0x562ddf6ef1)) (.fork (.leaf 0x206ce566e5) (.leaf 0x27f8e5c09b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0x2b1749b777830c17209b))
      (.leaf 0x21ba95f)) (.fork (.fork (.leaf 0x32fc11e085) (.leaf 0x236892c))
      (.leaf 0x11b68633f5982c765))) (.fork (.fork (.fork (.leaf 0x1d6aeb3)
      (.leaf 0x158b678835c1960a5)) (.leaf 0x3f95c0adc9)) (.fork (.leaf 0x288ccc6609)
      (.leaf 0x12ba9584689da4b13)))) (.fork (.fork (.fork (.fork (.leaf 0x17f0bf6)
      (.leaf 0x33c59a6ad5)) (.leaf 0x4e5d64eb1d)) (.fork (.fork (.leaf 0x3f7c1be0a3) (.leaf 0x767))
      (.leaf 0x86842a2038fd26e2))) (.fork (.fork (.fork (.leaf 0x21bb0db) (.leaf 0x1c12dff))
      (.leaf 0x4ac61a30b3)) (.fork (.leaf 0x4e5cece75d) (.leaf 0x526e756e0b)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xc24610)
      (.leaf 0x4e8a5791ae86fc37217cfec76f3b01ba0c1a4ed83a41960ad)) (.leaf 0x2f452028ed)) (.fork
      (.fork (.leaf 0x2f4412207d) (.leaf 0x95e4a96152de1)) (.leaf 0xef07003441840681))) (.fork
      (.fork (.fork (.leaf 0x1ba6dcd) (.leaf 0xa4cb7dc19a091)) (.leaf 0x4705a22ce9)) (.fork
      (.leaf 0x1d94cea5e9) (.leaf 0x68f34519d8ad7)))) (.fork (.fork (.fork (.fork (.leaf 0x15acad4)
      (.leaf 0x13a87f434419e2869074830417209b)) (.leaf 0x37ad636adf)) (.fork (.fork
      (.leaf 0x3b941aa099) (.leaf 0xe01)) (.leaf 0x7753b59d8490b))) (.fork (.fork (.fork
      (.leaf 0x1fdafe9) (.leaf 0x86742a5d78a1941720b0c9c0d7)) (.leaf 0x4abdfbefc1)) (.fork
      (.leaf 0x37aceb671f) (.leaf 0x2910ee80df))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x20c905c82c) (.leaf 0x562293748f9d546fddb8df54ada1a503667f074830415e09b))
      (.leaf 0x337d41e9e7)) (.fork (.fork (.leaf 0x343c1be085) (.leaf 0x291d1b4))
      (.leaf 0x3791b8c811))) (.fork (.fork (.fork (.leaf 0x1daaed3) (.leaf 0x32c1820a3))
      (.leaf 0x42a5d92ebf)) (.fork (.leaf 0x433ccfe64d) (.leaf 0x1fd8fe27ec3ad9b8c0a3)))) (.fork
      (.fork (.fork (.fork (.leaf 0x185ec2d) (.leaf 0x95d4ac2344ed2)) (.leaf 0x4705842bf9)) (.fork
      (.fork (.leaf 0x468c1860b9) (.leaf 0xdf6)) (.leaf 0xfe87ea3f29b84a05))) (.fork (.fork (.fork
      (.leaf 0x236f1b5) (.leaf 0x23830d1)) (.leaf 0x562e3971c1)) (.fork (.leaf 0x306d0b6801)
      (.leaf 0x8e546da358dd8))))))

/-- A part of `db6_5`. -/
def db6_5_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0)
      (.leaf 0x562293748f9d5cafe394ef0)) (.leaf 0x47250d2837)) (.fork (.fork (.leaf 0x27573a9)
      (.leaf 0x11ca)) (.leaf 0xed06f033c1800663))) (.fork (.fork (.fork (.leaf 0x1a3ed19)
      (.leaf 0x70037d9bc4dce)) (.leaf 0x3f2d9f6cd3)) (.fork (.leaf 0x52441c20d7)
      (.leaf 0x25792588e3)))) (.fork (.fork (.fork (.fork (.leaf 0x27f93f49f8)
      (.leaf 0x562c1c209b)) (.leaf 0x2746a45)) (.fork (.fork (.leaf 0x3af415a099) (.leaf 0xefa))
      (.leaf 0xe006fb3789b9c8ff))) (.fork (.fork (.fork (.leaf 0x1fb6fd9) (.leaf 0xd000df))
      (.leaf 0x46adf96fb7)) (.fork (.leaf 0x2c94eca701) (.leaf 0x24b0cb80b9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xeea76f) (.leaf 0xa47c2cc1aa0c1)) (.leaf 0x2bf541a9d1)) (.fork
      (.fork (.leaf 0x339c16e085) (.leaf 0xebd)) (.leaf 0x86f3fb985c779))) (.fork (.fork (.fork
      (.leaf 0x1d86ebd) (.leaf 0x562e3960eb)) (.leaf 0x4eadc16ded)) (.fork (.leaf 0x3f7ccfe643)
      (.leaf 0x293148e8da3b9164a854)))) (.fork (.fork (.fork (.fork (.leaf 0x1822c0d)
      (.leaf 0x562e382ef1)) (.leaf 0x37657f2bd1)) (.fork (.fork (.leaf 0x42f419a0af) (.leaf 0xb02))
      (.leaf 0x3ba1dbc9f9))) (.fork (.fork (.fork (.leaf 0x234f1a5) (.leaf 0x51f2178edc67e))
      (.leaf 0x4a6e3571a1)) (.fork (.leaf 0x5624ef276f) (.leaf 0x3be5c120e9)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1a38d14688)
      (.leaf 0xa47c72a1bd0d87f43ebdbb0be35e782e414607d)) (.leaf 0x37ad2768ff)) (.fork (.fork
      (.leaf 0x302c19607b) (.leaf 0xa4cd24619e958)) (.leaf 0x67633893d471b))) (.fork (.fork (.fork
      (.leaf 0x1bcede5) (.leaf 0x2b16d10)) (.leaf 0x3b25bb2dbb)) (.fork (.leaf 0x2184d025f5)
      (.leaf 0x21b50d08543af95fa82e)))) (.fork (.fork (.fork (.fork (.leaf 0x2ca964cb24)
      (.leaf 0x7e5b3f59aaad7)) (.leaf 0x3f3563aaf5)) (.fork (.fork (.leaf 0x3edc16e0a3)
      (.leaf 0xec6)) (.leaf 0x237d1b48d0429925a656))) (.fork (.fork (.fork (.leaf 0x217b0bb)
      (.leaf 0x1de209b)) (.leaf 0x46fe19f0a7)) (.fork (.leaf 0x1d8272f) (.leaf 0x562e396efb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x11d88ea) (.leaf 0xa4783541820ad))
      (.leaf 0x1dd29ff)) (.fork (.fork (.leaf 0x373415a08f) (.leaf 0x11a3))
      (.leaf 0x139e9573f79a1c85f))) (.fork (.fork (.fork (.leaf 0x7753ba1dccee4)
      (.leaf 0x7db837c1720af)) (.leaf 0x4ae5df2ed1)) (.fork (.leaf 0x4ac4d02663)
      (.leaf 0x2370fd877434218300d5)))) (.fork (.fork (.fork (.fork (.leaf 0x67633a99d0ce6)
      (.leaf 0x158b86db4419e60af)) (.leaf 0x37ad9f6cbf)) (.fork (.leaf 0x472c1d60b9)
      (.leaf 0x11ca8db46b1bb0a17))) (.fork (.fork (.fork (.leaf 0x253929a) (.leaf 0x4aea37ca0f))
      (.leaf 0x52665732a5)) (.fork (.leaf 0x3b2507281b) (.leaf 0x523e18a0d5))))))

/-- A part of `db6_5`. -/
def db6_5_2 : Bank ℕ :=
  .fork db6_5_0 db6_5_1

/-- A part of `db6_5`. -/
def db6_5_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x7f43f79f6ceb2))
      (.leaf 0x43650d282d)) (.fork (.fork (.leaf 0x274b39f) (.leaf 0x11be8da468214c656))
      (.leaf 0x76137499c464d))) (.fork (.fork (.fork (.leaf 0x1a2ad13) (.leaf 0x37c1aa0c1))
      (.leaf 0x3ebd9becd5)) (.fork (.leaf 0x4e841c20cd) (.leaf 0x4e89c04a41)))) (.fork (.fork
      (.fork (.fork (.leaf 0x12be959) (.leaf 0x291f3ab705b7d1bc0dcc4ada178cfc0e1))
      (.leaf 0x46fd47ea17)) (.fork (.fork (.leaf 0x38241d208f) (.leaf 0xa3f))
      (.leaf 0x2ca96048e3))) (.fork (.fork (.fork (.leaf 0x1f84fc0) (.leaf 0x214ca1749499581be0d5))
      (.leaf 0x42cdf86faf)) (.fork (.leaf 0x2b84e42703) (.leaf 0xafc50620b0c980af))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xeae753) (.leaf 0x2b1749b7783b701860ad))
      (.leaf 0x257a95f)) (.fork (.fork (.leaf 0x334c146085) (.leaf 0x12ae))
      (.leaf 0x237d0ce7ef307947c76f))) (.fork (.fork (.fork (.leaf 0x1d72eb5) (.leaf 0x562d9e20cb))
      (.leaf 0x4a6dbd6de1)) (.fork (.leaf 0x19d665d) (.leaf 0x9d246c1dc0b1b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x180ec03) (.leaf 0x7773b91da0ebc)) (.leaf 0x339d7eebc5)) (.fork (.fork
      (.leaf 0x42a41720af) (.leaf 0x82f)) (.leaf 0x61730698209dd))) (.fork (.fork (.fork
      (.leaf 0x234b1a1) (.leaf 0x25732af)) (.leaf 0x52461a30c7)) (.fork (.leaf 0x523cede765)
      (.leaf 0x13fc72e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xcc4660)
      (.leaf 0x2b414607b)) (.leaf 0x33252128f5)) (.fork (.fork (.leaf 0x2f9414a07d)
      (.leaf 0x1654b02)) (.leaf 0x5b02b014407a))) (.fork (.fork (.fork (.leaf 0x1bcade1)
      (.leaf 0x683b3c41ae0cd)) (.leaf 0x4ac5a22cf3)) (.fork (.leaf 0x20bcc9e5f5)
      (.leaf 0x7f73f91d70af3)))) (.fork (.fork (.fork (.fork (.leaf 0x1606afd)
      (.leaf 0x8e0837c16e0ad)) (.leaf 0x3ebd5feaf5)) (.fork (.fork (.leaf 0x3be41d2099)
      (.leaf 0x5f5)) (.leaf 0x23811b68d142a124e658))) (.fork (.fork (.fork (.leaf 0x21510a6)
      (.leaf 0x8e0a178d020d7)) (.leaf 0x562dfd6fe1)) (.fork (.leaf 0x37fcede71f)
      (.leaf 0x2578d1c0e9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10b6855)
      (.leaf 0x158ba4dc6b219e0e1)) (.leaf 0x1c06a45)) (.fork (.fork (.leaf 0x36e413208f)
      (.leaf 0x148f)) (.leaf 0x11aa8d03ed99cc837))) (.fork (.fork (.fork (.leaf 0x1dbeedb)
      (.leaf 0x524618e677)) (.leaf 0x4705de2ec9)) (.fork (.leaf 0x4a6ccd6661)
      (.leaf 0x23711ae8d237699d40b9)))) (.fork (.fork (.fork (.fork (.leaf 0x19a8cd2)
      (.leaf 0x562e3970db)) (.leaf 0x36e5992cbf)) (.fork (.leaf 0x46dc1ae0b9)
      (.leaf 0x86f4301ba4a0d))) (.fork (.fork (.fork (.leaf 0x23771b7) (.leaf 0x255d1be))
      (.leaf 0x4e8656329d)) (.fork (.leaf 0x374d066815) (.leaf 0x7f53f59f98dc4))))))

/-- A part of `db6_5`. -/
def db6_5_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d40e8)
      (.leaf 0x149ba47ceae7452af8e53bbd2be0c3)) (.leaf 0x52650d2855)) (.fork (.fork
      (.leaf 0x2b15588) (.leaf 0x98)) (.leaf 0x7753429834675))) (.fork (.fork (.fork
      (.leaf 0x1b8edc5) (.leaf 0xac5c31dbea0cd)) (.leaf 0x437da3ace1)) (.fork (.leaf 0x562c1d60e1)
      (.leaf 0xd1a68833a1994ad5)))) (.fork (.fork (.fork (.fork (.leaf 0x1430a16)
      (.leaf 0x2b160e1)) (.leaf 0x33c5622ad5)) (.fork (.fork (.leaf 0x3b44182099) (.leaf 0x680))
      (.leaf 0xef07733b49d7c909))) (.fork (.fork (.fork (.leaf 0x1fc6fe1) (.leaf 0x1dde85f))
      (.leaf 0x4a6df96fc1)) (.fork (.leaf 0x32fce3e715) (.leaf 0x2ca90b40d5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xfd07e6) (.leaf 0x562e93668b)) (.leaf 0x2fbd41e9dd)) (.fork
      (.fork (.leaf 0x33ec196085) (.leaf 0xed5)) (.leaf 0x19c0c905f3))) (.fork (.fork (.fork
      (.leaf 0x1d90ec6) (.leaf 0x2b160c3)) (.leaf 0x562dc16e01)) (.fork (.leaf 0x42c4cc264d)
      (.leaf 0x293148e8da3b91656854)))) (.fork (.fork (.fork (.fork (.leaf 0x6123089840c1e)
      (.leaf 0x37c1820ad)) (.leaf 0x3ebd7debe5)) (.fork (.fork (.leaf 0x43441c20af) (.leaf 0xdd0))
      (.leaf 0x7753b813fe72e))) (.fork (.fork (.fork (.leaf 0x235f1ad) (.leaf 0x85f))
      (.leaf 0x52463831b7)) (.fork (.leaf 0x285d06e7e7) (.leaf 0x94ebf30eba0cd06082d814407a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0x14889fe))
      (.leaf 0x1fb2919)) (.fork (.fork (.leaf 0x307c1be07b) (.leaf 0x234aed1))
      (.leaf 0x11ac85e3f3181875b))) (.fork (.fork (.fork (.leaf 0x7023809c00dfe)
      (.leaf 0x35c1860af)) (.leaf 0x3b95beadb9)) (.fork (.leaf 0x283cc9e609)
      (.leaf 0x12b89574681da0b11)))) (.fork (.fork (.fork (.fork (.leaf 0x17a2bcf)
      (.leaf 0x678b37c1ae0af)) (.leaf 0x4a6d636b11)) (.fork (.fork (.leaf 0x3f2c1960a3)
      (.leaf 0x77a)) (.leaf 0x4af21b8959))) (.fork (.fork (.fork (.leaf 0x218d0c4)
      (.leaf 0x27420cd)) (.leaf 0x4a7617b0b3)) (.fork (.leaf 0x4a6ceb6751) (.leaf 0x3b81daceb8)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2461228912) (.leaf 0x148f958ca961620cd))
      (.leaf 0x3ee5432a05)) (.fork (.fork (.leaf 0x378418208f) (.leaf 0xe8))
      (.leaf 0x13a895c3fa1a30869))) (.fork (.fork (.fork (.leaf 0x1dd6ee7) (.leaf 0x1be0b9))
      (.leaf 0x523dddeee5)) (.fork (.leaf 0x526cd16677) (.leaf 0xae04802040e4008f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19daceb) (.leaf 0x862835c1860af)) (.leaf 0x382da36cc1)) (.fork
      (.leaf 0x4a9c1ae0c3) (.leaf 0x8dd46c1bb8a19))) (.fork (.fork (.fork (.leaf 0x95f4af25752b8)
      (.leaf 0xee8756)) (.leaf 0x523e73f395)) (.fork (.leaf 0x3be50d2819)
      (.leaf 0xa47cac654b0c5))))))

/-- A part of `db6_5`. -/
def db6_5_5 : Bank ℕ :=
  .fork db6_5_3 db6_5_4

/-- A part of `db6_5`. -/
def db6_5_6 : Bank ℕ :=
  .fork db6_5_2 db6_5_5

/-- A part of `db6_5`. -/
def db6_5_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x3341860a5))
      (.leaf 0x433d0be82d)) (.fork (.fork (.leaf 0x272d394) (.leaf 0x46fa18cdcd))
      (.leaf 0x20510005f3))) (.fork (.fork (.fork (.leaf 0x1a22d0f) (.leaf 0x32c146085))
      (.leaf 0x3be5a32cc9)) (.fork (.leaf 0x4e5c1ae0cd) (.leaf 0x2b154909d0380147e770)))) (.fork
      (.fork (.fork (.fork (.leaf 0x25792b4958) (.leaf 0x9d5c6b41d20cd)) (.leaf 0x4685442a17))
      (.fork (.fork (.leaf 0x37fc1be08f) (.leaf 0x12bd)) (.leaf 0x1dd0eac6ef))) (.fork (.fork
      (.fork (.leaf 0x1f70fb6) (.leaf 0x21a10a750ba0b8c980df)) (.leaf 0x42a5f72faf)) (.fork
      (.leaf 0x21a4ef26e3) (.leaf 0xaf25012448c840a5))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe5e729) (.leaf 0x2b1749b778030c15a09b)) (.leaf 0x237292d)) (.fork (.fork
      (.leaf 0x3324132085) (.leaf 0xc2)) (.leaf 0x11b68633f5982c767))) (.fork (.fork (.fork
      (.leaf 0x1d72eb3) (.leaf 0x3b09ba4ce2)) (.leaf 0x431dbeedcf)) (.fork (.leaf 0x181e671)
      (.leaf 0x13a89cf46a9db4b1b)))) (.fork (.fork (.fork (.fork (.leaf 0x180ec01)
      (.leaf 0xa4c83ac1ae091)) (.leaf 0x33257b2bc5)) (.fork (.fork (.leaf 0x3fac1d60a5)
      (.leaf 0x64c)) (.leaf 0x61730698209db))) (.fork (.fork (.fork (.leaf 0x8d346923451a0)
      (.leaf 0x21b30cf)) (.leaf 0x4e5618b0bb)) (.fork (.leaf 0x4ea4ef275b)
      (.leaf 0xfec7f13f61d6cdc6)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1970cb0656) (.leaf 0x158ba4dceae74a95f)) (.leaf 0x32fd1fe8f5)) (.fork (.fork
      (.leaf 0x2f6c13607d) (.leaf 0x12bc953c2c5bccde4)) (.leaf 0x3471858689))) (.fork (.fork (.fork
      (.leaf 0x1bb6dd9) (.leaf 0x158b6fbb3cc1aa0cd)) (.leaf 0x4a759facf3)) (.fork
      (.leaf 0x1fa4c125f5) (.leaf 0xfe87ef3ed9d64af3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x15e8af2) (.leaf 0x2b16eef68833c59be869)) (.leaf 0x1d82b03)) (.fork (.fork
      (.leaf 0x3bbc1be099) (.leaf 0x661)) (.leaf 0x3f89fb0915))) (.fork (.fork (.fork
      (.leaf 0x1fdafeb) (.leaf 0x42f1d90d020d7)) (.leaf 0x4eadfd6fcd)) (.fork (.leaf 0x37d4eca71f)
      (.leaf 0x2910ee80e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1070836)
      (.leaf 0x148f8689a0419a0af)) (.leaf 0x1a3a9eb)) (.fork (.fork (.leaf 0x34641d2085)
      (.leaf 0x11b4)) (.leaf 0xedc7693ad199481b))) (.fork (.fork (.fork (.leaf 0x1daeed5)
      (.leaf 0x37c1820a3)) (.leaf 0x436ddf6ebf)) (.fork (.leaf 0x468ccc6659)
      (.leaf 0x21b90be76037419c00ad)))) (.fork (.fork (.fork (.fork (.leaf 0x1994cc8)
      (.leaf 0x10c677cb439a0ccdf66403ac15e091)) (.leaf 0x472d856bf9)) (.fork (.leaf 0x46b419a0b9)
      (.leaf 0x10d886242e9b98a0d))) (.fork (.fork (.fork (.leaf 0x23771b5) (.leaf 0x219e67f))
      (.leaf 0x4e5e54f29d)) (.fork (.leaf 0x1a1285b) (.leaf 0xa4dceae3950ba7e53b6ceb60cb))))))

/-- A part of `db6_5`. -/
def db6_5_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac0d4)
      (.leaf 0x562293748f9d5cae2394ef0)) (.leaf 0x523d0be855)) (.fork (.fork (.leaf 0x2935498)
      (.leaf 0x9b)) (.leaf 0x76b379980c663))) (.fork (.fork (.fork (.leaf 0x1b74db8)
      (.leaf 0x86c4312174dcc)) (.leaf 0x42a59d2cdf)) (.fork (.leaf 0x526c1d60d7)
      (.leaf 0x29113fc9d3)))) (.fork (.fork (.fork (.fork (.leaf 0x141ca0c) (.leaf 0x562ddf686b))
      (.leaf 0x334d5e6ad5)) (.fork (.fork (.leaf 0x3b1c16e099) (.leaf 0x12a4))
      (.leaf 0xe006fb3789b9c901))) (.fork (.fork (.fork (.leaf 0x1fc6fdf) (.leaf 0xdf))
      (.leaf 0x4725fd2fb7)) (.fork (.leaf 0x180a757) (.leaf 0xb1a49d1d68cd40cd))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xef4778) (.leaf 0xac5d26ddb80ad)) (.leaf 0x2f8d4069db)) (.fork
      (.fork (.leaf 0x33c4182085) (.leaf 0xed0)) (.leaf 0x11ca86d3fa985477b))) (.fork (.fork (.fork
      (.leaf 0x1d86ebf) (.leaf 0x3ba9a14c1a)) (.leaf 0x526dc16df7)) (.fork (.leaf 0x429ccae64d)
      (.leaf 0x293148e8da3b9164e854)))) (.fork (.fork (.fork (.fork (.leaf 0x1836c15)
      (.leaf 0xefa7733b71b7472a)) (.leaf 0x3b6d816bd9)) (.fork (.fork (.leaf 0x431c1ae0af)
      (.leaf 0x10bf)) (.leaf 0x3ba1dbc9fb))) (.fork (.fork (.fork (.leaf 0x235f1ab)
      (.leaf 0x1ae0af)) (.leaf 0x4eae3971ad)) (.fork (.leaf 0x249d06e7dd) (.leaf 0x526e7560eb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd1e689) (.leaf 0xef0773030c15e09b))
      (.leaf 0x3b1d24e909)) (.fork (.fork (.leaf 0x30541aa07b) (.leaf 0x8da42a5654958))
      (.leaf 0xdd86e737117a0721))) (.fork (.fork (.fork (.leaf 0x1becdf4) (.leaf 0x9d583a419608f))
      (.leaf 0x3b6dbd6db9)) (.fork (.leaf 0x21acd165f5) (.leaf 0x21b10ce8533af15fe82c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x178cbc4) (.leaf 0x158b9d4c705df2ee776933c59be85f40d83ac1aa0b7))
      (.leaf 0x21bab03)) (.fork (.fork (.leaf 0x3f041820a3) (.leaf 0x5f2))
      (.leaf 0x2b1149895c43612b2688))) (.fork (.fork (.fork (.leaf 0x21830bd) (.leaf 0x23820b9))
      (.leaf 0x47261b30a7)) (.fork (.leaf 0x3be4ef2729) (.leaf 0x95c4aba340ed0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x12008fe) (.leaf 0x523e55e67f)) (.leaf 0x3ebd41ea05)) (.fork
      (.fork (.leaf 0x375c16e08f) (.leaf 0x10d1)) (.leaf 0x139e9573f79a1c861))) (.fork (.fork
      (.fork (.leaf 0x1dd6ee5) (.leaf 0x25751b67f503ac19a0b9)) (.leaf 0x4e5ddceedd)) (.fork
      (.leaf 0x5244d02677) (.leaf 0xad64f323d8e2c085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19d6ce7) (.leaf 0x6ff37d1bc0dcc)) (.leaf 0x37dda0ecc1)) (.fork (.leaf 0x4a7419a0c3)
      (.leaf 0x11c88da46a9baca19))) (.fork (.fork (.fork (.leaf 0x25612ae) (.leaf 0x237ca0f))
      (.leaf 0x56265732af)) (.fork (.leaf 0x3bbd0be819) (.leaf 0xa47ce565632a78e537601aa0b9))))))

/-- A part of `db6_5`. -/
def db6_5_9 : Bank ℕ :=
  .fork db6_5_7 db6_5_8

/-- A part of `db6_5`. -/
def db6_5_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x3fb9fc8eb8))
      (.leaf 0x46fd0be837)) (.fork (.fork (.leaf 0x274b3a3) (.leaf 0x11c9))
      (.leaf 0xed06f033c1800661))) (.fork (.fork (.fork (.leaf 0x1a36d19)
      (.leaf 0x158b86334419e60af)) (.leaf 0x3f059e2cd3)) (.fork (.leaf 0x4eac1d60cd)
      (.leaf 0x1dd0e5c703)))) (.fork (.fork (.fork (.fork (.leaf 0x13a49d0)
      (.leaf 0xac5bb41c1686a42f038419a0b7)) (.leaf 0x4abd47ea21)) (.fork (.fork
      (.leaf 0x3acc146099) (.leaf 0x67f)) (.leaf 0xd1068333c99bc8f7))) (.fork (.fork (.fork
      (.leaf 0x1f9afcb) (.leaf 0x2904cfe0df)) (.leaf 0x433dfbefad)) (.fork (.leaf 0x2c6ceb6701)
      (.leaf 0xa1849420e0cb00b7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xecc764)
      (.leaf 0x35c19a0c3)) (.leaf 0x4ead2b693d)) (.fork (.fork (.leaf 0x337415a085) (.leaf 0xac))
      (.leaf 0x3f89844771))) (.fork (.fork (.fork (.leaf 0x7613b01d7cebc) (.leaf 0x562d9e60d5))
      (.leaf 0x4e5dbeeded)) (.fork (.leaf 0x1bb665d) (.leaf 0x13aa9d046b1db8b1d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x181ec0b) (.leaf 0x562ddf2ed1678b37c1ae08f)) (.leaf 0x36ed7b6bd1))
      (.fork (.fork (.leaf 0x42cc1860af) (.leaf 0xb2b)) (.leaf 0x1df0ee476d36e13f2728))) (.fork
      (.fork (.fork (.leaf 0x234b1a3) (.leaf 0x149a95d43692b268a)) (.leaf 0x56261b30cf)) (.fork
      (.leaf 0x5264ef2765) (.leaf 0x165485a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xd0067e) (.leaf 0x8d642f1f98c0c)) (.leaf 0x36e52128ff)) (.fork (.fork
      (.leaf 0x2fdc16e07b) (.leaf 0x523e152afe)) (.leaf 0x33a99c0715))) (.fork (.fork (.fork
      (.leaf 0x1bcade3) (.leaf 0xa4cb41c1aa0cb)) (.leaf 0x562da36d11)) (.fork (.leaf 0x2154cea5f3)
      (.leaf 0xfea7f03ee1d68af5)))) (.fork (.fork (.fork (.fork (.leaf 0x1624b10)
      (.leaf 0x68c34399cccc8)) (.leaf 0x3f0d626af5)) (.fork (.fork (.leaf 0x3eb415a0a3)
      (.leaf 0x779)) (.leaf 0x237d1b48d04299252656))) (.fork (.fork (.fork (.leaf 0x21650b0)
      (.leaf 0x1a22087)) (.leaf 0x468e1670a9)) (.fork (.leaf 0x382cef6721) (.leaf 0x2578d1c0eb)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10d4868) (.leaf 0x764b764172099))
      (.leaf 0x3b5d44e9ff)) (.fork (.fork (.leaf 0x370c14608f) (.leaf 0x1490))
      (.leaf 0x11ac8d13ee19d0839))) (.fork (.fork (.fork (.leaf 0x1dc2edd)
      (.leaf 0x129d7db837c1720af)) (.leaf 0x472ddf6ec9)) (.fork (.leaf 0x4a9ccee663)
      (.leaf 0x25791a476a37918080c3)))) (.fork (.fork (.fork (.fork (.leaf 0x19c2cdf)
      (.leaf 0x52667520e9)) (.leaf 0x370d9a6cbf)) (.fork (.leaf 0x47041c20b9)
      (.leaf 0x10da86342f1b9ca0f))) (.fork (.fork (.fork (.leaf 0x23831bf)
      (.leaf 0x436a1a10c685e42a15fa0af)) (.leaf 0x523e55f2a5)) (.fork (.leaf 0x37fd0be80f)
      (.leaf 0x148f9d5ce565712b1953ca76394eef70482d814a091))))))

/-- A part of `db6_5`. -/
def db6_5_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xbe85f2) (.leaf 0x7d7af9415a0a5))
      (.leaf 0x56250d285f)) (.fork (.fork (.leaf 0x2f1c10e07d) (.leaf 0xee5))
      (.leaf 0xeee6ff343983c67f))) (.fork (.fork (.fork (.leaf 0x1b9edcd) (.leaf 0xac5c31dbeccf3))
      (.leaf 0x468d9e6ce9)) (.fork (.leaf 0x1c0cc265eb) (.leaf 0xd186873399990ad7)))) (.fork (.fork
      (.fork (.fork (.leaf 0x148aa3f) (.leaf 0x46fddde0df)) (.leaf 0x374d606ae5)) (.fork (.fork
      (.leaf 0x3b6c196099) (.leaf 0x10b2)) (.leaf 0xeee7723b41d7890b))) (.fork (.fork (.fork
      (.leaf 0x1fcafe3) (.leaf 0x291e76f)) (.leaf 0x4a95faafc1)) (.fork (.leaf 0x33f4eba717)
      (.leaf 0x2ca90b40d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x102a80f)
      (.leaf 0x526e91f3aa8dfc2c5db8df5416206ccfe0df066830415e09b)) (.leaf 0x334d4069e5)) (.fork
      (.fork (.leaf 0x34141aa085) (.leaf 0x149a)) (.leaf 0x25012307dd))) (.fork (.fork (.fork
      (.leaf 0x1daaed1) (.leaf 0x1588)) (.leaf 0x3f6ddd6eb9)) (.fork (.leaf 0x4314cea64d)
      (.leaf 0x1dd0ede76a3b01d6c099)))) (.fork (.fork (.fork (.fork (.leaf 0x185ac2b)
      (.leaf 0x37c1aa0ad)) (.leaf 0x3ee57f2be5)) (.fork (.fork (.leaf 0x436c1d60af) (.leaf 0xdcf))
      (.leaf 0xfea7eb3f31b88a03))) (.fork (.fork (.fork (.leaf 0x23631af) (.leaf 0xd7))
      (.leaf 0x526e3971b7)) (.fork (.leaf 0x180a801)
      (.leaf 0xa47ceae72b2b8958ca75ddee096dd82d814a091)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xe04700) (.leaf 0x4e92360ee0)) (.leaf 0x3fbd2be919)) (.fork (.fork
      (.leaf 0x30a41d207b) (.leaf 0x237092c)) (.leaf 0x11ac85e3f3181875d))) (.fork (.fork (.fork
      (.leaf 0x1c06e01) (.leaf 0x2b173aa678835c1960c3)) (.leaf 0x3be5c12db9)) (.fork
      (.leaf 0x2864cb2609) (.leaf 0x95f4699dacb11)))) (.fork (.fork (.fork (.fork (.leaf 0x17c8be2)
      (.leaf 0x678830c14a087)) (.leaf 0x4a9d64eb13)) (.fork (.fork (.leaf 0x3f541aa0a3)
      (.leaf 0x64f)) (.leaf 0x4af21b895b))) (.fork (.fork (.fork (.leaf 0x21a10ce)
      (.leaf 0xef276f)) (.leaf 0x4a9e18f0b3)) (.fork (.leaf 0x4aecef6753) (.leaf 0x562e39686b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x24b1250926) (.leaf 0xac583a41be099))
      (.leaf 0x42a5432a0f)) (.fork (.fork (.leaf 0x37ac19608f) (.leaf 0x10ce))
      (.leaf 0x95f3fb9a3c869))) (.fork (.fork (.fork (.leaf 0x1de0eee) (.leaf 0x1be091))
      (.leaf 0x526ddf6ee7)) (.fork (.leaf 0x562cd16681) (.leaf 0x27f8e5c099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19e6cf1) (.leaf 0x9d54ae9fd4d1a)) (.leaf 0x3b459e2cc9)) (.fork
      (.leaf 0x4ac41c20c3) (.leaf 0x4af1bc8a21))) (.fork (.fork (.fork (.leaf 0x257f2b9)
      (.leaf 0x237d1a6)) (.leaf 0x5266753395)) (.fork (.leaf 0x1fb285b) (.leaf 0x7783b99da4ebe))))))

/-- A part of `db6_5`. -/
def db6_5_12 : Bank ℕ :=
  .fork db6_5_10 db6_5_11

/-- A part of `db6_5`. -/
def db6_5_13 : Bank ℕ :=
  .fork db6_5_9 db6_5_12

/-- A part of `db6_5`. -/
def db6_5_14 : Bank ℕ :=
  .fork db6_5_6 db6_5_13

/-- A part of `db6_5`. -/
def db6_5_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c084)
      (.leaf 0x523e75739595c4ac6394ef0773382416c091)) (.leaf 0x217e833)) (.fork (.fork
      (.leaf 0x257f2bd) (.leaf 0x46fa18cdf5)) (.leaf 0x562e937491))) (.fork (.fork (.fork
      (.leaf 0x1a16d07) (.leaf 0x9d5bfac1d60cb)) (.leaf 0x3bc5a22ccb)) (.fork (.leaf 0x4e541aa0cb)
      (.leaf 0x95f379944e756)))) (.fork (.fork (.fork (.fork (.leaf 0x250127893a)
      (.leaf 0x3841ae0af)) (.leaf 0x4345482a0f)) (.fork (.fork (.leaf 0x37dc1ae091) (.leaf 0x8f))
      (.leaf 0x1dd0eac6ed))) (.fork (.fork (.fork (.leaf 0x1f5cfac) (.leaf 0x47061a2a41))
      (.leaf 0x429df6efad)) (.fork (.leaf 0x215cece6e5) (.leaf 0xaf45022450c880a3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1cb8e54728) (.leaf 0x158b777bb1c16e09b))
      (.leaf 0x234a92d)) (.fork (.fork (.leaf 0x3304122087) (.leaf 0xc1)) (.leaf 0x8dd3f69834765)))
      (.fork (.fork (.fork (.leaf 0x1d6eeb3) (.leaf 0xac5b3c41ae0cb)) (.leaf 0x429dbaedcd)) (.fork
      (.leaf 0x2c94cea611) (.leaf 0x95f4699dacb13)))) (.fork (.fork (.fork (.fork (.leaf 0x180ac01)
      (.leaf 0x526672ecfd665af155a89e4065826411e087)) (.leaf 0x32fd79ebc5)) (.fork (.fork
      (.leaf 0x3fa41d20a3) (.leaf 0x838)) (.leaf 0xc2860a302979c9db))) (.fork (.fork (.fork
      (.leaf 0x21bf0dd) (.leaf 0x1df2eef)) (.leaf 0x4aee1b70b3)) (.fork (.leaf 0x4e7cede75b)
      (.leaf 0x36ed99690b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xc9c64c)
      (.leaf 0x237d0ce7ef307947c774)) (.leaf 0x2f652128eb)) (.fork (.fork (.leaf 0x2f6413207b)
      (.leaf 0x25792a7858b799bc80c3)) (.leaf 0x1df0e0868c30a12b0689))) (.fork (.fork (.fork
      (.leaf 0x1ba2dcf) (.leaf 0x7f43f51f94dc2)) (.leaf 0x4a6d9f6cf1)) (.fork (.leaf 0x1f9cc0e5f3)
      (.leaf 0x3809bb4ae1)))) (.fork (.fork (.fork (.fork (.leaf 0x2b915c0ade)
      (.leaf 0x5266750fe877834419e2cdf43483a417209b)) (.leaf 0x1c06ae5)) (.fork (.fork
      (.leaf 0x3b9c1ae09b) (.leaf 0xde3)) (.leaf 0x3f89fb0913))) (.fork (.fork (.fork
      (.leaf 0x1fdefe9) (.leaf 0x11c042f1de8d020d7)) (.leaf 0x4e55faafcb)) (.fork
      (.leaf 0x37b4eba721) (.leaf 0xa3e42f1db8cfc0e1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x106682f) (.leaf 0x2b1149ba47ceaa37eedc6faa56d0d281b33f83a415e09b))
      (.leaf 0x1a129eb)) (.fork (.fork (.leaf 0x34441c2087) (.leaf 0x23711b4))
      (.leaf 0x7703b59d70819))) (.fork (.fork (.fork (.leaf 0x1daeed3) (.leaf 0x2e415e0a5))
      (.leaf 0x4305dc2ec3)) (.fork (.leaf 0x4344d0264f) (.leaf 0x1fd8fe27ec3ad9b8c0a5)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1980cbe) (.leaf 0x86d431a178dce)) (.leaf 0x4725852bf7)) (.fork
      (.fork (.leaf 0x46ac1960b7) (.leaf 0x0)) (.leaf 0xfea7eb3f31b88a05))) (.fork (.fork (.fork
      (.leaf 0x23731b5) (.leaf 0x4abe19e67f)) (.leaf 0x4e5654b29b)) (.fork (.leaf 0x19c2833)
      (.leaf 0x526e72b1ca8d53fa9f94efb5ed9d6c19609b))))))

/-- A part of `db6_5`. -/
def db6_5_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x47261b20e9))
      (.leaf 0x472d0d6839)) (.fork (.fork (.leaf 0x292148e) (.leaf 0xef0))
      (.leaf 0xed26f133c9804663))) (.fork (.fork (.fork (.leaf 0x1a3ed1b) (.leaf 0xac5c319a20cf3))
      (.leaf 0x3f359facd5)) (.fork (.leaf 0x52641d20d5) (.leaf 0x29113fc9d1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1408a02) (.leaf 0x523e73f2af)) (.leaf 0x306d656ad1)) (.fork (.fork
      (.leaf 0x3afc15e09b) (.leaf 0x90)) (.leaf 0xdfe6fa3781b98901))) (.fork (.fork (.fork
      (.leaf 0x7f23f89fc0fde) (.leaf 0x1be0d5)) (.leaf 0x46b5f9afb9)) (.fork (.leaf 0x2c9cece703)
      (.leaf 0xb125111d48cc40c1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea771)
      (.leaf 0x158ba4dc72d2b468a)) (.leaf 0x2f153ca9db)) (.fork (.fork (.leaf 0x33a4172087)
      (.leaf 0x10c6)) (.leaf 0x11c886c3fa185077b))) (.fork (.fork (.fork (.leaf 0x1d82ebf)
      (.leaf 0x5266752779)) (.leaf 0x5265c12df5)) (.fork (.leaf 0x3fbcd1e649)
      (.leaf 0x46e1dd0b25)))) (.fork (.fork (.fork (.fork (.leaf 0x1822c0f)
      (.leaf 0xac5c72ddf2ed1678b37d0720b9)) (.leaf 0x37dd82ebd1)) (.fork (.fork
      (.leaf 0x43141aa0ad) (.leaf 0xce1)) (.leaf 0x1df4ee676e36e93f672a))) (.fork (.fork (.fork
      (.leaf 0x235b1ab) (.leaf 0x1488774)) (.leaf 0x4ea63931ab)) (.fork (.leaf 0x242d0367df)
      (.leaf 0x562e396e09)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd16689)
      (.leaf 0xa47c6de1520b9)) (.leaf 0x382d2b6901)) (.fork (.fork (.leaf 0x303419a07d)
      (.leaf 0x5266922958)) (.leaf 0x6ee3749b9071f))) (.fork (.fork (.fork (.leaf 0x1bd8dea)
      (.leaf 0xa4cceae72adf5)) (.leaf 0x3b4dbc6dbb)) (.fork (.leaf 0x21a4d125f3)
      (.leaf 0x4371d80afd)))) (.fork (.fork (.fork (.fork (.leaf 0x1656b27)
      (.leaf 0x11c18d6c6aa152ef9773bb71da4ec9678b37d0be81b075837c1aa0b7)) (.leaf 0x431564aafd))
      (.fork (.fork (.leaf 0x3ee41720a5) (.leaf 0x662)) (.leaf 0x4e8a17c93b))) (.fork (.fork (.fork
      (.leaf 0x217f0bd) (.leaf 0x21a20af)) (.leaf 0x47061a30a9)) (.fork (.leaf 0x3b5ceae72f)
      (.leaf 0x9d44e7a354eda))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x11ec8f4)
      (.leaf 0xac5d26e358681)) (.leaf 0x3eb541aa03)) (.fork (.fork (.leaf 0x373c15e091)
      (.leaf 0x857)) (.leaf 0x9d23f91a2885f))) (.fork (.fork (.fork (.leaf 0x1dd2ee5)
      (.leaf 0x3ac17209b)) (.leaf 0x4e55dcaedb)) (.fork (.leaf 0x523ccfe675)
      (.leaf 0x25790dc7f634718580e9)))) (.fork (.fork (.fork (.fork (.leaf 0x19d2ce7)
      (.leaf 0x52665720e9)) (.leaf 0x37b59facc1)) (.fork (.leaf 0x4a6c1960c1)
      (.leaf 0x8dd46c1bb8a17))) (.fork (.fork (.fork (.leaf 0x254d2a4) (.leaf 0x4afa34ced6))
      (.leaf 0x526e5772a7)) (.fork (.leaf 0x3b9d0ae81b)
      (.leaf 0xa47ceae72b2b8958ca9e53b1ca777b82416c091))))))

/-- A part of `db6_5`. -/
def db6_5_17 : Bank ℕ :=
  .fork db6_5_15 db6_5_16

/-- A part of `db6_5`. -/
def db6_5_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x14a0a3) (.leaf 0x2b1149895c43612bc0e9))
      (.leaf 0x46d50aa837)) (.fork (.fork (.leaf 0x27473a1) (.leaf 0x11be))
      (.leaf 0x76137499c464f))) (.fork (.fork (.fork (.leaf 0x68f3471a34d18)
      (.leaf 0x253b0b167d82bc14a087)) (.leaf 0x3edd9cecd3)) (.fork (.leaf 0x4ea41d20cb)
      (.leaf 0x1dd0e5c701)))) (.fork (.fork (.fork (.fork (.leaf 0x12be95b) (.leaf 0x4eadc1677b))
      (.leaf 0x4705482a19)) (.fork (.fork (.leaf 0x382c1d6091) (.leaf 0x10a7))
      (.leaf 0xd1068333c99bc8f5))) (.fork (.fork (.fork (.leaf 0x1f98fca) (.leaf 0xa48a904cfe0df))
      (.leaf 0x42f5f9afaf)) (.fork (.leaf 0x2c4cea6703) (.leaf 0x2c090640af))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xeb875a) (.leaf 0x562e9360eb)) (.leaf 0x2746941)) (.fork (.fork
      (.leaf 0x335414a087) (.leaf 0xaf)) (.leaf 0x237d0ce7ef307947c771))) (.fork (.fork (.fork
      (.leaf 0x1d72eb7) (.leaf 0x2b160cb)) (.leaf 0x4e55beadeb)) (.fork (.leaf 0x1a3a68f)
      (.leaf 0x13a89cf46a9db4b1d)))) (.fork (.fork (.fork (.fork (.leaf 0x180ec05)
      (.leaf 0x562ddf2ed1678b37c1ae087)) (.leaf 0x36e57b2bcf)) (.fork (.fork (.leaf 0x42c41820ad)
      (.leaf 0x82d)) (.leaf 0x1a34d0667e33013d6716))) (.fork (.fork (.fork (.leaf 0x234f1a1)
      (.leaf 0x293348f)) (.leaf 0x526e1b70c7)) (.fork (.leaf 0x5244ee2767)
      (.leaf 0x7f63ad9b8c919)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xcec674)
      (.leaf 0x4af21b895e)) (.leaf 0x332d2168f7)) (.fork (.fork (.leaf 0x2fb415a07b)
      (.leaf 0xa47c346152afe)) (.leaf 0x2c095a0703))) (.fork (.fork (.fork (.leaf 0x1bcede1)
      (.leaf 0x562da200cd)) (.leaf 0x4e5da0ecfd)) (.fork (.leaf 0x20dccae5f3)
      (.leaf 0xfe87ef3ed9d64af5)))) (.fork (.fork (.fork (.fork (.leaf 0x1606aff)
      (.leaf 0x867bf7c1be0af)) (.leaf 0x3f05622af3)) (.fork (.fork (.leaf 0x3bec1d609b)
      (.leaf 0x775)) (.leaf 0x46e2348927))) (.fork (.fork (.fork (.leaf 0x21530a7)
      (.leaf 0x2178d020d7)) (.leaf 0x46861630a7)) (.fork (.leaf 0x3824ef271f)
      (.leaf 0x9584341de0d100eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c085e)
      (.leaf 0xac5d26e3590cf)) (.leaf 0x3b254329fb)) (.fork (.fork (.leaf 0x36ec136091)
      (.leaf 0xb8)) (.leaf 0x8d846999d8837))) (.fork (.fork (.fork (.leaf 0x1dc2edb)
      (.leaf 0x46ea360ddc)) (.leaf 0x4725df2ec7)) (.fork (.leaf 0x4a94cea661)
      (.leaf 0x25791a476a37918080c1)))) (.fork (.fork (.fork (.fork (.leaf 0x67133819bccdc)
      (.leaf 0x9d44ae1fd0d18)) (.leaf 0x36ed996cc1)) (.fork (.leaf 0x46fc1be0b7)
      (.leaf 0x10d886242e9b98a0f))) (.fork (.fork (.fork (.leaf 0x23811be) (.leaf 0x42f61660af))
      (.leaf 0x4ea657329b)) (.fork (.leaf 0x1bca815) (.leaf 0x4a9e18e0d7))))))

/-- A part of `db6_5`. -/
def db6_5_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xbd45e8) (.leaf 0x3edd7c6a03))
      (.leaf 0x526d0d6857)) (.fork (.fork (.leaf 0x2b17589) (.leaf 0x818))
      (.leaf 0x7753429834677))) (.fork (.fork (.fork (.leaf 0x1b92dc7) (.leaf 0x10c7679837c19608f))
      (.leaf 0x437da3ece3)) (.fork (.leaf 0x1b8cbe65e9) (.leaf 0x68f34519d8ad5)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2899444a20) (.leaf 0x158b77dbbbd0d2861)) (.leaf 0x33f563aad7)) (.fork
      (.fork (.leaf 0x3b4c18609b) (.leaf 0x76e)) (.leaf 0x7753b59d84909))) (.fork (.fork (.fork
      (.leaf 0x1fcafe1) (.leaf 0x46fe19ea3f)) (.leaf 0x4a75f9afc3)) (.fork (.leaf 0x19d671b)
      (.leaf 0xb2442a1d90ce80d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x205102080e)
      (.leaf 0x149b9d4a4e90a876433a19a81ae0cd)) (.leaf 0x2fe54329dd)) (.fork (.fork
      (.leaf 0x33f419a087) (.leaf 0x1499)) (.leaf 0x75c3a91c58e046e3))) (.fork (.fork (.fork
      (.leaf 0x1da6ed1) (.leaf 0x158b)) (.leaf 0x3ee5d92eb5)) (.fork (.leaf 0x42cccc664f)
      (.leaf 0x1a38d1268433a99c0085)))) (.fork (.fork (.fork (.fork (.leaf 0x1846c1f)
      (.leaf 0x158b77733c59be81b)) (.leaf 0x3edd7eebe3)) (.fork (.fork (.leaf 0x43641d20ad)
      (.leaf 0xdcd)) (.leaf 0xfe87ea3f29b84a03))) (.fork (.fork (.fork (.leaf 0x23631ad)
      (.leaf 0x860)) (.leaf 0x52663931b5)) (.fork (.leaf 0x28650727e9) (.leaf 0x9d5b825bd671f))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xddc6ec)
      (.leaf 0x149ba47ceae5791ca777830c15a099)) (.leaf 0x1fc6919)) (.fork (.fork
      (.leaf 0x30841c207d) (.leaf 0x11a5)) (.leaf 0x8d8430182075b))) (.fork (.fork (.fork
      (.leaf 0x1c06dff) (.leaf 0x9cf4ab9fbcd0e)) (.leaf 0x3b9dbeedbb)) (.fork (.leaf 0x285ccae607)
      (.leaf 0x12ba9584689da4b11)))) (.fork (.fork (.fork (.fork (.leaf 0x17b4bd8)
      (.leaf 0x1df2ce606f832c132085)) (.leaf 0x4a7563ab13)) (.fork (.fork (.leaf 0x3f3419a0a5)
      (.leaf 0x837)) (.leaf 0x2b1149895c43612b6688))) (.fork (.fork (.fork (.leaf 0x218f0c5)
      (.leaf 0x29220d7)) (.leaf 0x4a9618b0b1)) (.fork (.leaf 0x4a94eca751)
      (.leaf 0x7f53f81f70eb4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1232913)
      (.leaf 0x35c19a091)) (.leaf 0x429d42ea0d)) (.fork (.fork (.leaf 0x378c186091) (.leaf 0x12ba))
      (.leaf 0x13aa95d3fa9a34869))) (.fork (.fork (.fork (.leaf 0x1dd6ee9) (.leaf 0x1be099))
      (.leaf 0x5265df2ee5)) (.fork (.leaf 0x5624d1267f) (.leaf 0x2b91028091)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19e4cf0) (.leaf 0x52667570c56ff373015e08f)) (.leaf 0x3afd9beccb))
      (.fork (.leaf 0x4abc1be0c1) (.leaf 0x25752a694e3789442752))) (.fork (.fork (.fork
      (.leaf 0x257b2b9) (.leaf 0x4afe37c0c3)) (.leaf 0x5246743397)) (.fork (.leaf 0x3bed0d681b)
      (.leaf 0x9d5b825bda75d))))))

/-- A part of `db6_5`. -/
def db6_5_20 : Bank ℕ :=
  .fork db6_5_18 db6_5_19

/-- A part of `db6_5`. -/
def db6_5_21 : Bank ℕ :=
  .fork db6_5_17 db6_5_20

/-- A part of `db6_5`. -/
def db6_5_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098)
      (.leaf 0x2b114989d44afe3950da86c3fb4ef40e9)) (.leaf 0x43450c282f)) (.fork (.fork
      (.leaf 0x274739f) (.leaf 0x237c0c1)) (.leaf 0x3ad9b8c645))) (.fork (.fork (.fork
      (.leaf 0x1a2ad11) (.leaf 0x679832c1860af)) (.leaf 0x3beda36ccb)) (.fork (.leaf 0x4e7c1be0cb)
      (.leaf 0x4e89c04a3f)))) (.fork (.fork (.fork (.fork (.leaf 0x12b6959)
      (.leaf 0x8e4bbe41d209b)) (.leaf 0x468d446a19)) (.fork (.fork (.leaf 0x38041c2091)
      (.leaf 0x12a7)) (.leaf 0x2ca96048e1))) (.fork (.fork (.fork (.leaf 0x1f72fb7)
      (.leaf 0xa48c33e18b0b1)) (.leaf 0x42c5f82fad)) (.fork (.leaf 0x2b54e2a701)
      (.leaf 0xafe50720b8c9c0ad))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d58ea4750)
      (.leaf 0x9d54e82358edc)) (.leaf 0x472d2b6929)) (.fork (.fork (.leaf 0x332c136087)
      (.leaf 0x12b1)) (.leaf 0x8dd3f69834767))) (.fork (.fork (.fork (.leaf 0x1d6eeb5)
      (.leaf 0xac5b3c41960a3)) (.leaf 0x469dbceddd)) (.fork (.leaf 0x185a68f)
      (.leaf 0x13aa9d046b1db8b1b)))) (.fork (.fork (.fork (.fork (.leaf 0x180ac03)
      (.leaf 0xac5bbe59e2ce666f835c186099)) (.leaf 0x334d7c6bc5)) (.fork (.fork
      (.leaf 0x429c16e0ad) (.leaf 0xb26)) (.leaf 0xc2a60b30317a09dd))) (.fork (.fork (.fork
      (.leaf 0x23471a1) (.leaf 0x23931bf)) (.leaf 0x523e19f0c5)) (.fork (.leaf 0x4eacef675d)
      (.leaf 0x3be5c12d19)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xcba659)
      (.leaf 0x94ebf2df82af3)) (.leaf 0x33052028f7)) (.fork (.fork (.leaf 0x2f8c14607b)
      (.leaf 0x4af2152de1)) (.leaf 0x1df4e0a68d30a92b468f))) (.fork (.fork (.fork (.leaf 0x1bbadd9)
      (.leaf 0x562da20cf3)) (.leaf 0x4a9da0ecf3)) (.fork (.leaf 0x20b4c9a5f3)
      (.leaf 0xfea7f03ee1d68af3)))) (.fork (.fork (.fork (.fork (.leaf 0x2c095fcafc)
      (.leaf 0x1de0ee6678b37c15e09b)) (.leaf 0x1dd2b2b)) (.fork (.fork (.leaf 0x3bc41c209b)
      (.leaf 0xde1)) (.leaf 0x237d1b48d0429924e656))) (.fork (.fork (.fork (.leaf 0x1fdefed)
      (.leaf 0x12bc92c)) (.leaf 0x5245fc2fd7)) (.fork (.leaf 0x37dcece721)
      (.leaf 0x95a4351de8d140e9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x21690ac854)
      (.leaf 0x562e936ee1)) (.leaf 0x1bcaa27)) (.fork (.fork (.leaf 0x346c1d6087) (.leaf 0xb7))
      (.leaf 0x7703b59d7081b))) (.fork (.fork (.fork (.leaf 0x7703b79db8eda)
      (.leaf 0x9d4b825bda779)) (.leaf 0x46fdddeec7)) (.fork (.leaf 0x4704d02659)
      (.leaf 0x23711ae8d237699d40b7)))) (.fork (.fork (.fork (.fork (.leaf 0x1996cc9)
      (.leaf 0xac5b441a0ccf2)) (.leaf 0x4e9584ac11)) (.fork (.leaf 0x46d41aa0b7)
      (.leaf 0x10da86342f1b9ca0d))) (.fork (.fork (.fork (.leaf 0x23731b7) (.leaf 0x4ac637d0a9))
      (.leaf 0x4e7e55f29b)) (.fork (.leaf 0x1b8e815) (.leaf 0x4e8a3611ae76f302ceb60cb))))))

/-- A part of `db6_5`. -/
def db6_5_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf 0x853bee5f5ea05))
      (.leaf 0x52450c2857)) (.fork (.fork (.leaf 0x2937499) (.leaf 0x81b)) (.leaf 0x3b7981c66b)))
      (.fork (.fork (.fork (.leaf 0x1b8adc3) (.leaf 0xa4cb82c19a091)) (.leaf 0x42f59facdf)) (.fork
      (.leaf 0x56241d20df) (.leaf 0xd186873399990ad5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x141ea0d) (.leaf 0x68834199e4cde)) (.leaf 0x33555eaad7)) (.fork (.fork
      (.leaf 0x3b2417209b) (.leaf 0x10a8)) (.leaf 0xeee7723b41d78909))) (.fork (.fork (.fork
      (.leaf 0x1fcafdf) (.leaf 0xe0)) (.leaf 0x472dfd6fb9)) (.fork (.leaf 0x1846775)
      (.leaf 0xb2642b1d98cec0d5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbc7dc)
      (.leaf 0xac5d26e392edc)) (.leaf 0x2f9540a9dd)) (.fork (.fork (.leaf 0x33cc186087)
      (.leaf 0xed3)) (.leaf 0x86f3fb985c77b))) (.fork (.fork (.fork (.leaf 0x1d86ec1)
      (.leaf 0x562c1860b7)) (.leaf 0x5625c12dff)) (.fork (.leaf 0x42a4cb264f)
      (.leaf 0x46e1dd0b27)))) (.fork (.fork (.fork (.fork (.leaf 0x1832c17)
      (.leaf 0x1df4ee676e382d0d281b074835c136091)) (.leaf 0x3bed856bdb)) (.fork (.fork
      (.leaf 0x433c1be0ad) (.leaf 0x10dd)) (.leaf 0x1df4ee676e36e93fe72a))) (.fork (.fork (.fork
      (.leaf 0x23631ab) (.leaf 0x237e85f)) (.leaf 0x523e37f1b5)) (.fork (.leaf 0x283d05e7e9)
      (.leaf 0x4725fd20e9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd1e68b)
      (.leaf 0xef0773030c1720af)) (.leaf 0x3bed2b690b)) (.fork (.fork (.leaf 0x305c1ae07d)
      (.leaf 0x2932958)) (.leaf 0x11aa85d3f2981475b))) (.fork (.fork (.fork (.leaf 0x1beedf5)
      (.leaf 0x158b67883a41ae0cb)) (.leaf 0x3b75bdadbb)) (.fork (.leaf 0x2834c9a607)
      (.leaf 0x4371d80aff)))) (.fork (.fork (.fork (.fork (.leaf 0x17a0bce)
      (.leaf 0x158b777b4419e2cdf)) (.leaf 0x2372b2b)) (.fork (.fork (.leaf 0x3f0c1860a5)
      (.leaf 0x72e)) (.leaf 0x2b1549a95d43692b268a))) (.fork (.fork (.fork (.leaf 0x21830bf)
      (.leaf 0x25620c3)) (.leaf 0x472e1b70a9)) (.fork (.leaf 0x234a757)
      (.leaf 0xee876f3b51d80eb6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1214908)
      (.leaf 0xa47cac654a0d5)) (.leaf 0x3edd42ea03)) (.fork (.fork (.leaf 0x3764172091)
      (.leaf 0x677)) (.leaf 0x13a09583f81a20861))) (.fork (.fork (.fork (.leaf 0x1dd2ee7)
      (.leaf 0x37c1720af)) (.leaf 0x4ea5df2edb)) (.fork (.leaf 0x5264d12675)
      (.leaf 0xad44f223d0e28087)))) (.fork (.fork (.fork (.fork (.leaf 0x19dace7)
      (.leaf 0xa4cceac1aa08f)) (.leaf 0x3825a32cbf)) (.fork (.leaf 0x4a941aa0c1)
      (.leaf 0x11ca8db46b1bb0a19))) (.fork (.fork (.fork (.leaf 0x25632af) (.leaf 0xee872e))
      (.leaf 0x562e5772b1)) (.fork (.leaf 0x3bc50c281b)
      (.leaf 0x523e75739595c4ac654f1ca777b82416c091))))))

/-- A part of `db6_5`. -/
def db6_5_24 : Bank ℕ :=
  .fork db6_5_22 db6_5_23

/-- A part of `db6_5`. -/
def db6_5_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6)
      (.leaf 0x1588a4dd23e7572bf957c72a188eef)) (.leaf 0x47050c2839)) (.fork (.fork
      (.leaf 0x27553a8) (.leaf 0xeef)) (.leaf 0x76b379980c661))) (.fork (.fork (.fork
      (.leaf 0x1a3ad19) (.leaf 0x32c11e085)) (.leaf 0x3f0d9e6cd5)) (.fork (.leaf 0x523c1be0d5)
      (.leaf 0x25792588e1)))) (.fork (.fork (.fork (.fork (.leaf 0x13b89da)
      (.leaf 0xac5bbe41c209b)) (.leaf 0x257aa27)) (.fork (.fork (.leaf 0x3ad414a09b)
      (.leaf 0x10b1)) (.leaf 0xdfe6fa3781b988ff))) (.fork (.fork (.fork (.leaf 0x1fb6fd7)
      (.leaf 0x1a001be0d7)) (.leaf 0x4685f82fb7)) (.fork (.leaf 0x2c74eba703)
      (.leaf 0xa1649320d8cac0b9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dd0ee076e)
      (.leaf 0x158ba4dbb701860ad)) (.leaf 0x2bd540a9d3)) (.fork (.fork (.leaf 0x337c15e087)
      (.leaf 0x10c5)) (.leaf 0x11ca86d3fa9854779))) (.fork (.fork (.fork (.leaf 0x1d82ebd)
      (.leaf 0x139794db73c1be0d5)) (.leaf 0x4ea5c12deb)) (.fork (.leaf 0x3f04cc2643)
      (.leaf 0x9d246c1dc0b1d)))) (.fork (.fork (.fork (.fork (.leaf 0x1822c0b) (.leaf 0x35419608f))
      (.leaf 0x370d7c6bcf)) (.fork (.fork (.leaf 0x42ec1960ad) (.leaf 0x832))
      (.leaf 0x1df4ee676e36e93f272a))) (.fork (.fork (.fork (.leaf 0x234f1a3)
      (.leaf 0x14909d0380147e770)) (.leaf 0x562e1b70d1)) (.fork (.leaf 0x526cef6767)
      (.leaf 0x3ba1dbc9fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd0267f)
      (.leaf 0x11ca7f43f29f72dd86e1280c1720a3)) (.leaf 0x36ed216901)) (.fork (.fork
      (.leaf 0x2fe417207d) (.leaf 0xa4c523a368b2a)) (.leaf 0x33a99c0717))) (.fork (.fork (.fork
      (.leaf 0x1bcede3) (.leaf 0x5265a0e0cb)) (.leaf 0x3afdb9edbb)) (.fork (.leaf 0x217ccfe5f3)
      (.leaf 0x7f73f91d70af5)))) (.fork (.fork (.fork (.fork (.leaf 0x1638b1a)
      (.leaf 0x6dcb32d9828f7)) (.leaf 0x3f2d636af3)) (.fork (.fork (.leaf 0x3ebc15e0a5)
      (.leaf 0xdff)) (.leaf 0x46e2348929))) (.fork (.fork (.fork (.leaf 0x86042fa1790ba)
      (.leaf 0x1c02091)) (.leaf 0x46de18f0a9)) (.fork (.leaf 0x1d6e72f) (.leaf 0x1280918)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x11c48e0) (.leaf 0xa4d83a41aa08f))
      (.leaf 0x1dbe9ff)) (.fork (.fork (.leaf 0x371414a091) (.leaf 0xeb)) (.leaf 0x7ed342965485b)))
      (.fork (.fork (.fork (.leaf 0x1dc2edf) (.leaf 0x2536fe8065830c15e0a3)) (.leaf 0x4ac5de2ed3))
      (.fork (.leaf 0x4abccfe661) (.leaf 0x27451ae85f3b7981c0cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19c6cdf) (.leaf 0xd1968833281d20b9)) (.leaf 0x37859e2cbf)) (.fork
      (.leaf 0x47241d20b7) (.leaf 0x11c88da46a9baca17))) (.fork (.fork (.fork (.leaf 0x23951c8)
      (.leaf 0x46fa150a0f)) (.leaf 0x52465632a7)) (.fork (.leaf 0x3b1d06e819)
      (.leaf 0x4a9e53b1ca6ec035c1720a3))))))

/-- A part of `db6_5`. -/
def db6_5_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xc10606)
      (.leaf 0x958bf91fc0fc157928092320a5)) (.leaf 0x562d0d6861)) (.fork (.fork
      (.leaf 0x2f3c11e07b) (.leaf 0x12bc859c2a5bc20c3)) (.leaf 0xeee6ff343983c681))) (.fork (.fork
      (.fork (.leaf 0x1ba2dcd) (.leaf 0x10c76fbb3cc1be0cb)) (.leaf 0x46eda16ced)) (.fork
      (.leaf 0x1d4ccc65eb) (.leaf 0xd1a68833a1994ad7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x148aa41) (.leaf 0x68d34419d0cca)) (.leaf 0x1bb6ae5)) (.fork (.fork
      (.leaf 0x3b7419a09b) (.leaf 0xec9)) (.leaf 0xef07733b49d7c90b))) (.fork (.fork (.fork
      (.leaf 0x1fd6fe9) (.leaf 0x237eeef)) (.leaf 0x4a9dfaefc3)) (.fork (.leaf 0x36e4e5271f)
      (.leaf 0xa404301dc0d000df))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1034818)
      (.leaf 0x523e19e67f)) (.leaf 0x335540a9e7)) (.fork (.fork (.leaf 0x341c1ae087)
      (.leaf 0x11b7)) (.leaf 0x25012307df))) (.fork (.fork (.fork (.leaf 0x1daeed1)
      (.leaf 0xa4cce5654b0da86337f815e08f)) (.leaf 0x429dd8eebd)) (.fork (.leaf 0x431ccee64f)
      (.leaf 0x1dd0ede76a3b01d6c09b)))) (.fork (.fork (.fork (.fork (.leaf 0x185ec2b)
      (.leaf 0x158b77733c59be0ad)) (.leaf 0x429d7eebed)) (.fork (.fork (.leaf 0x46841820b7)
      (.leaf 0xdf4)) (.leaf 0x7f73f69b90a03))) (.fork (.fork (.fork (.leaf 0x8dd46e236d1b4)
      (.leaf 0xd4)) (.leaf 0x56263931bf)) (.fork (.leaf 0x181e801)
      (.leaf 0x9d44e7a72afb76f5b6e414a091)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c68e2c714) (.leaf 0x562e9373ab)) (.leaf 0x217e941)) (.fork (.fork
      (.leaf 0x30ac1d607d) (.leaf 0x149ba47bb481860b9)) (.leaf 0x11b48623f51828765))) (.fork (.fork
      (.fork (.leaf 0x1c14e08) (.leaf 0x158b9d533c41ae0cb)) (.leaf 0x3bedc16dbb)) (.fork
      (.leaf 0x2884cc2607) (.leaf 0x12b89574681da0b13)))) (.fork (.fork (.fork (.fork
      (.leaf 0x17dcbec) (.leaf 0x3479a28cec)) (.leaf 0x4e5564ab1b)) (.fork (.fork
      (.leaf 0x3f5c1ae0a5) (.leaf 0xec1)) (.leaf 0x2b1149895c43612be688))) (.fork (.fork (.fork
      (.leaf 0x86f43721b50d8) (.leaf 0x10d285f)) (.leaf 0x4abe19f0b1)) (.fork (.leaf 0x4e54eca75b)
      (.leaf 0x237f0a97783b99da490b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x125a927)
      (.leaf 0x562e9371ac)) (.leaf 0x42cd446a0f)) (.fork (.fork (.leaf 0x37b419a091) (.leaf 0x674))
      (.leaf 0x13a895c3fa1a3086b))) (.fork (.fork (.fork (.leaf 0x1de2eef) (.leaf 0x52461a2681))
      (.leaf 0x5625df2eef)) (.fork (.leaf 0x2044e426e5) (.leaf 0x9f84842060e5009b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x19f8cfa) (.leaf 0x2b173aa862b3cc1ae0af)) (.leaf 0x3b4d9e6ccb)) (.fork
      (.leaf 0x4ae41d20c1) (.leaf 0x4af1bc8a23))) (.fork (.fork (.fork (.leaf 0x257b2bb)
      (.leaf 0x257f1be)) (.leaf 0x526e757397)) (.fork (.leaf 0x429d06e82d) (.leaf 0x3ba9dacec2))))))

/-- A part of `db6_5`. -/
def db6_5_27 : Bank ℕ :=
  .fork db6_5_25 db6_5_26

/-- A part of `db6_5`. -/
def db6_5_28 : Bank ℕ :=
  .fork db6_5_24 db6_5_27

/-- A part of `db6_5`. -/
def db6_5_29 : Bank ℕ :=
  .fork db6_5_21 db6_5_28

/-- A part of `db6_5`. -/
def db6_5_30 : Bank ℕ :=
  .fork db6_5_14 db6_5_29

/-- The clauses of the refutation of the board 6_5. -/
def db6_5 : Bank ℕ :=
  db6_5_30

end RACatalog.S4N0.RA2997
