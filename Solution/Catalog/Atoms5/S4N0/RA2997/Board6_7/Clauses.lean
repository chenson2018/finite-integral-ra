/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_7 of $2997_{3013}$

The board of the chart 7 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db6_7.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_7. -/
def board6_7 : Board :=
  ⟨27,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0xad6b5ac221041418, 0x7bdef7bdef7bdef5,
        0xb5ad621041123def, 0xef7bdef7bdef7ad6, 0xd6b10411111ef7bd, 0xbdef7bdef7bd6b5a,
        0x584111088f7bdef7, 0xf7bdef7bdeb5ad6b, 0x11108247bdef7bde, 0xdef7bdef5ad6b5ac,
        0xad6b43def7bdef7b, 0x1ac632106418c1b5, 0xb5a06378def7bc84, 0x6b20c8418c135ad6,
        0xd0318def7908f78c, 0x2d6418c131ad6b5a, 0x18def211ef7bd642, 0x318c131916b5ad68,
        0xef23def78c645908, 0xc131906b5ad6b43d, 0x3def18def2116320, 0x190845ad6b5a1ef2,
        0x318c631ac6318c13, 0x6323def7bc6423de, 0xdef18c637bc1320d, 0xdef7bde37bc6f7b,
        0x1bde378c1f18c8b2, 0xf7bdef1bdef1bde3, 0xef18c1378d6422c6, 0xdef78def78c637bd,
        0x8c1378c645906b7b, 0x7bc6f78de31bdef7, 0x318c6b211631bdef, 0xe37bc637bdef7bc1,
        0xde31bc6f791ef7bd, 0xbfffffffffcc1f7b, 0x18de37bc8f7bdef1, 0xffffffffe137bdef,
        0x637bc8f7bdef78df, 0xffffcc1fffdef1bc, 0xbde47bdef7bc6fff, 0xffe137ffef78de31,
        0x47bdef7bde37ffff, 0x1ffffff18def1bde, 0xdef7bdef1bffffcc, 0xfffff8c6f78def23,
        0x7bdef78dffffe137, 0xffcde31bdef23de3, 0xef7bc6fffe1fffff, 0xe637bc6f23de37bd,
        0xbde37fe1ffffffff, 0x7bdef23de318def7, 0xf18c1fffffffffff, 0xef791ef18c6f7bde,
        0x137ffffffffffbd]),
    (words [0x0, 0x7c0000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x30d0, 0x0,
        0x60b000, 0x0, 0xc1900000, 0x0, 0x8160400000, 0x0, 0x80c840000000, 0x0, 0x180007000000000])⟩

/-- A part of `db6_7`. -/
def db6_7_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf807a)
      (.leaf 0xf697ae30a900e6ef074826411e087)) (.leaf 0x431d0ae7fd)) (.fork (.fork
      (.leaf 0x350c13607d) (.leaf 0x4725cb26f7)) (.leaf 0x5c1e1670a9))) (.fork (.fork (.fork
      (.leaf 0x1886c3d) (.leaf 0x7b4b96dc8a6f9)) (.leaf 0x3d7d86ac2b)) (.fork (.leaf 0x1ff4dde69f)
      (.leaf 0x32691c885d36416ea84a)))) (.fork (.fork (.fork (.fork (.leaf 0x10ac854)
      (.leaf 0x6c83529a6cd2c)) (.leaf 0x36754e69fb)) (.fork (.fork (.leaf 0x3ee41ea091)
      (.leaf 0xe46)) (.leaf 0x2e211b67cd3a314ae72a))) (.fork (.fork (.fork (.leaf 0x1ed0f66)
      (.leaf 0x7dba154dc4091)) (.leaf 0x3eb5d3ee45)) (.fork (.leaf 0x42f4e7e6ef)
      (.leaf 0x18f0b6a52e2100e640e1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xdf26f7)
      (.leaf 0x37283ac14a08f)) (.leaf 0x3abd2d28fb)) (.fork (.fork (.leaf 0x3a5c1c2087)
      (.leaf 0x1ed26f9)) (.leaf 0x95848923d119a6a6))) (.fork (.fork (.fork (.leaf 0x1b2ed93)
      (.leaf 0x1852091)) (.leaf 0x3d75a82d37)) (.fork (.leaf 0x3964dee6d9) (.leaf 0x11f4085))))
      (.fork (.fork (.fork (.fork (.leaf 0x52c29594a8a52) (.leaf 0x1852099)) (.leaf 0x3a856eeb13))
      (.fork (.fork (.leaf 0x474c1e60a3) (.leaf 0xb10)) (.leaf 0xeaa72d3941a5cb11))) (.fork (.fork
      (.fork (.leaf 0x23871bf) (.leaf 0x3da5cb66f9)) (.leaf 0x4705f4af69)) (.fork
      (.leaf 0x366d0aa7dd) (.leaf 0xe53)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1e80f2) (.leaf 0x8e046da0ecf6761e2010dc60a5)) (.leaf 0x34cd1f68f1)) (.fork (.fork
      (.leaf 0x36741ea07d) (.leaf 0x3e95f36f5f)) (.leaf 0x64ce3a71cb))) (.fork (.fork (.fork
      (.leaf 0x1a7ad39) (.leaf 0x9a)) (.leaf 0x41d587ac33)) (.fork (.leaf 0x258ce8e6a7)
      (.leaf 0x326d1ca85e36496f684c)))) (.fork (.fork (.fork (.fork (.leaf 0x1232915)
      (.leaf 0x431e0ee7fd)) (.leaf 0x2e26a59)) (.fork (.fork (.leaf 0x43141e6099)
      (.leaf 0x1a967fb)) (.leaf 0x19387dd3ab14e674a))) (.fork (.fork (.fork (.leaf 0x20ed074)
      (.leaf 0x20ea091)) (.leaf 0x41dded2f5f)) (.fork (.leaf 0x25950ae7b7) (.leaf 0xe99))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xfee7f3) (.leaf 0x7cdbd7c132091)) (.leaf 0x2e2a95d))
      (.fork (.fork (.leaf 0x3da414a091) (.leaf 0x6e2)) (.leaf 0x21790767af394142e6ee))) (.fork
      (.fork (.fork (.leaf 0x74d3a61d2ce94) (.leaf 0x217afad619a5741d2091)) (.leaf 0x474db36d4b))
      (.fork (.leaf 0x3e8ce666e3) (.leaf 0x2870de4099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x163ab1b) (.leaf 0x1f70f6869c1bdcd3e099)) (.leaf 0x3505866c15)) (.fork (.fork
      (.leaf 0x64cc1ea0e9) (.leaf 0x11d5)) (.leaf 0x1f6cf667ae34d963a7f0))) (.fork (.fork (.fork
      (.leaf 0x3057829) (.leaf 0x7ae9fe8fe46e4)) (.leaf 0x606df5afa5)) (.fork (.leaf 0x3e6d0727f3)
      (.leaf 0x7af837c13208f))))))

/-- A part of `db6_7`. -/
def db6_7_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x7b3ba85cb6e47))
      (.leaf 0x47550ae807)) (.fork (.fork (.leaf 0x36241c207d) (.leaf 0xc2b))
      (.leaf 0x607e17b0b3))) (.fork (.fork (.fork (.leaf 0x191ec8d) (.leaf 0x3d9c14a099))
      (.leaf 0x3e6d8e2c2b)) (.fork (.leaf 0x2134e7e69f) (.leaf 0x3264b79)))) (.fork (.fork (.fork
      (.fork (.leaf 0x11f68f5) (.leaf 0x3d70ff8099)) (.leaf 0x429d4a6a17)) (.fork (.fork
      (.leaf 0x42a41ae09b) (.leaf 0xf5d)) (.leaf 0x303d1c07d23a594c6734))) (.fork (.fork (.fork
      (.leaf 0x1f5cfac) (.leaf 0x3e6d866091)) (.leaf 0x46fdd2ae59)) (.fork (.leaf 0x472ce7e6f9)
      (.leaf 0x8fa))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf6c7b4) (.leaf 0x10a07f6))
      (.leaf 0x472d2b6915)) (.fork (.fork (.leaf 0x3aac1ea087) (.leaf 0xf69))
      (.leaf 0x6cb34f1a649f9))) (.fork (.fork (.fork (.leaf 0x1caae51) (.leaf 0x41dcdee091))
      (.leaf 0x41dda9ad43)) (.fork (.leaf 0x3d74dda6e3) (.leaf 0x2c80fec08f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x53b29d14e4a70) (.leaf 0x186a099)) (.leaf 0x217eb7b)) (.fork (.fork
      (.leaf 0x5c3c1d20d5) (.leaf 0x1e6085)) (.leaf 0x7573951a64b13))) (.fork (.fork (.fork
      (.leaf 0x2e0d704) (.leaf 0x8e4bda5d420a3)) (.leaf 0x5c15f46f99)) (.fork (.leaf 0x3d74ff67f1)
      (.leaf 0x4725c8e6e5)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2)
      (.leaf 0x7ae1fecdde099)) (.leaf 0x365d2be8f1)) (.fork (.fork (.leaf 0x3944136087)
      (.leaf 0x29894b0a1c)) (.leaf 0x237d1b483a3d99878915))) (.fork (.fork (.fork
      (.leaf 0x6c63629b10d86) (.leaf 0x20eef6937b9a7c1ea091)) (.leaf 0x42c58f2c33)) (.fork
      (.leaf 0x3914dc66d9) (.leaf 0x11e007b)))) (.fork (.fork (.fork (.fork (.leaf 0x13f49f8)
      (.leaf 0x20ea099)) (.leaf 0x391d63ab13)) (.fork (.fork (.leaf 0x46fc1be0a3) (.leaf 0xb1c))
      (.leaf 0x29d94389e5))) (.fork (.fork (.fork (.leaf 0x217f0bb) (.leaf 0x1ed0091))
      (.leaf 0x42cdf4af5f)) (.fork (.leaf 0x350cffa7df) (.leaf 0x8ed))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x41e20e9070836) (.leaf 0x83bb53500e7fb)) (.leaf 0x64dd2ca95b)) (.fork
      (.fork (.leaf 0x3e941c2091) (.leaf 0x1077)) (.leaf 0x42f9ca4a19))) (.fork (.fork (.fork
      (.leaf 0x1d5eeab) (.leaf 0x1b20d4d4029bdc1ea091)) (.leaf 0x3d9dcb2e45)) (.fork
      (.leaf 0x41dcdf26ef) (.leaf 0x31092300a3)))) (.fork (.fork (.fork (.fork (.leaf 0x182cc14)
      (.leaf 0x8e5beb5ed2e5b)) (.leaf 0x396d87ec21)) (.fork (.leaf 0x1edcd5269f)
      (.leaf 0x2e351b685435f96c2838))) (.fork (.fork (.fork (.leaf 0x34bc10e07d)
      (.leaf 0xf663f91fc0dc80a5)) (.leaf 0x472e17b077)) (.fork (.leaf 0x3ee50ae7f3)
      (.leaf 0x41ddebe6ef))))))

/-- A part of `db6_7`. -/
def db6_7_2 : Bank ℕ :=
  .fork db6_7_0 db6_7_1

/-- A part of `db6_7`. -/
def db6_7_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0x294122087))
      (.leaf 0x46fd082805)) (.fork (.fork (.leaf 0x353414a07d) (.leaf 0x3d7d866c2b))
      (.leaf 0x5c4617b0a9))) (.fork (.fork (.fork (.leaf 0x18e0c6e) (.leaf 0x4729ed2099))
      (.leaf 0x3da587ec2b)) (.fork (.leaf 0x201cdf269f) (.leaf 0x32691c885d36416ee84a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x11e28eb) (.leaf 0x7543961c9cd2c)) (.leaf 0x1f76a75)) (.fork
      (.fork (.leaf 0x41dc14a09b) (.leaf 0x806)) (.leaf 0x303d1c07d23a594ba734))) (.fork (.fork
      (.fork (.leaf 0x1f34f98) (.leaf 0x64e32691d27db3ab1d50a734b425910aa69f))
      (.leaf 0x431dd56e51)) (.fork (.leaf 0x46fce666f7) (.leaf 0x1918a704b12150e8c0f5))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xe7c73c) (.leaf 0x3d9cdca08f)) (.leaf 0x1f76969)) (.fork
      (.fork (.leaf 0x3a841d6087) (.leaf 0x1ed26ed)) (.leaf 0xd906a534d9a589f9))) (.fork (.fork
      (.fork (.leaf 0x1c8ce44) (.leaf 0x10777b4a014dee091)) (.leaf 0x3eb5b22d37)) (.fork
      (.leaf 0x3a7ce7a6d9) (.leaf 0x11f4087)))) (.fork (.fork (.fork (.fork (.leaf 0x53129814bca5c)
      (.leaf 0x3e6d86a099)) (.leaf 0x3ebd6eeb1d)) (.fork (.fork (.leaf 0x5c141be0d5) (.leaf 0xa17))
      (.leaf 0xea872c3939a58b13))) (.fork (.fork (.fork (.leaf 0x23971c9) (.leaf 0x4755a9a0a5))
      (.leaf 0x472df5ef69)) (.fork (.leaf 0x1d2283b) (.leaf 0x3a411e085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xd506a6) (.leaf 0x3ebded2e47)) (.leaf 0x1b028f1)) (.fork (.fork
      (.leaf 0x391c122087) (.leaf 0x1ebec33)) (.leaf 0x53129614388cf))) (.fork (.fork (.fork
      (.leaf 0x1a98d4a) (.leaf 0x1f5ae5a69b03d4146091)) (.leaf 0x429d8dec33)) (.fork
      (.leaf 0x14c2739) (.leaf 0x15f89ee)))) (.fork (.fork (.fork (.fork (.leaf 0x4b425992c8962)
      (.leaf 0x431da867fd)) (.leaf 0x1b2ab7b)) (.fork (.fork (.leaf 0x46d41aa0a3) (.leaf 0x7fc))
      (.leaf 0x32691d27db3aa14ee746))) (.fork (.fork (.fork (.leaf 0x21510a6) (.leaf 0x4725ece091))
      (.leaf 0x42a5f36f5f)) (.fork (.leaf 0x34dcfe27dd) (.leaf 0x8f0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x100c804) (.leaf 0x3e8df32c29)) (.leaf 0x304695d)) (.fork (.fork
      (.leaf 0x3e6c1ae091) (.leaf 0x6f7)) (.leaf 0x21750747ae39394326ec))) (.fork (.fork (.fork
      (.leaf 0x7573ab1d54ea8) (.leaf 0x10bc83b3d79ca06ee)) (.leaf 0x3d75c9ee45)) (.fork
      (.leaf 0x3ebce7e6e5) (.leaf 0x2870de409b)))) (.fork (.fork (.fork (.fork (.leaf 0x1642b1d)
      (.leaf 0x4314dde099)) (.leaf 0x3915852c1f)) (.fork (.fork (.leaf 0x64dc1ea0eb)
      (.leaf 0x11d2)) (.leaf 0x1f6cf667ae34d96427f0))) (.fork (.fork (.fork (.leaf 0x3273937)
      (.leaf 0x1eccb1a3f91fc0dc80a5)) (.leaf 0x64cdf76fad)) (.fork (.leaf 0x3eb50967f1)
      (.leaf 0x3d7d86a099))))))

/-- A part of `db6_7`. -/
def db6_7_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00de) (.leaf 0x1b8c14a091))
      (.leaf 0x608d0a2847)) (.fork (.fork (.leaf 0x364c1d607d) (.leaf 0x3534ff60a3))
      (.leaf 0x60763931bf))) (.fork (.fork (.fork (.leaf 0x1a72d37) (.leaf 0x1ed0099))
      (.leaf 0x3e958f6c2b)) (.fork (.leaf 0x215ce9269f) (.leaf 0x326d1ca85e36496f284c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x122a913) (.leaf 0x4315a82099)) (.leaf 0x2372a59)) (.fork (.fork
      (.leaf 0x42cc1c209b) (.leaf 0xf5e)) (.leaf 0x326d1d47dc3aa94e2748))) (.fork (.fork (.fork
      (.leaf 0x1f76fb7) (.leaf 0x41d5a960a3)) (.leaf 0x472dd42e5b)) (.fork (.leaf 0x25650967b5)
      (.leaf 0x8f7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbc7dc)
      (.leaf 0x7ae1ff013208f)) (.leaf 0x47552ca915)) (.fork (.fork (.leaf 0x3d7c136091)
      (.leaf 0x6e5)) (.leaf 0xd926a634e1a5c9fb))) (.fork (.fork (.fork (.leaf 0x1cb6e59)
      (.leaf 0x489212cd4c69f)) (.leaf 0x431db3ad43)) (.fork (.leaf 0x3d9cdee6e3)
      (.leaf 0x2c80fec091)))) (.fork (.fork (.fork (.fork (.leaf 0x1624b10)
      (.leaf 0x7553969ca0d2e)) (.leaf 0x34bd842c17)) (.fork (.fork (.leaf 0x60741d20df)
      (.leaf 0xf4)) (.leaf 0x1f70f687af34e16367f2))) (.fork (.fork (.fork (.leaf 0x2e3b71b)
      (.leaf 0x3e95f36c2b)) (.leaf 0x5c35f5af9b)) (.fork (.leaf 0x3d9d00a7f1)
      (.leaf 0x42a5ebec35)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xde66ef)
      (.leaf 0x7cdbd7d866c2b)) (.leaf 0x1d1e8fb)) (.fork (.fork (.leaf 0x396c14a087)
      (.leaf 0x2392f69)) (.leaf 0x2140fec7bf))) (.fork (.fork (.fork (.leaf 0x1b26d91)
      (.leaf 0x1ed2d926a603cc146091)) (.leaf 0x5c158f2c6f)) (.fork (.leaf 0x393cdda6d9)
      (.leaf 0x11e007d)))) (.fork (.fork (.fork (.fork (.leaf 0x143aa17) (.leaf 0x3e8debac29))
      (.leaf 0x3a556d6b11)) (.fork (.fork (.leaf 0x47241d20a3) (.leaf 0xb13))
      (.leaf 0xc8e61f30d182cafd))) (.fork (.fork (.fork (.leaf 0x218d0c4) (.leaf 0x8e))
      (.leaf 0x4315f6ef5d)) (.fork (.leaf 0x353500e7df) (.leaf 0xd33))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x10a284b) (.leaf 0x7ae1ff0146099)) (.leaf 0x350d4329fb)) (.fork (.fork
      (.leaf 0x3ebc1d6091) (.leaf 0x7d)) (.leaf 0x2e211b67cd3a314a672a))) (.fork (.fork (.fork
      (.leaf 0x1ebcf5c) (.leaf 0x4755a9a807)) (.leaf 0x3e6dd1ae47)) (.fork (.leaf 0x42cce6a6ef)
      (.leaf 0x31092300a5)))) (.fork (.fork (.fork (.fork (.leaf 0x1854c28)
      (.leaf 0x8e59be4dc6091)) (.leaf 0x3a5d8f6c21)) (.fork (.leaf 0x1fccdca69f)
      (.leaf 0x30511c085936216d6842))) (.fork (.fork (.fork (.leaf 0x34e412207d)
      (.leaf 0x7b49bdcdc66d9)) (.leaf 0x475618f077)) (.fork (.leaf 0x41dd00e7fd)
      (.leaf 0x17108db3e69d1872a))))))

/-- A part of `db6_7`. -/
def db6_7_5 : Bank ℕ :=
  .fork db6_7_3 db6_7_4

/-- A part of `db6_7`. -/
def db6_7_6 : Bank ℕ :=
  .fork db6_7_2 db6_7_5

/-- A part of `db6_7`. -/
def db6_7_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c084) (.leaf 0x2162f5c4021bbc1ae099))
      (.leaf 0x46d506e805)) (.fork (.fork (.leaf 0x352c14607b) (.leaf 0x100e0a3))
      (.leaf 0x5c3617f0a7))) (.fork (.fork (.fork (.leaf 0x1886c3f) (.leaf 0x8e53da5c8a099))
      (.leaf 0x3d9d87ac29)) (.fork (.leaf 0x2014dee69d) (.leaf 0x326d1ca85e36496ea84c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x119c8cc) (.leaf 0x1a948073f883a414a085)) (.leaf 0x1d5aa77))
      (.fork (.fork (.leaf 0x41d4146099) (.leaf 0x1074)) (.leaf 0x2e211b67cd3a314b272a))) (.fork
      (.fork (.fork (.leaf 0x1ed2f67) (.leaf 0x1d5ce54)) (.leaf 0x3ebdd42e47)) (.fork
      (.leaf 0x46d4e526f7) (.leaf 0x1908b764ad2130e7c0e9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x39c1cd8e68732) (.leaf 0xf697afac70ff6099)) (.leaf 0x1f76967)) (.fork (.fork
      (.leaf 0x3a7c1d2085) (.leaf 0x1ed2a1c)) (.leaf 0x95848923d119e6a6))) (.fork (.fork (.fork
      (.leaf 0x1b38d9a) (.leaf 0x19348e442e9b2084a)) (.leaf 0x3e8db0ed37)) (.fork
      (.leaf 0x396cdf26db) (.leaf 0xc1e58823d0db0087)))) (.fork (.fork (.fork (.fork
      (.leaf 0x14b2a53) (.leaf 0x3e95f36091)) (.leaf 0x3eb56eab1b)) (.fork (.fork
      (.leaf 0x47541ea0a5) (.leaf 0xa1c)) (.leaf 0x7573951a64b11))) (.fork (.fork (.fork
      (.leaf 0x23951c8) (.leaf 0x41d5a96805)) (.leaf 0x4725f5af67)) (.fork (.leaf 0x36750ae7df)
      (.leaf 0xd8b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd3c69c)
      (.leaf 0x303d1c07d23a594c0734)) (.leaf 0x1a768f1)) (.fork (.fork (.leaf 0x391411e085)
      (.leaf 0x3e95ebec33)) (.leaf 0x53129614388cd))) (.fork (.fork (.fork (.leaf 0x1a84d40)
      (.leaf 0x1ea07d)) (.leaf 0x41dd87ec35)) (.fork (.leaf 0x2594e926a9) (.leaf 0x1ef8f6869c))))
      (.fork (.fork (.fork (.fork (.leaf 0x4af25712b4958) (.leaf 0x41dcffa099)) (.leaf 0x3042a63))
      (.fork (.fork (.leaf 0x431c1ea09b) (.leaf 0x7fb)) (.leaf 0x3264a75))) (.fork (.fork (.fork
      (.leaf 0x20ef075) (.leaf 0x3da5a9a091)) (.leaf 0x429df32f5d)) (.fork (.leaf 0x29c50aa7bf)
      (.leaf 0x25612246a6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa)
      (.leaf 0x7d2bd7c132091)) (.leaf 0x304295d)) (.fork (.fork (.leaf 0x3e641aa08f) (.leaf 0xa4))
      (.leaf 0x42f9ca4a17))) (.fork (.fork (.fork (.leaf 0x1d40e9e)
      (.leaf 0x4721b20d4d4029bdc1ea091)) (.leaf 0x4755b3ad4d)) (.fork (.leaf 0x3eb4e7a6e3)
      (.leaf 0xc3250b1fe8dd809b)))) (.fork (.fork (.fork (.fork (.leaf 0x1642b1b)
      (.leaf 0x7d7bda4146091)) (.leaf 0x352d87ac15)) (.fork (.fork (.leaf 0x64d41e60e9)
      (.leaf 0x10c4)) (.leaf 0x3ee9a74b1d))) (.fork (.fork (.fork (.leaf 0x326f935)
      (.leaf 0x3d99a9ab1a3f91fc0dc80a5)) (.leaf 0x607df5efa5)) (.fork (.leaf 0x3e950867f3)
      (.leaf 0x42cdebec35))))))

/-- A part of `db6_7`. -/
def db6_7_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac0d4) (.leaf 0x3ac14a091))
      (.leaf 0x5c550a283d)) (.fork (.fork (.leaf 0x36441d207b) (.leaf 0xc28))
      (.leaf 0x5c3e3931b5))) (.fork (.fork (.fork (.leaf 0x1a5ed2d) (.leaf 0xdf2099))
      (.leaf 0x3e8d8f2c29)) (.fork (.leaf 0x2154e8e69d) (.leaf 0x32691c885d36416f284a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x11f68f7) (.leaf 0x83ab52cffa099)) (.leaf 0x42c54baa17)) (.fork
      (.fork (.leaf 0x42c41be099) (.leaf 0x69f)) (.leaf 0x32691d27db3aa14e2746))) (.fork (.fork
      (.fork (.leaf 0x7de3ee9f70fb6) (.leaf 0x1866091)) (.leaf 0x4725d3ee59)) (.fork
      (.leaf 0x64d4e8e73d) (.leaf 0x8f5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf807be)
      (.leaf 0xf5c3fe03a413208f)) (.leaf 0x474d2c6913)) (.fork (.fork (.leaf 0x3d7413208f)
      (.leaf 0xf66)) (.leaf 0xd906a534d9a589fb))) (.fork (.fork (.fork (.leaf 0x1cb4e58)
      (.leaf 0x474e0ea0a3)) (.leaf 0x4315b36d41)) (.fork (.leaf 0x3d7cdde6e5)
      (.leaf 0xc2858d1fc0dc4091)))) (.fork (.fork (.fork (.fork (.leaf 0x14eea71)
      (.leaf 0x8629bdc14a099)) (.leaf 0x34b583ec15)) (.fork (.fork (.leaf 0x5c441d60d7)
      (.leaf 0xf3)) (.leaf 0x1f6cf667ae34d96367f0))) (.fork (.fork (.fork
      (.leaf 0x1714b895c42e1d70c) (.leaf 0x1f32f5d)) (.leaf 0x5c1df4af9b)) (.fork
      (.leaf 0x3d7cffa7f3) (.leaf 0x10747ae39394326ec)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xde66ed) (.leaf 0x3ac14a087)) (.leaf 0x1ca68fb)) (.fork (.fork
      (.leaf 0x3964146085) (.leaf 0x607ae0b1c9858c1d1eccc35588a85d22a8514211bdc146087))
      (.leaf 0x470a370915))) (.fork (.fork (.fork (.leaf 0x6cb3651b24d90) (.leaf 0x6c93531a70d2e))
      (.leaf 0x42cd8f6c35)) (.fork (.leaf 0x391cdca6db) (.leaf 0xc144fc23a8fb807d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2871430a16) (.leaf 0x10c572c30a014a099)) (.leaf 0x3a2d6c2b11)) (.fork
      (.fork (.leaf 0x47041c20a5) (.leaf 0xfba)) (.leaf 0x29d94389e7))) (.fork (.fork (.fork
      (.leaf 0x217f0bd) (.leaf 0x91)) (.leaf 0x42edf5af5d)) (.fork (.leaf 0x352d00a7dd)
      (.leaf 0xd81))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4232111084840)
      (.leaf 0x8eac1dd00e7fb)) (.leaf 0x30553f29ef)) (.fork (.fork (.leaf 0x3eb41d208f)
      (.leaf 0x805)) (.leaf 0x21790767af394143a6ee))) (.fork (.fork (.fork (.leaf 0x1d5eead)
      (.leaf 0xd4d4029bdc1ea091)) (.leaf 0x3da5cb6e47)) (.fork (.leaf 0x42a4e566ef)
      (.leaf 0xc3c4892010dec0a5)))) (.fork (.fork (.fork (.fork (.leaf 0x1840c1e)
      (.leaf 0x10bc5bd2de100a6f737183d412207d)) (.leaf 0x3a358e2c21)) (.fork (.leaf 0x1fc4dc669d)
      (.leaf 0x171c8dc36016c283a))) (.fork (.fork (.fork (.leaf 0x34dc11e07b) (.leaf 0x4725ed26f9))
      (.leaf 0x474e18b075)) (.fork (.leaf 0x41d500a7fb) (.leaf 0xf6861e2010dc60e106b829411e085))))))

/-- A part of `db6_7`. -/
def db6_7_9 : Bank ℕ :=
  .fork db6_7_7 db6_7_8

/-- A part of `db6_7`. -/
def db6_7_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x3d9dc8a6e3))
      (.leaf 0x474d0aa805)) (.fork (.fork (.leaf 0x35fc1ae07d) (.leaf 0x1ebec2b))
      (.leaf 0x606e17f0b1))) (.fork (.fork (.fork (.leaf 0x18f4c78) (.leaf 0x2394099))
      (.leaf 0x3e658dec29)) (.fork (.leaf 0x212ce7a69d) (.leaf 0x326d1ca85e36496ee84c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x11e28ed) (.leaf 0x7b3b964dee6e5)) (.leaf 0x1f76a77)) (.fork
      (.fork (.leaf 0x429c1aa099) (.leaf 0x7a)) (.leaf 0x303d1c07d23a594be734))) (.fork (.fork
      (.fork (.leaf 0x1f48fa2) (.leaf 0x85e3534dee091)) (.leaf 0x46d5d16e59)) (.fork
      (.leaf 0x4724e7a6f7) (.leaf 0x14eca1c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe96747) (.leaf 0x1eb88043fe03a413208f)) (.leaf 0x1f7a967)) (.fork (.fork
      (.leaf 0x3aa41e6085) (.leaf 0xc33)) (.leaf 0xd926a634e1a5c9f9))) (.fork (.fork (.fork
      (.leaf 0x1caae4f) (.leaf 0x20ee807)) (.leaf 0x41d5a96d41)) (.fork (.leaf 0x3a84e7e6db)
      (.leaf 0xc2a58e1fc8dc808f)))) (.fork (.fork (.fork (.fork (.leaf 0x14c6a5d)
      (.leaf 0x3e8df32f5d)) (.leaf 0x217eb79)) (.fork (.fork (.leaf 0x5c1c1c20d7) (.leaf 0x6ec))
      (.leaf 0xeaa72d3941a5cb13))) (.fork (.fork (.fork (.leaf 0x23a91d2) (.leaf 0x100a0a5))
      (.leaf 0x4755f72f69)) (.fork (.leaf 0x1d36845) (.leaf 0x8e4b91cdee6e5)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0xdb46d8) (.leaf 0xfa47b4bd714c080739a1bbc132087))
      (.leaf 0x1b168f1)) (.fork (.fork (.leaf 0x393c132085) (.leaf 0x4725ed27f2))
      (.leaf 0x23811b683b3da187c913))) (.fork (.fork (.fork (.leaf 0x1a9ad4b)
      (.leaf 0x19368e542f1b2484c)) (.leaf 0x42a58e2c35)) (.fork (.leaf 0x1b1a737)
      (.leaf 0xc164fd23b0fbc07b)))) (.fork (.fork (.fork (.fork (.leaf 0x13cc9e4) (.leaf 0xffa099))
      (.leaf 0x3915636b11)) (.fork (.fork (.leaf 0x46dc1ae0a5) (.leaf 0x7f3))
      (.leaf 0x326d1d47dc3aa94ee748))) (.fork (.fork (.fork (.leaf 0x21650b0) (.leaf 0x1a9a091))
      (.leaf 0x42c5f46f5d)) (.fork (.leaf 0x3504ff67dd) (.leaf 0x8eb))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x100e805) (.leaf 0x28c13207b)) (.leaf 0x64d52c6959)) (.fork (.fork
      (.leaf 0x3e8c1be08f) (.leaf 0xe45)) (.leaf 0x21790767af39414326ee))) (.fork (.fork (.fork
      (.leaf 0x1d56ea9) (.leaf 0x1b2cd3c)) (.leaf 0x3d7dca2e47)) (.fork (.leaf 0x41d4dee6ed)
      (.leaf 0xc3e48a2018df00a3)))) (.fork (.fork (.fork (.fork (.leaf 0x5bd2de16ecb74)
      (.leaf 0x8e542f16f4b7842603d414607d)) (.leaf 0x393d866c1f)) (.fork (.fork
      (.leaf 0x1ed4d4e69d) (.leaf 0x0)) (.leaf 0x1f70f687af34e16427f2))) (.fork (.fork (.fork
      (.leaf 0x34b410a07b) (.leaf 0x14a07d)) (.leaf 0x64cdf76faf)) (.fork (.leaf 0x3edd0aa7f1)
      (.leaf 0x42c614e099))))))

/-- A part of `db6_7`. -/
def db6_7_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d40e8) (.leaf 0x7af835413208f))
      (.leaf 0x64dd0ae84d)) (.fork (.fork (.leaf 0x366c1e607b) (.leaf 0xff60a3))
      (.leaf 0x64ce3ab1c9))) (.fork (.fork (.fork (.leaf 0x1a7ad37) (.leaf 0x99))
      (.leaf 0x3ebd90ac2b)) (.fork (.leaf 0x2564e7a6a7) (.leaf 0x32691c885d36416f684a)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1232913) (.leaf 0x352cffa099)) (.leaf 0x2386a63)) (.fork (.fork
      (.leaf 0x42f41d609b) (.leaf 0x69c)) (.leaf 0x32691d27db3aa14e6746))) (.fork (.fork (.fork
      (.leaf 0x1f76fb9) (.leaf 0xdee091)) (.leaf 0x41d5ecef5d)) (.fork (.leaf 0x258d0aa7b5)
      (.leaf 0xe8f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xfee7f1)
      (.leaf 0x7ae1ff01d6099)) (.leaf 0x2e2695d)) (.fork (.fork (.leaf 0x3d9c14608f) (.leaf 0xa3))
      (.leaf 0x6cb34f1a649fb))) (.fork (.fork (.fork (.leaf 0x7483a39d18e8a)
      (.leaf 0x42f5f5af9b619a5741d2091)) (.leaf 0x472db26d4d)) (.fork (.leaf 0x3da4df26e5)
      (.leaf 0xc3450c1ff0ddc099)))) (.fork (.fork (.fork (.fork (.leaf 0x2c81638b1a)
      (.leaf 0x1cb26f737783d414607d)) (.leaf 0x34e5856c17)) (.fork (.fork (.leaf 0x607c1d60e1)
      (.leaf 0x10c7)) (.leaf 0x3ee9a74b1b))) (.fork (.fork (.fork (.leaf 0x1822c10607b03981a)
      (.leaf 0x1f46f5d)) (.leaf 0x5c45f5ef9b)) (.fork (.leaf 0x3da500e7f3)
      (.leaf 0xf68489a01cdf20e106b829411e085)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xdf06f6) (.leaf 0xb82bd7d866c2b)) (.leaf 0x1d328fb)) (.fork (.fork
      (.leaf 0x3a341ae087) (.leaf 0x41dded2c3553ba964fe66f7)) (.leaf 0x2140fec7c1))) (.fork (.fork
      (.fork (.leaf 0x1b2ed91) (.leaf 0x47560eed4d)) (.leaf 0x5c1d8f6c71)) (.fork
      (.leaf 0x3944dde6db) (.leaf 0xc2058923d8db4085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x143aa19) (.leaf 0x3e65ebac29)) (.leaf 0x3a7d6eab11)) (.fork (.fork
      (.leaf 0x472c1d60a5) (.leaf 0xa77)) (.leaf 0xea872c3939a58b11))) (.fork (.fork (.fork
      (.leaf 0x23731b5) (.leaf 0x3da4146085)) (.leaf 0x46ddf36f69)) (.fork (.leaf 0x364d09a7df)
      (.leaf 0xd3b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10a284d) (.leaf 0x474e0ead4b))
      (.leaf 0x366d4e29f9)) (.fork (.fork (.leaf 0x3edc1e608f) (.leaf 0x6f8))
      (.leaf 0x2e211b67cd3a314aa72a))) (.fork (.fork (.fork (.leaf 0x1ebef5d)
      (.leaf 0x32690757553aa14ee96442a9b88d3e091)) (.leaf 0x3e95d2ee47)) (.fork
      (.leaf 0x42ece7a6ed) (.leaf 0x18dcb6052920d8e500d7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1868c32) (.leaf 0x218a099)) (.leaf 0x3d75866c29)) (.fork (.leaf 0x1fecdda69d)
      (.leaf 0x182a8e136296d6844))) (.fork (.fork (.fork (.leaf 0x350413207b) (.leaf 0x3da5cb60a5))
      (.leaf 0x5c161630a7)) (.fork (.leaf 0x43150aa7fb)
      (.leaf 0x1f34c3c6152010e546e4070835c14a085))))))

/-- A part of `db6_7`. -/
def db6_7_12 : Bank ℕ :=
  .fork db6_7_10 db6_7_11

/-- A part of `db6_7`. -/
def db6_7_13 : Bank ℕ :=
  .fork db6_7_9 db6_7_12

/-- A part of `db6_7`. -/
def db6_7_14 : Bank ℕ :=
  .fork db6_7_6 db6_7_13

/-- The clauses of the refutation of the board 6_7. -/
def db6_7 : Bank ℕ :=
  db6_7_14

end RACatalog.S4N0.RA2997
