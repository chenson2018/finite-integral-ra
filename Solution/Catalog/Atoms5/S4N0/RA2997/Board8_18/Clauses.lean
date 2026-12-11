/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_18 of $2997_{3013}$

The board of the chart 18 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_18.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_18. -/
def board8_18 : Board :=
  ⟨29,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6b088410506318, 0x7bdef7bdef5ad6b5,
        0x21041123def7bdef, 0xef7bdeb5ad6b5ad6, 0x4447bdef7bdef7bd, 0xbd6b5ad6b5ac4104,
        0x7bdef7bdef7bdef7, 0xb5ad6b584111088f, 0xef7bdef7bdef7ad6, 0xd6b04442091ef7bd,
        0xbdef7bdef5ad6b5a, 0x5ad6b43def7bdef7, 0xb5ac832106318c1b, 0x6878def2106b1ac6,
        0xc6320c6304d6b5ad, 0xbdef7ad635908422, 0x18c131ad6b5ad0f1, 0xf18d6b1ad6459083,
        0x635ad6b5a06f211e, 0x835916b1906304c, 0xad6b43def7bde321, 0x5ac8418c1318c6b5,
        0x81bdef7bc8359164, 0x8304c632116b5ad6, 0xde31ac6458c6318c, 0x908322d6b5ad0323,
        0x20c6322c6318c131, 0x35ad6b5a1ef18c63, 0x6b1ac6304c841906, 0xdef190631bde320c,
        0xbc1318c8b5ac8f7b, 0x7bdef18c6f78de37, 0x31ad6422def7bde3, 0x6f7bdef78c6307c6,
        0x1645bdef7bc6f78c, 0x8c6318c137ac6359, 0x7bdef78def7bdef7, 0x304c631ac645ac8b,
        0xef1bdef7bde37bc6, 0xdeb20d631906f7bd, 0xbdef7bc6f7bc1318, 0x5908b5adef7bde37,
        0xf78c6307c6378c63, 0x631bdef7bc6f7bde, 0xc137bc6f78c64591, 0xbdef78de37bdef78,
        0x78def20c6320d6b7, 0xf18def7bdef04c6f, 0x6322c831ac6f7bde, 0xdef7bc1f78c637bc,
        0xbdef791ef7bde37b, 0x7def7bdef78de31, 0xf23def7bc6fffff3, 0xef7bdef1bc637bde,
        0xdef78dffffe137bd, 0xbc6f18def791ef7b, 0x1bff307fff7bdef7, 0x31bdef23def7bdef,
        0x137ffef7bdef78de, 0xdef18def7bde37fe, 0xfde37bdef7bc6f23, 0x7bdef7bc6f87ffff,
        0xf7bdef791e31bc6f, 0x1fffffff8de]),
    (words [0x0, 0x1f000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x300b00, 0x0, 0x1e2000000, 0x0, 0x300580000000000, 0x0, 0x1000000000000000, 0x39, 0x0,
        0x94c000, 0x0, 0x204083000000, 0x0, 0x2201a0000000000, 0x0, 0xd000000000000000, 0x10200])⟩

/-- A part of `db8_18`. -/
def db8_18_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e) (.leaf 0xa9a504a3c69a5))
      (.leaf 0x155ca1d4c623ec8e1)) (.fork (.leaf 0x635d1f68c9) (.leaf 0x5f92b40ed4099))) (.fork
      (.fork (.fork (.leaf 0x215b0ab) (.leaf 0x8fa)) (.leaf 0x19e4b3f50e9f64c49)) (.fork
      (.leaf 0x7eddd72eaf) (.leaf 0x243ead1)))) (.fork (.fork (.fork (.fork (.leaf 0x2b915c0ade)
      (.leaf 0xc6b5ed2f5741a8e1c2d93707a6)) (.leaf 0x30917f8a9b)) (.fork (.leaf 0x266ab49)
      (.leaf 0xced59d2860fa8))) (.fork (.fork (.fork (.leaf 0x34079ff) (.leaf 0x9d7))
      (.leaf 0x98238f5370774)) (.fork (.leaf 0x5a76af752b) (.leaf 0xced55496409fe))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x110687f) (.leaf 0xa30515a899442a1c50ba835410))
      (.leaf 0x87343720f09a1)) (.fork (.leaf 0x2f669e1) (.leaf 0x1459))) (.fork (.fork (.fork
      (.leaf 0x28c345d) (.leaf 0x11067d8)) (.leaf 0x1454a073da1a4677a)) (.fork (.leaf 0x680e42b1e3)
      (.leaf 0x5042154c1f)))) (.fork (.fork (.fork (.fork (.leaf 0x6bc35d9ae8d72)
      (.leaf 0x63315a076a)) (.leaf 0x31a57b0b474ca1d40b3f)) (.fork (.leaf 0x4cb58c2bfd)
      (.leaf 0xd5a))) (.fork (.fork (.leaf 0x75ccfda7cf) (.leaf 0x90f4761eaabf2)) (.fork
      (.leaf 0x59f2ce478f) (.leaf 0x6332f5778db53d04e15ac25)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0xefe77b) (.leaf 0x2384883)) (.leaf 0x1584a314d0243c909)) (.fork
      (.leaf 0x4c353fa9b9) (.leaf 0x1eccd2256f26f0ef00af))) (.fork (.fork (.fork
      (.leaf 0x9a04cfa67933a) (.leaf 0xa9a54ae6411cf8e1c20d5ca882)) (.leaf 0x1a02b4e51621e4c6b))
      (.fork (.leaf 0x559e1bf099) (.leaf 0x261efa9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x621310187cc3c) (.leaf 0xc6b633315d7aa)) (.leaf 0xa9f54d2a54aeb)) (.fork
      (.leaf 0x75cd6a6b35) (.leaf 0x2cf9668ad0))) (.fork (.fork (.fork (.leaf 0x2ce6793)
      (.leaf 0xbfd)) (.leaf 0x19eeab33a5d6687ce)) (.fork (.leaf 0x4732371104717)
      (.leaf 0x31ad8cc85bacd53868f0))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e13689b2)
      (.leaf 0x85b27853ac9c2)) (.leaf 0xc6b63323b09e7)) (.fork (.leaf 0x3d06a27) (.leaf 0xf2477e)))
      (.fork (.fork (.fork (.leaf 0x2d4f6a3) (.leaf 0x42d9348882)) (.leaf 0x1e8abda360d1f47d8))
      (.fork (.leaf 0x70ee657317) (.leaf 0x2d21686b3e59ca3840c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d2ee95) (.leaf 0x473e385078)) (.leaf 0x8f0470a0f0bef)) (.fork (.leaf 0x5e8589ac25)
      (.leaf 0x2c81638b1a))) (.fork (.fork (.leaf 0x26568fb) (.leaf 0x1e8ec683f05af8c5a)) (.fork
      (.leaf 0x84c42120f487d) (.leaf 0x18cca09c2b58acbf259a27811e07ed))))))

/-- A part of `db8_18`. -/
def db8_18_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe2c714) (.leaf 0x19eebd5da228270ad))
      (.leaf 0x8ef)) (.fork (.leaf 0x1d5ea25) (.leaf 0x1b04c6059f23e8fb0107))) (.fork (.fork (.fork
      (.leaf 0x261f30d) (.leaf 0xa9a54ae6411c385bab953c29a5)) (.leaf 0x19eeb4451121bcc57)) (.fork
      (.leaf 0x476616f07b) (.leaf 0x2abac4d)))) (.fork (.fork (.fork (.fork (.leaf 0x1692b43)
      (.leaf 0x18d6c6662baf68c24)) (.leaf 0x8eb4732384acb)) (.fork (.leaf 0x2cfab2b)
      (.leaf 0xb48))) (.fork (.fork (.fork (.leaf 0x4c8cf9e775) (.leaf 0x2d249b9))
      (.leaf 0xc5754f9cde7a6)) (.fork (.leaf 0x75ced4f689) (.leaf 0x54d28251ce))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47823b91d88ea)
      (.leaf 0x18cca0ed04e8211d985b420d8acbf259a2b793c07a6)) (.leaf 0xb495a223889d3)) (.fork
      (.leaf 0x3856a05) (.leaf 0xf76))) (.fork (.fork (.fork (.leaf 0x2af7577) (.leaf 0x7d8))
      (.leaf 0x1c46bd03ec9ad68e6)) (.fork (.leaf 0x6c3e64330f) (.leaf 0xbe4364521c7ec)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1c64e30) (.leaf 0xc66473984aad0)) (.leaf 0x8cc45721f10e4857))
      (.fork (.leaf 0x557589ac11) (.leaf 0x1564a214c81aec8f0))) (.fork (.fork (.leaf 0x23868b5)
      (.leaf 0x364cfa7)) (.fork (.leaf 0x70d36247d7) (.leaf 0xd925e59f508dc)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1084840) (.leaf 0x18d68e142b584ab345631e4cefe76a))
      (.leaf 0x59f2cd15a096d)) (.fork (.leaf 0x50c53fe9c3) (.leaf 0x11f48f0))) (.fork (.fork (.fork
      (.leaf 0x283b41b) (.leaf 0xbda41e13727d8)) (.leaf 0x31a9848bc7)) (.fork (.leaf 0x635e1d30b7)
      (.leaf 0xabd4cda428901)))) (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0)
      (.leaf 0x47895a076a)) (.leaf 0xb33)) (.fork (.leaf 0x2386bf3) (.leaf 0x420a0f0882))) (.fork
      (.fork (.leaf 0x635cfb27a7) (.leaf 0x2439190875)) (.fork (.leaf 0x3ec9f50753)
      (.leaf 0x18d6b49318584abfd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5132891444a20)
      (.leaf 0x31ad8ccc575ed2f571ce)) (.leaf 0x70d3854a07)) (.fork (.leaf 0x239aad1)
      (.leaf 0x5a4ad111c3))) (.fork (.fork (.fork (.leaf 0x319b8c7) (.leaf 0xbe4da9ea5721e))
      (.leaf 0x1ab4cf3)) (.fork (.leaf 0x62de85f41d)
      (.leaf 0x4c821bd0846bc315d7fa8f0473a2d4f9c774)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ed2f67) (.leaf 0x152b90a43c944e9b9)) (.leaf 0xbc6504a158c25)) (.fork
      (.leaf 0x5a4db06d3d) (.leaf 0x33b68dd))) (.fork (.fork (.leaf 0x59fd1ce8b5)
      (.leaf 0x133e99a4caa6413169864c0a1040a3)) (.fork (.leaf 0xa9e506a3ac8c5)
      (.leaf 0x43f121e8b5))))))

/-- A part of `db8_18`. -/
def db8_18_2 : Bank ℕ :=
  .fork db8_18_0 db8_18_1

/-- A part of `db8_18`. -/
def db8_18_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0)
      (.leaf 0xcf7635ad276888e742b584a9e045a9e4cefe76a)) (.leaf 0x1564a214c81aec8eb)) (.fork
      (.leaf 0x67e51f68d3) (.leaf 0x30913c00cb))) (.fork (.fork (.fork (.leaf 0x23db1e7)
      (.leaf 0x8792b193c2882)) (.leaf 0x19eeb4451121bcc51)) (.fork (.leaf 0x2a7af77)
      (.leaf 0x3ae6b35)))) (.fork (.fork (.fork (.fork (.leaf 0x59a2cc9660b2e)
      (.leaf 0x31ad7b4bd5c70e104c25)) (.leaf 0x1ec4ab9)) (.fork (.leaf 0x50ed656ae5)
      (.leaf 0x27813ac9b8))) (.fork (.fork (.fork (.leaf 0x2106775) (.leaf 0xae4))
      (.leaf 0xa95396d3ac792)) (.fork (.leaf 0x635eae353f)
      (.leaf 0x4caa64130e8ecc7161090824f0a70d348774))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11a68cd) (.leaf 0x50e683b1d985b270d1047a6)) (.leaf 0x4caa6409b5)) (.fork
      (.leaf 0x36269f9) (.leaf 0x133f))) (.fork (.fork (.fork (.leaf 0x2acb561)
      (.leaf 0x43a216e7d8)) (.leaf 0xb4e34f5168792)) (.fork (.leaf 0x6836683305)
      (.leaf 0xd015a721e4c6b)))) (.fork (.fork (.fork (.fork (.leaf 0x1b06d7f)
      (.leaf 0x635ef6b78dab8504e3870b6856b0957f8793)) (.leaf 0x1e48efc733)) (.fork
      (.leaf 0x289ac61) (.leaf 0xab35112644d78))) (.fork (.fork (.leaf 0x42dd192883)
      (.leaf 0x145ea0c3da5a489be)) (.fork (.leaf 0x1c32d884379af07cb)
      (.leaf 0xc6b6332d4f41385bacd13c08f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xf9e7c9) (.leaf 0xc6b633315d41c)) (.leaf 0x3ec1f38ed471f)) (.fork (.leaf 0x26429b9)
      (.leaf 0x8cd))) (.fork (.fork (.fork (.leaf 0x282740f) (.leaf 0x5ed1372883))
      (.leaf 0x28993c0983)) (.fork (.leaf 0x5eae1bf0ad) (.leaf 0x23848b1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x18c2c5b) (.leaf 0x31ad8cc)) (.leaf 0x18cabd45a1a640b2f)) (.fork
      (.leaf 0x2106bfd) (.leaf 0x31818acbf2))) (.fork (.fork (.leaf 0x5a9cfda793)
      (.leaf 0x33fd576757ad114447de)) (.fork (.leaf 0x5952c8158c72b) (.leaf 0x2d4e8c8))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x13cc9e4) (.leaf 0x635ab0b4448e1b1817fa7ed))
      (.leaf 0x1b1ad8847b1f509f9)) (.fork (.leaf 0x43a567eac7) (.leaf 0xcf259fa874fb2))) (.fork
      (.fork (.fork (.leaf 0x2f6b7af) (.leaf 0x470a15b078)) (.leaf 0x11a486b)) (.fork
      (.leaf 0x712667b319) (.leaf 0x1d68bd535e11e07ce)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d72eb5) (.leaf 0x6332d27534)) (.leaf 0xbc55042154c1f)) (.fork (.leaf 0x70cd8aec4d)
      (.leaf 0x31818b8c5a))) (.fork (.fork (.leaf 0x28868f1) (.leaf 0x1e90c693f0dafcc5c)) (.fork
      (.leaf 0x54a23848b1) (.leaf 0x31ad8cca09c2dd3868f0))))))

/-- A part of `db8_18`. -/
def db8_18_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea4750) (.leaf 0x1e83)) (.leaf 0x8f9))
      (.fork (.leaf 0x42b53c29a5) (.leaf 0xd9662d9f4a9fc))) (.fork (.fork (.fork (.leaf 0x264731f)
      (.leaf 0x12154dca208fb076a)) (.leaf 0x19f8b49513a1d0c61)) (.fork (.leaf 0x4c8e1bf085)
      (.leaf 0x2d12d79)))) (.fork (.fork (.fork (.fork (.leaf 0x2fc97dcbec)
      (.leaf 0xc6b5ed683b3238ecc70e16cd82)) (.leaf 0x8ec473a388ad1)) (.fork (.leaf 0x2f52b35)
      (.leaf 0x23848b4))) (.fork (.fork (.fork (.leaf 0x285e77f) (.leaf 0xb3e))
      (.leaf 0x19eaab13a556607ca)) (.fork (.leaf 0x7a2f1c38d7) (.leaf 0x67e33dd1e2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x12dc96c) (.leaf 0x13849b8)) (.leaf 0xbd95ea23989dd))
      (.fork (.leaf 0x3ac2a23) (.leaf 0x22c10fc874))) (.fork (.fork (.fork (.leaf 0x2d2768d)
      (.leaf 0x5f2121c7ec)) (.leaf 0x1d68bd535e51e07ce)) (.fork (.leaf 0x6c6e65b30f)
      (.leaf 0x5071ece9c2)))) (.fork (.fork (.fork (.fork (.leaf 0x1cc8e62)
      (.leaf 0xc6bda4eae3534)) (.leaf 0x2b9158ca99)) (.fork (.leaf 0x2ce6c43)
      (.leaf 0x23991c48e0))) (.fork (.fork (.leaf 0x26068d3) (.leaf 0x1c50c613ebd898a08)) (.fork
      (.leaf 0x2709370843) (.leaf 0x2ce6c255f9ab9558c8b5)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x10e8872) (.leaf 0x31acd82612acfd1f47d8)) (.leaf 0x3609af0981)) (.fork
      (.leaf 0x289a9c3) (.leaf 0xeb5))) (.fork (.fork (.fork (.leaf 0x2877439)
      (.leaf 0xa9a470d370882)) (.leaf 0x87942b1a0e882)) (.fork (.leaf 0x5e363c71cf)
      (.leaf 0xc725f0ad4133a)))) (.fork (.fork (.fork (.fork (.leaf 0x1a4ad23) (.leaf 0x18af))
      (.leaf 0x18d6bda5a4a658b39)) (.fork (.leaf 0x48558d6bf3) (.leaf 0x1c4ec603ec9f60a06))) (.fork
      (.fork (.leaf 0x365a7ed) (.leaf 0x1d70e1f)) (.fork (.leaf 0x98c4c3a108771)
      (.leaf 0x1df8ee876a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1548aa2)
      (.leaf 0x18d6bda5eae8351c385b26e0f4c774)) (.leaf 0x232116884d)) (.fork (.leaf 0x487d6a6ad1)
      (.leaf 0x59f2ce4792))) (.fork (.fork (.fork (.leaf 0x31af8d3) (.leaf 0x470a15a9b8))
      (.leaf 0x84c38a558c9a4)) (.fork (.leaf 0x6c4688b431) (.leaf 0x1f60f9c76a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1f84fc0) (.leaf 0x18c7)) (.leaf 0x19dab3a50c1f50c3f)) (.fork
      (.leaf 0x67bdaf2d5b) (.leaf 0x341a90f))) (.fork (.fork (.leaf 0x62bd1a68c9)
      (.leaf 0x16a4b4d5a42d0d67cb3954a23840c1)) (.fork (.leaf 0x8db) (.leaf 0x55ea66d214))))))

/-- A part of `db8_18`. -/
def db8_18_5 : Bank ℕ :=
  .fork db8_18_3 db8_18_4

/-- A part of `db8_18`. -/
def db8_18_6 : Bank ℕ :=
  .fork db8_18_2 db8_18_5

/-- A part of `db8_18`. -/
def db8_18_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x62baa7c7a6))
      (.leaf 0x8e5)) (.fork (.leaf 0x67951ce8d3) (.leaf 0x3d99c88d2256f26f0ef00ad))) (.fork (.fork
      (.fork (.leaf 0x238b1c3) (.leaf 0x19f9)) (.leaf 0x19e4b3f50e9f64c4d)) (.fork
      (.leaf 0x4c65f66f63) (.leaf 0x388eb2b)))) (.fork (.fork (.fork (.fork (.leaf 0x15d4ae8)
      (.leaf 0xc6b5eae6831cf8e1c2d93727a6)) (.leaf 0x1a78aa5)) (.fork (.leaf 0x2836ae5)
      (.leaf 0x1848bfc))) (.fork (.fork (.fork (.leaf 0x3d23e8f) (.leaf 0xbf3)) (.leaf 0xe47))
      (.fork (.leaf 0x5eaeacf535) (.leaf 0x288b32d9954c8261f082568a7f116a882))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x11748b8) (.leaf 0xa2a5039ed077a)) (.leaf 0x874437a0f49a5))
      (.fork (.leaf 0x36129fb) (.leaf 0x144c9e0))) (.fork (.fork (.fork (.leaf 0x2aa754d)
      (.leaf 0x8ec42b60f67d8)) (.leaf 0x1454a073da1a4a77a)) (.fork (.leaf 0x67b6643305)
      (.leaf 0xd015a721e4c65)))) (.fork (.fork (.fork (.fork (.leaf 0x6c13601afcd7c)
      (.leaf 0x11c5612ab9558c76b)) (.leaf 0x31c97c2b504ce9d64b53)) (.fork (.leaf 0x2822c25)
      (.leaf 0x2ca9640ac6))) (.fork (.fork (.leaf 0x20f2883) (.leaf 0x145ea0c3d9da489be)) (.fork
      (.leaf 0xc6162e216c7a3) (.leaf 0x5eaa8270ad6302fcd3c08fb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e98f447a0) (.leaf 0x635b1991c285bacd138676a)) (.leaf 0x90d)) (.fork
      (.leaf 0x4c5d40e9b9) (.leaf 0x121c8c8))) (.fork (.fork (.fork (.leaf 0x268333d)
      (.leaf 0x17b4a9a54ad3727d8)) (.leaf 0x1a0cb53518a1f8c71)) (.fork (.leaf 0x56161fb099)
      (.leaf 0x2abafb3)))) (.fork (.fork (.fork (.fork (.leaf 0x62b31518a4c50)
      (.leaf 0x31ad7b5bd5c70e16cc57)) (.leaf 0x18b8bcb59d261cb1d)) (.fork (.leaf 0x7a556a6b3f)
      (.leaf 0x11908b4))) (.fork (.fork (.fork (.leaf 0x5a24f9e793) (.leaf 0x0))
      (.leaf 0x19f8ab83a8567c7d8)) (.fork (.leaf 0x50427f9348721) (.leaf 0x6832d4d0fc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x27593a49d0) (.leaf 0x43f216c9a4))
      (.leaf 0xcfc67ba3c49f1)) (.fork (.leaf 0x2156ac7) (.leaf 0x16a5))) (.fork (.fork (.fork
      (.leaf 0x2f577a7) (.leaf 0x23850b6)) (.leaf 0x1fb6be4364d21c7ec)) (.fork (.leaf 0x70ee657319)
      (.leaf 0x1d61)))) (.fork (.fork (.fork (.fork (.leaf 0x1d42e9f) (.leaf 0xc665a4eae144f))
      (.leaf 0x4c0a104bf7)) (.fork (.leaf 0x5ed58c2c25) (.leaf 0x2cf9674b38))) (.fork (.fork
      (.leaf 0x285e8dd) (.leaf 0x1e94c6b3f05b04c60)) (.fork (.leaf 0x84c42120f487f)
      (.leaf 0x7a533f18d6bd5470daf29e0))))))

/-- A part of `db8_18`. -/
def db8_18_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe54728) (.leaf 0x3d157b46c136011f47d8))
      (.leaf 0x1570a274cb1b048f5)) (.fork (.leaf 0x20f29a5) (.leaf 0xe4a))) (.fork (.fork (.fork
      (.leaf 0x9914c8263d31c) (.leaf 0x2f69534a95c8513727d8)) (.leaf 0x19f8b49513a1d0c5d)) (.fork
      (.leaf 0x4c861bb083) (.leaf 0x2ae2c61)))) (.fork (.fork (.fork (.fork (.leaf 0x178cbc4)
      (.leaf 0xc6b633315d7b4)) (.leaf 0x8eb4732384acd)) (.fork (.leaf 0x2d22b3f) (.leaf 0xb45)))
      (.fork (.fork (.fork (.leaf 0x4d04fda775) (.leaf 0x1320)) (.leaf 0x19daaa93a0d6409fe)) (.fork
      (.leaf 0x67bef5778d) (.leaf 0x18d6bd95a4a3b30e96bcacd53868f0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x12008fe) (.leaf 0x31ad8ccc575eae39c9e0)) (.leaf 0xbd95ea23989db)) (.fork
      (.leaf 0x386aa09) (.leaf 0x22b90f8872))) (.fork (.fork (.fork (.leaf 0x2d13685)
      (.leaf 0x1b19)) (.leaf 0x1d68bd535d51e07ce)) (.fork (.leaf 0x6c4e65730f)
      (.leaf 0xcfe55d14407dc)))) (.fork (.fork (.fork (.fork (.leaf 0x3929c8ce44)
      (.leaf 0xcfc5a4a89d0e8)) (.leaf 0x4eb2709348977)) (.fork (.leaf 0x55c58c2c11)
      (.leaf 0x62ba8390b6))) (.fork (.fork (.leaf 0x23c28d3) (.leaf 0x1c50c613eb5898a08)) (.fork
      (.leaf 0x3bf1dd0ed4717) (.leaf 0x155ca1d4c623ec8e6)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x10ac854) (.leaf 0x31991c48e1309566a793)) (.leaf 0x63031597e4977)) (.fork
      (.leaf 0x50ed4129c3) (.leaf 0xeb8))) (.fork (.fork (.fork (.leaf 0x286342d)
      (.leaf 0x996c1e51047d8)) (.leaf 0x1d5ccf3)) (.fork (.leaf 0x59d63db1c5)
      (.leaf 0xac24d0243c90b)))) (.fork (.fork (.fork (.fork (.leaf 0x1a20d0e) (.leaf 0x11d7))
      (.leaf 0x31917a6b424c79d2cb35)) (.fork (.leaf 0x47b5886bf3) (.leaf 0x1f64fa8))) (.fork (.fork
      (.leaf 0x36327d9) (.leaf 0x16a4ab9)) (.fork (.leaf 0x98c4c3a10876f)
      (.leaf 0x19f8b49513a1d0c60))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x144ea23)
      (.leaf 0x42da1069e1)) (.leaf 0x3d31e48ee872b)) (.fork (.leaf 0x47b5642ad1) (.leaf 0xd3c)))
      (.fork (.fork (.fork (.leaf 0x319b8cb) (.leaf 0x99dc70a15a9b8)) (.leaf 0x1eece1f)) (.fork
      (.leaf 0x633688b41d) (.leaf 0x635ad25320874c37a15ad7862baff56728f045aa208fb27ce)))) (.fork
      (.fork (.fork (.fork (.leaf 0x7d93ec1f5cfac) (.leaf 0x3198bfd)) (.leaf 0xc57507216cc2b))
      (.fork (.leaf 0x2f16d5b) (.leaf 0x33de8f1))) (.fork (.fork (.leaf 0x5a4d1f68b5)
      (.leaf 0x1460a2b5132885438a17506a8200ad)) (.fork (.leaf 0x1552a184c3a3d88d7)
      (.leaf 0x680ad390f2))))))

/-- A part of `db8_18`. -/
def db8_18_9 : Bank ℕ :=
  .fork db8_18_7 db8_18_8

/-- A part of `db8_18`. -/
def db8_18_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc0fc)
      (.leaf 0x33dd8d6b44475a3850b7841a70d10476a)) (.leaf 0x1564a214c81aec8ed)) (.fork
      (.leaf 0x70ad1d68e7) (.leaf 0x1af0c5659a23c0f9c0fd))) (.fork (.fork (.fork (.leaf 0x261f309)
      (.leaf 0x2a572148792b19372882)) (.leaf 0x19eeb4451121bcc53)) (.fork (.leaf 0x5575f66f77)
      (.leaf 0x3d2ab3f)))) (.fork (.fork (.fork (.fork (.leaf 0x166ab31)
      (.leaf 0xc665eaa88b322879315d5ca77f)) (.leaf 0x85b42b2108ac3)) (.fork (.leaf 0x513d67eae5)
      (.leaf 0x50c23d8fa9))) (.fork (.fork (.fork (.leaf 0x4764f4e76b) (.leaf 0x42b1372882))
      (.leaf 0xbc654d1cca9e0)) (.fork (.leaf 0x7a56b0b571)
      (.leaf 0x18d6bd95a4a88b1d9874b5e566a8f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x46e23691b08d6) (.leaf 0x50763b30b64e1a208f4c77e)) (.leaf 0x51328849bf)) (.fork
      (.leaf 0x36269ff) (.leaf 0x1097))) (.fork (.fork (.fork (.leaf 0x2acf565) (.leaf 0x216e7d8))
      (.leaf 0x1b24bcb3ea1ac28dc)) (.fork (.leaf 0x6c2663f30f) (.leaf 0xd065a9a1f8c71)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1c3ce1c) (.leaf 0x635d8c2883)) (.leaf 0x8cc45721f10e4855))
      (.fork (.leaf 0x2a52c11) (.leaf 0xeb96331af0c56))) (.fork (.fork (.leaf 0x43a51f6883)
      (.leaf 0x1b2cc5b3e8d8809fc)) (.fork (.leaf 0x1c3ad8c4399b007d3)
      (.leaf 0x1690b4359f2ce51c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3ec1f58fa87d2) (.leaf 0x31ad8cca0d470a10476a)) (.leaf 0x23e91e0841)) (.fork
      (.leaf 0x504d3c29c3) (.leaf 0x11e1))) (.fork (.fork (.fork (.leaf 0x283b417)
      (.leaf 0x5ed2a6952a990470d5ca882)) (.leaf 0x1690aa5)) (.fork (.leaf 0x5ed61d30ad)
      (.leaf 0x506a3ac8c5)))) (.fork (.fork (.fork (.fork (.leaf 0x63531a18ccc64)
      (.leaf 0x23888c8)) (.leaf 0x18cabd45a1a640b31)) (.fork (.leaf 0x21bac57) (.leaf 0x282477e)))
      (.fork (.fork (.leaf 0x31827a7) (.leaf 0x1fb0f4c753)) (.fork (.leaf 0x3131884735)
      (.leaf 0x18ccbd55a22644b34))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4ff27f13f49f8)
      (.leaf 0x635af68c6b630aff55ca77f)) (.leaf 0x1b1ad8847b1f509fb)) (.fork (.leaf 0x43f56a6ac7)
      (.leaf 0x15c8ad0))) (.fork (.fork (.fork (.leaf 0x2f937c3) (.leaf 0xc604c866327ed))
      (.leaf 0x1820bd1)) (.fork (.leaf 0x5eae88b413) (.leaf 0xc6b5a4a1e4c615feacf91f677f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ea8f52) (.leaf 0x995cc3e3850e6841270cfb0774))
      (.leaf 0xbc55042154c21)) (.fork (.leaf 0x7a2d8d6c61) (.leaf 0x4d0267933a))) (.fork (.fork
      (.leaf 0x28c290f) (.leaf 0x1fb6c703f2d8d4a26)) (.fork (.leaf 0xa9a504a39c8bb)
      (.leaf 0x5042154c24))))))

/-- A part of `db8_18`. -/
def db8_18_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1df8ef4778)
      (.leaf 0x635af6957099643c916a7d8)) (.leaf 0x157aa2c4cda4288ff)) (.fork (.leaf 0x23869d7)
      (.leaf 0xe276301f5ea06))) (.fork (.fork (.fork (.leaf 0x265b327)
      (.leaf 0x17b4b435a12d05566a9a4c8239cd78)) (.leaf 0x1a02b4e51621e4c67)) (.fork
      (.leaf 0x4d061fb085) (.leaf 0x33ded79)))) (.fork (.fork (.fork (.fork (.leaf 0x3091840c1e)
      (.leaf 0xc6b633315d323)) (.leaf 0x506a820ae1)) (.fork (.leaf 0x711d692b2b)
      (.leaf 0x3875b188733600fb07d6))) (.fork (.fork (.fork (.leaf 0x5114f9e77f) (.leaf 0x1082))
      (.leaf 0x19e8ab03a5d65c7c8)) (.fork (.leaf 0x7a2f4079f9)
      (.leaf 0x18d68ecc37a0f4d7959aa70d1e077f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1304980) (.leaf 0x85b27853729a5)) (.leaf 0xbda5eaa39c9e1)) (.fork (.leaf 0x3d06a21)
      (.leaf 0x98c4c3a108774))) (.fork (.fork (.fork (.leaf 0x2d27691) (.leaf 0xbdada4a15ac25))
      (.leaf 0x1e8abda35fd1f47d8)) (.fork (.leaf 0x6c9e67b30f) (.leaf 0xc703f2d8d4a26)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1d04e80) (.leaf 0x635ed26d82612acf934a7d8))
      (.leaf 0x8f0470a0f0bed)) (.fork (.leaf 0x2d0ec57) (.leaf 0x2439214908))) (.fork (.fork
      (.leaf 0x262e8e7) (.leaf 0x1d72c663eddaf0c56)) (.fork (.leaf 0x2b915a084d)
      (.leaf 0x14138e142b60f0b34572ab193c08f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x22090fc87c) (.leaf 0xc6b633283b1c2)) (.leaf 0x87343720f099f)) (.fork
      (.leaf 0x5e5d3fe9e1) (.leaf 0xeae))) (.fork (.fork (.fork (.leaf 0x28af453)
      (.leaf 0x2f687d8)) (.leaf 0x90a4739a2276a)) (.fork (.leaf 0x630e3ef1d9) (.leaf 0x2104bf7))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ac2d5f) (.leaf 0x635ef617aeb475a3265ab3f))
      (.leaf 0xb3d)) (.fork (.leaf 0x4c6589abfd) (.leaf 0x559566a7cf))) (.fork (.fork
      (.leaf 0x38927ed) (.leaf 0x87e42d9e969a4)) (.fork (.leaf 0x50e285c77b)
      (.leaf 0x635b198c2559a2b1d1e0882))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b19584ac0)
      (.leaf 0x635af697ab8e1c20984a77f)) (.leaf 0x4f0275937096f)) (.fork (.leaf 0x2642b35)
      (.leaf 0x5a4ad111c4))) (.fork (.fork (.fork (.leaf 0x33d79e9) (.leaf 0x11c2))
      (.leaf 0x8f138cd5a076a)) (.fork (.leaf 0x5a26acf52b) (.leaf 0x43a21bd07a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x20f7079) (.leaf 0x18cb)) (.leaf 0x19dab3a50c1f50c43)) (.fork
      (.leaf 0x5165d5ee4b) (.leaf 0x21faac7))) (.fork (.fork (.leaf 0x630d1ce8c9)
      (.leaf 0x563269110408f)) (.fork (.leaf 0x2a9d42c98547a1ac08dd) (.leaf 0x478a38707a))))))

/-- A part of `db8_18`. -/
def db8_18_12 : Bank ℕ :=
  .fork db8_18_10 db8_18_11

/-- A part of `db8_18`. -/
def db8_18_13 : Bank ℕ :=
  .fork db8_18_9 db8_18_12

/-- A part of `db8_18`. -/
def db8_18_14 : Bank ℕ :=
  .fork db8_18_6 db8_18_13

/-- A part of `db8_18`. -/
def db8_18_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x84c42120f4882))
      (.leaf 0x155ca1d4c623ec8e3)) (.fork (.leaf 0x676d1ba8d3) (.leaf 0x5f92b40ed409b))) (.fork
      (.fork (.fork (.leaf 0x21bf0dd) (.leaf 0x132b)) (.leaf 0xc4b)) (.fork (.leaf 0x4c3df52f63)
      (.leaf 0x364ab21)))) (.fork (.fork (.fork (.fork (.leaf 0x15caadf)
      (.leaf 0x14109a0c2d98489b9)) (.leaf 0x1a78aa3)) (.fork (.leaf 0x2822ae5)
      (.leaf 0xaa950c261d1ec))) (.fork (.fork (.fork (.leaf 0x38a3c4f) (.leaf 0xad1))
      (.leaf 0xe45)) (.fork (.leaf 0x5a9eb0b52b) (.leaf 0x3635b108f63ea13fc9fc))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x22d11608ae) (.leaf 0x144ca21506a831410a063d995bc77f))
      (.leaf 0x874437a0f49a1)) (.fork (.leaf 0x36129f9) (.leaf 0x1fb7))) (.fork (.fork (.fork
      (.leaf 0x28c345f) (.leaf 0x20f27d8)) (.leaf 0xa2c5049a4677e)) (.fork (.leaf 0x6796633305)
      (.leaf 0x5042154c21)))) (.fork (.fork (.fork (.fork (.leaf 0x1af2d77)
      (.leaf 0xa09c85639d0f3568269510476b)) (.leaf 0x18d6bda5a4a658b3f)) (.fork
      (.leaf 0x4cdd8d6bfd) (.leaf 0x178b))) (.fork (.fork (.leaf 0x7a54fda7d9)
      (.leaf 0x145ca0b3d9da449bc)) (.fork (.leaf 0xc6162e216c7a1) (.leaf 0xbda5eaa39c9e0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e48f1c78c)
      (.leaf 0x31ad0f2630b0957fa8b5)) (.leaf 0x1584a314d0243c90b)) (.fork (.leaf 0x4c3d3fe9b9)
      (.leaf 0x1b04d78))) (.fork (.fork (.fork (.leaf 0x268333b) (.leaf 0x2f69534a95a6e51047d8))
      (.leaf 0x1a0cb53518a1f8c6f)) (.fork (.leaf 0x55c61d3099) (.leaf 0x2632fb3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x6263129890c46) (.leaf 0x4caa6409b8)) (.leaf 0x18b8bcb59d261cb1b))
      (.fork (.leaf 0x7a2d692b3f) (.leaf 0x132a9904c5a619082))) (.fork (.fork (.fork
      (.leaf 0x2cfa793) (.leaf 0xc25)) (.leaf 0x19f8ab83a7d67c7d8)) (.fork (.leaf 0x50427f934871f)
      (.leaf 0x11d685bc2b158ca27))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x270937c9bc)
      (.leaf 0x87343720f09a4)) (.leaf 0xcfc67ba3c49ef)) (.fork (.leaf 0x2106ac7) (.leaf 0xb52)))
      (.fork (.fork (.fork (.leaf 0x2f577a5) (.leaf 0x470a16cc25)) (.leaf 0x1fb6be4364521c7ec))
      (.fork (.leaf 0x70d6657319) (.leaf 0x2d21686b3e59ca3840c3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d40e9e) (.leaf 0x18ccb49d5c289f079)) (.leaf 0x8f147120f4bef)) (.fork
      (.leaf 0x5ead8aec25) (.leaf 0x2cd1660b2e))) (.fork (.fork (.leaf 0x28368c9)
      (.leaf 0x1e90c693f05afcc5c)) (.fork (.leaf 0x84b420a0f087f) (.leaf 0xf4a6359b04c60))))))

/-- A part of `db8_18`. -/
def db8_18_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4071e) (.leaf 0x157ba95c3c9444a20))
      (.leaf 0x1566a224c89af08f1)) (.fork (.leaf 0x1f529fd) (.leaf 0x1b04c6059f23e8fb0109))) (.fork
      (.fork (.fork (.leaf 0x2633317) (.leaf 0x2a6952b90a2b19372882)) (.leaf 0x19f8b49513a1d0c5b))
      (.fork (.leaf 0x48561e707b) (.leaf 0x2acec57)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1692b45) (.leaf 0x31ad6898e1b0957fa883)) (.leaf 0x8ec473a388acb)) (.fork
      (.leaf 0x2d0eb35) (.leaf 0xb43))) (.fork (.fork (.fork (.leaf 0x4cb4fb2775) (.leaf 0x9b9))
      (.leaf 0x19daaa93a056409fe)) (.fork (.leaf 0x7a2ed3b693) (.leaf 0x28389c2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47d23e11ec8f4) (.leaf 0x635b1998aea09b1596689e0))
      (.leaf 0xb495a223889d7)) (.fork (.leaf 0x3856a09) (.leaf 0x153d))) (.fork (.fork (.fork
      (.leaf 0x2d13683) (.leaf 0x1b13)) (.leaf 0x1d68bd535cd1e07ce)) (.fork (.leaf 0x6c6665730d)
      (.leaf 0xbe4364d21c7ec)))) (.fork (.fork (.fork (.fork (.leaf 0x1c78e3a)
      (.leaf 0xc6bc1e1848ae5)) (.leaf 0x8ce45821f90e8857)) (.fork (.leaf 0x559d8aec11)
      (.leaf 0xd7962bb09566a8f0))) (.fork (.fork (.leaf 0x23ae8c9) (.leaf 0x1c4ec603eb5894a06))
      (.fork (.leaf 0x3bf1dd0ed4715) (.leaf 0x2cfac255f9ab9558c8b5)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x109884a) (.leaf 0x18d6c66507638476a)) (.leaf 0x59f2cd15a096f))
      (.fork (.leaf 0x50e540e9c3) (.leaf 0xfd87a6))) (.fork (.fork (.fork (.leaf 0x286342b)
      (.leaf 0x5ed13727d8)) (.leaf 0x1d5ccf1)) (.fork (.leaf 0x63861e70b7)
      (.leaf 0xac24d0243c909)))) (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04) (.leaf 0x8c8))
      (.leaf 0x318d7a4b414c71d28b35)) (.fork (.leaf 0x473d84abf3) (.leaf 0x38a18c27d93ec1898a08)))
      (.fork (.fork (.leaf 0x36267d9) (.leaf 0x16a4ab7)) (.fork (.leaf 0x98b4c3210476f)
      (.leaf 0x33f17b5b49504e15ac60))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x144ea21)
      (.leaf 0xb535612899442a1c50ba835410982c87a16cc24)) (.leaf 0x3d31e48ee8729)) (.fork
      (.leaf 0x23aead1) (.leaf 0x2fc95a076a))) (.fork (.fork (.fork (.leaf 0x319b8c9)
      (.leaf 0x133b990cc3e3850ad)) (.leaf 0x1eece1d)) (.fork (.leaf 0x630687341d)
      (.leaf 0xd84cc8a64130f)))) (.fork (.fork (.fork (.fork (.leaf 0x7d43e99f48fa2)
      (.leaf 0xf455ed11f47d8)) (.leaf 0xc57507216cc29)) (.fork (.leaf 0x2d36d3d)
      (.leaf 0x33ca8e7))) (.fork (.fork (.leaf 0x5a251e28b5)
      (.leaf 0x133e99a4caa6413169864c0a1040a5)) (.fork (.leaf 0xa9f50723b08c9)
      (.leaf 0x1d69cf7da261e4c57))))))

/-- A part of `db8_18`. -/
def db8_18_17 : Bank ℕ :=
  .fork db8_18_15 db8_18_16

/-- A part of `db8_18`. -/
def db8_18_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x2f6b78db49504e15ac25))
      (.leaf 0x1566a224c89af08eb)) (.fork (.leaf 0x683521e8d3) (.leaf 0x30913c00cd))) (.fork (.fork
      (.fork (.leaf 0x23db1e9) (.leaf 0xa95b0951067d8)) (.leaf 0x19ecb43510a1b8c53)) (.fork
      (.leaf 0x554df52f77) (.leaf 0x3d16b3f)))) (.fork (.fork (.fork (.fork (.leaf 0x166ab2f)
      (.leaf 0x18d6c6662baf697ab)) (.leaf 0x85b42b2108ac1)) (.fork (.leaf 0x511566aae5)
      (.leaf 0x54faa6952a))) (.fork (.fork (.fork (.leaf 0x4714f2676b) (.leaf 0x1079))
      (.leaf 0xbc654d1cc69e0)) (.fork (.leaf 0x75ceb0b567)
      (.leaf 0x511665b32a9914c823b31c5874c2095a29e14e1a2d51047d9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x11a68cf) (.leaf 0x50be83b1d985b270d1047a6)) (.leaf 0x51328849bd)) (.fork
      (.leaf 0x36269fb) (.leaf 0xc10))) (.fork (.fork (.fork (.leaf 0x2acb563)
      (.leaf 0x42de0f67d8)) (.leaf 0x1b24bcb3ea1abe8dc)) (.fork (.leaf 0x6c2663b30f)
      (.leaf 0xd065a9a1f8c6f)))) (.fork (.fork (.fork (.fork (.leaf 0x1b24d90)
      (.leaf 0x31aefc16bf35f18b8c5a)) (.leaf 0x1e48efc735)) (.fork (.leaf 0x28aec6b)
      (.leaf 0xa2235e18aebfd))) (.fork (.fork (.leaf 0x437d1e2883) (.leaf 0xa315071ed29c2)) (.fork
      (.leaf 0x70ab6107cd) (.leaf 0x2f55413856afcd3c08fb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xf9e7cb) (.leaf 0x635b19941a8e141e566a76a)) (.leaf 0x3ec1f38ed4721)) (.fork
      (.leaf 0x4cdd44e9b9) (.leaf 0x8cf))) (.fork (.fork (.fork (.leaf 0x2827411)
      (.leaf 0x1566a9a4c82387083572a78534a793)) (.leaf 0x1690aa3)) (.fork (.leaf 0x5ed61cf0ab)
      (.leaf 0x506a3ac8c3)))) (.fork (.fork (.fork (.fork (.leaf 0x18c2c5d) (.leaf 0x23ac8c8))
      (.leaf 0x18ccbd55a22644b2f)) (.fork (.leaf 0x212ec11) (.leaf 0x18489e0))) (.fork (.fork
      (.leaf 0x316e7a7) (.leaf 0x1fb0f4c751)) (.fork (.leaf 0x3131884733)
      (.leaf 0xcf755996687ce))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13e09ee)
      (.leaf 0x19eeab351155ca77f)) (.leaf 0x1b18d8747a9f4c9fb)) (.fork (.leaf 0x43cd692ac7)
      (.leaf 0xa1d47d91ce8b5))) (.fork (.fork (.fork (.leaf 0x2f6b7b1) (.leaf 0x152b90a43c93c0774))
      (.leaf 0x1820bcf)) (.fork (.leaf 0x75ce683323) (.leaf 0x43ca158882)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1e94f48) (.leaf 0x2428c24)) (.leaf 0xbc6504a158c1f)) (.fork
      (.leaf 0x75a58d6c57) (.leaf 0x31a98ccc64))) (.fork (.fork (.leaf 0x289a8fb)
      (.leaf 0x1e94c6b3f0db04c60)) (.fork (.leaf 0xa9a504a39c8b9)
      (.leaf 0x635b1994128e130956688f0))))))

/-- A part of `db8_18`. -/
def db8_18_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dd0ee076e) (.leaf 0xd81))
      (.leaf 0x1570a274cb1b048fb)) (.fork (.leaf 0x43cd44e9a5) (.leaf 0xe276301f5aa06))) (.fork
      (.fork (.fork (.leaf 0x2647321) (.leaf 0x5ed2a6952b90aafcd10476b))
      (.leaf 0x1a02b4e51621e4c65)) (.fork (.leaf 0x4cb61d3085) (.leaf 0x2d26d83)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2ff17f0bf6) (.leaf 0x17b58e1c2d9b06bfc)) (.leaf 0x506a820adf)) (.fork
      (.leaf 0x6c95692b21) (.leaf 0x470a0f0bf2))) (.fork (.fork (.fork (.leaf 0x287277f)
      (.leaf 0x883)) (.leaf 0x19eeab33a556687ce)) (.fork (.leaf 0x75a74079ef)
      (.leaf 0x5e328250ac))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x12f0976)
      (.leaf 0x42da159084)) (.leaf 0xbda5eaa39c9dd)) (.fork (.leaf 0x3ac2a27)
      (.leaf 0xab8513a658d82))) (.fork (.fork (.fork (.leaf 0x2d2768f) (.leaf 0x42da158882))
      (.leaf 0x1e8abda35f51f47d8)) (.fork (.leaf 0x6c9e67730f) (.leaf 0x5071ed29c2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x1cdce6c) (.leaf 0x635ed1d68c996b60967e7d8))
      (.leaf 0x2b9158ca9b)) (.fork (.leaf 0x2cfac4d) (.leaf 0x23c11d88ea))) (.fork (.fork
      (.leaf 0x261a8dd) (.leaf 0x3890fb1)) (.fork (.leaf 0x2b915a084b)
      (.leaf 0xd7862b2cd11e07ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10ea873)
      (.leaf 0x5ed2f551ce)) (.leaf 0x3609af0983)) (.fork (.leaf 0x5a7544e9d7) (.leaf 0x1463)))
      (.fork (.fork (.fork (.leaf 0x288b443) (.leaf 0x5ed2a687d8)) (.leaf 0x90a4739a1e76a)) (.fork
      (.leaf 0x62e63db1d9) (.leaf 0xc735f12d4533c)))) (.fork (.fork (.fork (.fork (.leaf 0x1ac0d5e)
      (.leaf 0x8ec473a388ad0)) (.leaf 0x18d6bda5a4a658b3b)) (.fork (.leaf 0x4c3d886bfd)
      (.leaf 0x426158c9a4))) (.fork (.fork (.leaf 0x386a7d9) (.leaf 0x87e42d9e929a4)) (.fork
      (.leaf 0x50e285c779) (.leaf 0x6332f55322879315d6688f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1570ab6) (.leaf 0x18d6bda5eaeb0b4128e1b0917fa7ed)) (.leaf 0x4f0275937096d)) (.fork
      (.leaf 0x261ab21) (.leaf 0x1898c42))) (.fork (.fork (.fork (.leaf 0x31cf8e5)
      (.leaf 0x23850ad)) (.leaf 0x8f138c55a076a)) (.fork (.leaf 0x70ce88b43b)
      (.leaf 0x31ad69299043ca1bd07a6bc315d7fab3e47822d51047ce)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f98fca) (.leaf 0x18c9)) (.leaf 0xc41)) (.fork (.leaf 0x67e5b06d5b)
      (.leaf 0x21e6ac7))) (.fork (.fork (.leaf 0x62e51ba8c9)
      (.leaf 0x16a4b4d5a42d0d67cb3954a23840c3)) (.fork (.leaf 0x2a9942a9844799abc8dd)
      (.leaf 0x31ad8cca0947096688f0))))))

/-- A part of `db8_18`. -/
def db8_18_20 : Bank ℕ :=
  .fork db8_18_18 db8_18_19

/-- A part of `db8_18`. -/
def db8_18_21 : Bank ℕ :=
  .fork db8_18_17 db8_18_20

/-- A part of `db8_18`. -/
def db8_18_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0xc5747663870b7))
      (.leaf 0x155ca1d4c623ec8e7)) (.fork (.leaf 0x67bd1e28d3) (.leaf 0x3d99c88d2256f26f0ef00af)))
      (.fork (.fork (.fork (.leaf 0x23b31d7) (.leaf 0x18d7)) (.leaf 0x19ecb43510a1b8c51)) (.fork
      (.leaf 0x267ef63) (.leaf 0x3ad2b35)))) (.fork (.fork (.fork (.fork (.leaf 0x5902c79638b1a)
      (.leaf 0x8e7c70e16d083)) (.leaf 0x1ec4ab7)) (.fork (.leaf 0x50c5642ae5)
      (.leaf 0xa183ea11ba8b5))) (.fork (.fork (.fork (.leaf 0x20f276b) (.leaf 0x76a))
      (.leaf 0xa9539653ac792)) (.fork (.leaf 0x6336acf53f) (.leaf 0x28213fc9a4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x23211888c2) (.leaf 0x2899442a0d506282d410a0750315bc77f))
      (.leaf 0x4caa6409b3)) (.fork (.leaf 0x36129ff) (.leaf 0xf62))) (.fork (.fork (.fork
      (.leaf 0x2aa754f) (.leaf 0x90a470d3c27d8)) (.leaf 0xa2c5049a4a77e)) (.fork
      (.leaf 0x680e66f305) (.leaf 0xd015a721e4c67)))) (.fork (.fork (.fork (.fork (.leaf 0x1b06d7d)
      (.leaf 0xc66473a3891c2856b0955a0793)) (.leaf 0x31cd7c4b514cf1d68b53)) (.fork
      (.leaf 0x2886c57) (.leaf 0xcfc55c167c7d8))) (.fork (.fork (.leaf 0x2106883)
      (.leaf 0xa315071ece9c2)) (.fork (.leaf 0x1c32d884379af07c9) (.leaf 0x5a9cf4c774)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e71f30f947c8) (.leaf 0xc57476616e76b))
      (.leaf 0x1584a314d0243c90f)) (.fork (.leaf 0x4c654129b9) (.leaf 0x8d2))) (.fork (.fork (.fork
      (.leaf 0x282740d) (.leaf 0x18489b9)) (.leaf 0x28993c0981)) (.fork (.leaf 0x5eae1bb0ab)
      (.leaf 0x23848af)))) (.fork (.fork (.fork (.fork (.leaf 0x63031798b8c5a)
      (.leaf 0x635b1998ae)) (.leaf 0xb1f)) (.fork (.leaf 0x20f2bf3) (.leaf 0x23991b8882))) (.fork
      (.fork (.leaf 0x5a4cfb2793) (.leaf 0x33f9574757ad094407dc)) (.fork (.leaf 0x5952c8158c729)
      (.leaf 0x8eb42de158a27))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27813b89da)
      (.leaf 0x243d0b6842ab1934890e)) (.leaf 0x1b18d8747a9f4c9f9)) (.fork (.leaf 0x437d66aac7)
      (.leaf 0x98b4c32104774))) (.fork (.fork (.fork (.leaf 0x2f577a9) (.leaf 0x2154c24))
      (.leaf 0x11a4869)) (.fork (.leaf 0x7126677319) (.leaf 0xd77)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d72eb3) (.leaf 0xc665a4ea691ce)) (.leaf 0x4c0a104bf9)) (.fork (.leaf 0x6c458aec43)
      (.leaf 0x31598a4c50))) (.fork (.fork (.leaf 0x28728e7) (.leaf 0x1e8ec683f0daf8c5a)) (.fork
      (.leaf 0x54a23848af) (.leaf 0x18d6c66510a8270b759a27811e08c9))))))

/-- A part of `db8_18`. -/
def db8_18_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe68732) (.leaf 0xa2736098c2bfd))
      (.leaf 0x1570a274cb1b048f7)) (.fork (.leaf 0x42153729a5) (.leaf 0xd9662d9f469fc))) (.fork
      (.fork (.fork (.leaf 0x264731d) (.leaf 0x20f2ad0)) (.leaf 0xc5f)) (.fork (.leaf 0x4c861bf083)
      (.leaf 0x2af6c6b)))) (.fork (.fork (.fork (.fork (.leaf 0x17a0bce)
      (.leaf 0x2f6b3236c12ff57e4ae5)) (.leaf 0x8ec473a388acd)) (.fork (.leaf 0x2d4ab53)
      (.leaf 0x1335))) (.fork (.fork (.fork (.leaf 0x5074f4e77f) (.leaf 0xb35))
      (.leaf 0x19e8ab03a5565c7c8)) (.fork (.leaf 0x67e6f6b78d)
      (.leaf 0x635b1990b76c1acd53868f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4872431214908) (.leaf 0x85b42b2108ac6)) (.leaf 0xbda5eaa39c9db)) (.fork
      (.leaf 0x3ac2a21) (.leaf 0xf666912b79378778))) (.fork (.fork (.fork (.leaf 0x2d13687)
      (.leaf 0x1c35)) (.leaf 0x3ac0d77)) (.fork (.leaf 0x6c6665730f) (.leaf 0xcff55d94447de))))
      (.fork (.fork (.fork (.fork (.leaf 0x1cb4e58) (.leaf 0x31af5348e7c3a1b069a5))
      (.leaf 0x4eb2709348979)) (.fork (.leaf 0x55ed8d6c11) (.leaf 0x635b1991d8))) (.fork (.fork
      (.leaf 0x23d68dd) (.leaf 0x1c4ec603ebd894a06)) (.fork (.leaf 0x2709370841)
      (.leaf 0xe235e81f648e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10d4868)
      (.leaf 0x18ccb44d04d84ab344d2a2d4fda793)) (.leaf 0x63031597e4979)) (.fork (.leaf 0x28869c3)
      (.leaf 0xeb3))) (.fork (.fork (.fork (.leaf 0x286342f) (.leaf 0xbda54d23847d8))
      (.leaf 0x87942b1a0a882)) (.fork (.leaf 0x5a7642b1c5) (.leaf 0xac24d0243c90f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a48d22) (.leaf 0x141b)) (.leaf 0x18ccbd55a22644b35)) (.fork
      (.leaf 0x47dd89abf3) (.leaf 0xd826302cf91f47d8))) (.fork (.fork (.leaf 0x364e7ed)
      (.leaf 0x1d70e1d)) (.fork (.leaf 0x98b4c32104771) (.leaf 0x5a2688a7cf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1534a98) (.leaf 0x31ad7ab8e1c20984a793)) (.leaf 0x232116884b))
      (.fork (.leaf 0x4855692ad1) (.leaf 0x169b))) (.fork (.fork (.fork (.leaf 0x31af8d1)
      (.leaf 0x98cc70a15a9b8)) (.leaf 0x84c389d58c9a4)) (.fork (.leaf 0x635e89f41d)
      (.leaf 0x874437a0f49a4)))) (.fork (.fork (.fork (.fork (.leaf 0x1f70fb6) (.leaf 0x18cc))
      (.leaf 0x19dab3a50c1f50c3d)) (.fork (.leaf 0x2f66d83) (.leaf 0x33f28fb))) (.fork (.fork
      (.leaf 0x5a9d21e8b5) (.leaf 0x1460a2b5132885438a17506a8200af)) (.fork
      (.leaf 0x1552a184c3a3d88d9) (.leaf 0x18d4c24))))))

/-- A part of `db8_18`. -/
def db8_18_24 : Bank ℕ :=
  .fork db8_18_22 db8_18_23

/-- A part of `db8_18`. -/
def db8_18_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210106) (.leaf 0x485239c76a))
      (.leaf 0x1566a224c89af08ed)) (.fork (.leaf 0x70ad1da8e7) (.leaf 0x1af0c5659a23c0f9c0ff)))
      (.fork (.fork (.fork (.leaf 0x261f30b) (.leaf 0x2d115348e1c3793c29a5)) (.leaf 0xc55)) (.fork
      (.leaf 0x473e15b07b) (.leaf 0x2a6ac25)))) (.fork (.fork (.fork (.fork (.leaf 0x59f2cf1674b38)
      (.leaf 0xc665eaad11322)) (.leaf 0x85b42b2108ac7)) (.fork (.leaf 0x2ce6b21)
      (.leaf 0x238676a))) (.fork (.fork (.fork (.leaf 0x487cfda76b) (.leaf 0x1372883))
      (.leaf 0xc5754f9cda7a6)) (.fork (.leaf 0x75a6d3b689) (.leaf 0x2b19348882))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x47323911c48e0) (.leaf 0x2104bfc)) (.leaf 0xb495a223889d1))
      (.fork (.leaf 0x3856a03) (.leaf 0x1529))) (.fork (.fork (.fork (.leaf 0x2af7575)
      (.leaf 0x23867d8)) (.leaf 0x1c46bd03ec9ad28e6)) (.fork (.leaf 0x6c2664330f)
      (.leaf 0x5a71168792)))) (.fork (.fork (.fork (.fork (.leaf 0x1c50e26)
      (.leaf 0xc6630955ca883)) (.leaf 0x8ce45821f90e8855)) (.fork (.leaf 0x54d584ac11)
      (.leaf 0x54a93ac792))) (.fork (.fork (.leaf 0x43f521e883) (.leaf 0x1b2cc5b3e958809fc)) (.fork
      (.leaf 0x1c3ad8c4399b007d5) (.leaf 0xb485a1a384793)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xfbe7dd) (.leaf 0x63818d4a26)) (.leaf 0x23e91e0843)) (.fork
      (.leaf 0x50bd3fa9c3) (.leaf 0x1303))) (.fork (.fork (.fork (.leaf 0x283b419)
      (.leaf 0x2f69689ab354d26411ce)) (.leaf 0x31a9848bc5)) (.fork (.leaf 0x63361bf0b7)
      (.leaf 0xabd4cda4288ff)))) (.fork (.fork (.fork (.fork (.leaf 0x18e0c6e) (.leaf 0x13c28c8))
      (.leaf 0x18ccbd55a22644b31)) (.fork (.leaf 0x21cec61) (.leaf 0xab2ba5566a7cf))) (.fork (.fork
      (.leaf 0x6334f9e7a7) (.leaf 0x2439190873)) (.fork (.leaf 0x3ec9f50751)
      (.leaf 0xc6b5ed2d2532c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5042819408a02)
      (.leaf 0x4c11370774)) (.leaf 0x6c4b6109fd)) (.fork (.leaf 0x2386ad1)
      (.leaf 0xcf75a228890de))) (.fork (.fork (.fork (.leaf 0x2f937c5)
      (.leaf 0x31818b6990c210fda774)) (.leaf 0x1ab4cf1)) (.fork (.leaf 0x5ed689f413)
      (.leaf 0x70ad1e08e7)))) (.fork (.fork (.fork (.fork (.leaf 0x1ed0f66)
      (.leaf 0x995c70a1cd084841270cfb0774)) (.leaf 0xbc6504a158c21)) (.fork (.leaf 0x5a25af2d3d)
      (.leaf 0x315e8c9))) (.fork (.fork (.leaf 0x59d51ba8b5) (.leaf 0x1fb6c703f358d4a26)) (.fork
      (.leaf 0xa9e506a3ac8c3) (.leaf 0x21f88c8))))))

/-- A part of `db8_18`. -/
def db8_18_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe779) (.leaf 0x48518d6bfd))
      (.leaf 0x157aa2c4cda428901)) (.fork (.leaf 0x239a9e1) (.leaf 0x1eccd2256f26f0ef00ad))) (.fork
      (.fork (.fork (.leaf 0x265b329) (.leaf 0x2a691cf8e1a78134a882)) (.leaf 0xc69)) (.fork
      (.leaf 0x54fe16f099) (.leaf 0x33f2d83)))) (.fork (.fork (.fork (.fork (.leaf 0x1854c28)
      (.leaf 0x3198d7862b2b413707ed)) (.leaf 0xa9f54d2a54ae9)) (.fork (.leaf 0x75a5692b35)
      (.leaf 0x1e98f24774))) (.fork (.fork (.fork (.leaf 0x513cfb277f) (.leaf 0x1534))
      (.leaf 0x19eaab13a5d6607ca)) (.fork (.leaf 0x4732371104715)
      (.leaf 0xc6b504a3b30b76bcacd53868f0))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x269134099e) (.leaf 0x27593849a4)) (.leaf 0xc6b63323b09e5)) (.fork (.leaf 0x3d06a23)
      (.leaf 0x15c8ac6))) (.fork (.fork (.fork (.leaf 0x2d4f6a1) (.leaf 0x17b4b44d4d26411ce))
      (.leaf 0x3d04d81)) (.fork (.leaf 0x70ae643319) (.leaf 0xc703f358d4a26)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1d2ce94) (.leaf 0x3198ad0)) (.leaf 0x8f147120f4bed)) (.fork
      (.leaf 0x5e5d886c25) (.leaf 0x2899444a20))) (.fork (.fork (.leaf 0x26428f1)
      (.leaf 0x1d72c663ee5af0c56)) (.fork (.leaf 0x84b420a0f087d)
      (.leaf 0x3198d7862b2cd11e07ed)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x110687d) (.leaf 0xac24d0243c90e)) (.leaf 0x874437a0f499f)) (.fork (.leaf 0x2f529e1)
      (.leaf 0xa25))) (.fork (.fork (.fork (.leaf 0x28af455) (.leaf 0x167e883))
      (.leaf 0x1452a063d99a46778)) (.fork (.leaf 0x638642b1d9) (.leaf 0x2104bf9)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1ad4d68) (.leaf 0xc6643c95a076a)) (.leaf 0x31a17aeb464c99d3cb3f))
      (.fork (.leaf 0x4c8d8aebfd) (.leaf 0xb4451111e2883))) (.fork (.fork (.leaf 0x389e7ed)
      (.leaf 0x90f4761ea6bf2)) (.fork (.leaf 0x59f2ce478d) (.leaf 0x5e32a689e0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2b41598aca) (.leaf 0x561268121e)) (.leaf 0x30917f8a99)) (.fork
      (.leaf 0x2656b3f) (.leaf 0x487a3b0bf2))) (.fork (.fork (.fork (.leaf 0x34079fd)
      (.leaf 0x11c5)) (.leaf 0x98238ed370774)) (.fork (.leaf 0x5a4eae352b)
      (.leaf 0x635b19969283d35e166a8f0)))) (.fork (.fork (.fork (.fork (.leaf 0x210b083)
      (.leaf 0x8f1)) (.leaf 0x19e4b3f50e9f64c47)) (.fork (.leaf 0x518dd72e4b) (.leaf 0x242aad1)))
      (.fork (.fork (.leaf 0x63351e28c9) (.leaf 0x5632691104091)) (.fork
      (.leaf 0x1552a184c3a3d88dd) (.leaf 0x18d6c6642dd3868f0))))))

/-- A part of `db8_18`. -/
def db8_18_27 : Bank ℕ :=
  .fork db8_18_25 db8_18_26

/-- A part of `db8_18`. -/
def db8_18_28 : Bank ℕ :=
  .fork db8_18_24 db8_18_27

/-- A part of `db8_18`. -/
def db8_18_29 : Bank ℕ :=
  .fork db8_18_21 db8_18_28

/-- A part of `db8_18`. -/
def db8_18_30 : Bank ℕ :=
  .fork db8_18_14 db8_18_29

/-- The clauses of the refutation of the board 8_18. -/
def db8_18 : Bank ℕ :=
  db8_18_30

end RACatalog.S4N0.RA2997
