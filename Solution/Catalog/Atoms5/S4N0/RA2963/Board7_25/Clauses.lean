/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 7_25 of $2963_{3013}$

The board of the chart 25 of the far graphs on 7 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db7_25.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 7_25. -/
def board7_25 : Board :=
  ⟨36,
    (words [0x842108410842101, 0xc6318c6318c6318d, 0x828318c6318c6318, 0x7bd6b5ad6b584420,
        0xf7bdef7bdef7bdef, 0x410448f7bdef7bde, 0xdef7bd6b5ad6b588, 0xbdef7bdef7bdef7b,
        0x588208888f7bdef7, 0xf7bdef7bd6b5ad6b, 0xef7bdef7bdef7bde, 0xd6b584111088f7bd,
        0xbdef7bdef7bd6b5a, 0x7bdef7bdef7bdef7, 0xb5ad6b582221048f, 0xef7bdef7bdef7bd6,
        0xd0f7bdef7bdef7bd, 0x10244902906d6b5a, 0x784427bdef7bde42, 0xb5ad0f7bc2213def,
        0x8f7bd2922520cad6, 0x4420bdef7bde4210, 0xad6b5ad0f7bdef78, 0x7bdef7bc84484190,
        0x20bdef7bdef2108f, 0x2922d6b5ad011084, 0xdef7bde110881482, 0x5ef7bdef790847b,
        0x65244ad6b5ad021, 0xf7bde11082f7bd29, 0xf7bdef7908423de, 0x420c848922d6b5ad,
        0xbdef0884f7bde210, 0x5ad0f7bc8423def7, 0xf7bc11490890ad6b, 0xef788411082f7bde,
        0xdef7bc64211ef7bd, 0xfff2083e1789ef23, 0xffffffffffffffff, 0xf23def7bc6ffffff,
        0xffffff1045e2789e, 0xffffffffffffffff, 0x85ef23def7bc6fff, 0xfffffffff0889e27,
        0xffffffffffffffff, 0xef0bde47bdef7bc6, 0xfffffff21041ffff, 0xbc6fffffffffffff,
        0xfffef13de47bdef7, 0xffffffffff20822f, 0xef7bc6ffffffffff, 0x44ffffef13de47bd,
        0xfffffffffffff104, 0x7bdef7bc6fffffff, 0x8884ffffef0bde4, 0xffffffffffffffff,
        0xc8f7bdef7bc6ffff, 0x41ffffffffe227b, 0xfffffffffffffff9, 0x27bc8f7bdef7bc6f,
        0xff8822ffffffffe4, 0xc6ffffffffffffff, 0xfe417bc8f7bdef7b, 0xfffff8444fffffff,
        0xf7bc6fffffffffff, 0xffffe2f791ef13de, 0xffffc820ffffffff, 0x3def7bc6ffffffff,
        0xfffffffe4f791ef1, 0xfffffffc4117ffff, 0xef0bdef7bc6fffff, 0xffffffffffe4f791,
        0xffffffffffc2227f, 0x23de17bdef7bc6ff, 0xffffffffffffffef, 0x6fffffffc84107ff,
        0xfef23de27bdef7bc, 0xbfffffffffffffff, 0x7bc6fffffffc8208, 0xffffef23de27bdef,
        0x1113ffffffffffff, 0xdef7bc6fffffffc4, 0xfffffffef23de17b, 0xfc22213fffffffff,
        0xf13def7bc6ffffff, 0xffffffffffe47bc2, 0xe4107fffffffffff, 0xbc4f13def7bc6fff,
        0xfffffffffffffe47, 0xfffe208bffffffff, 0xe47bc4f0bdef7bc6, 0xffffffffffffffff,
        0xbc6fffe1113fffff, 0xffe8f7844f7bdef7, 0xffffffffffffffff, 0xef7bc62083ffffff,
        0xfffffe8f7884f7bd, 0xffffffffffffffff, 0x7bdef7bc61045fff, 0xffffffffe8f7882f,
        0xffffffffffffffff, 0x889]),
    (words [0x0, 0x3e00000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0xea00000000000, 0x0, 0x0, 0xf0400000000, 0x0, 0x0, 0x701800000, 0x0, 0x0,
        0x3801040, 0x0, 0x800000000000000, 0x3c000, 0x0, 0x1400000000000, 0x1c0, 0x0,
        0xe000003000000000])⟩

/-- A part of `db7_25`. -/
def db7_25_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x218084) (.leaf 0xae4917f275812f03a4085))
      (.leaf 0x7fb5075)) (.fork (.leaf 0x3f40f3) (.leaf 0x2b8f922645d))) (.fork (.fork (.fork
      (.leaf 0x21968652192864218e) (.leaf 0x98)) (.leaf 0x248f4ebd347)) (.fork (.leaf 0x594cbdb)
      (.leaf 0xae3ab84ade9213)))) (.fork (.fork (.fork (.fork (.leaf 0x13364cd13324cc132e)
      (.leaf 0x10ca)) (.leaf 0x1fef)) (.fork (.leaf 0x1d83275c941) (.leaf 0x585160a5801178)))
      (.fork (.fork (.leaf 0x487c13b) (.leaf 0x2b93760dd51)) (.fork (.leaf 0x745cd79)
      (.leaf 0x1211255414d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x310cc3f)
      (.leaf 0x1325)) (.leaf 0x4ca5167)) (.fork (.leaf 0x4cac955) (.leaf 0x58694b24d2907a))) (.fork
      (.fork (.leaf 0xb3a6ce5) (.leaf 0x205359ed5f9)) (.fork (.leaf 0x91c4c43) (.leaf 0x10d5))))
      (.fork (.fork (.fork (.fork (.leaf 0x1d187459d147449d10) (.leaf 0x1d0f)) (.leaf 0x59fd3af))
      (.fork (.leaf 0xb92c9c3) (.leaf 0x80d202a8080950))) (.fork (.fork (.leaf 0x1d0703ac0cb)
      (.leaf 0x9176185)) (.fork (.leaf 0xb92cdf1) (.leaf 0x4c6131645d10cb2f78bdc2f500cb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493d) (.leaf 0xc39)) (.leaf 0x91bd07b))
      (.fork (.leaf 0x2e550564143) (.leaf 0xb99ee4b))) (.fork (.fork (.fork
      (.leaf 0x24669192462918245e) (.leaf 0x2020)) (.leaf 0x57b55e3)) (.fork (.leaf 0x7fccc41)
      (.leaf 0x22ec8610ddb)))) (.fork (.fork (.fork (.fork (.leaf 0x53d54f3) (.leaf 0x31089d6))
      (.leaf 0xae3d211)) (.fork (.leaf 0x2193) (.leaf 0x12244869210))) (.fork (.fork
      (.leaf 0x26408f) (.leaf 0x246d80e5ff3)) (.fork (.leaf 0x862cddd)
      (.leaf 0x21a18629fec7b31d1c7439d064844d8230e00e9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x437d0db) (.leaf 0x1333)) (.leaf 0x57cd17f)) (.fork (.leaf 0x57ec955)
      (.leaf 0x8081eb87541210))) (.fork (.fork (.leaf 0x35e40cd) (.leaf 0x80e5d69)) (.fork
      (.leaf 0x4ca4d89) (.leaf 0x2b92ae3814f)))) (.fork (.fork (.fork (.fork (.leaf 0x7b6ded5)
      (.leaf 0x1397)) (.leaf 0x1ff34d2532b)) (.fork (.leaf 0x4cacbcb) (.leaf 0x543950453e9173)))
      (.fork (.fork (.leaf 0x1fed03f40df) (.leaf 0x2e5786be19b)) (.fork (.leaf 0x581d067)
      (.leaf 0x15fc57e916b2554099))))))

/-- A part of `db7_25`. -/
def db7_25_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f80fc) (.leaf 0x2b8f432c0eb))
      (.leaf 0x21a7432d067)) (.fork (.leaf 0x4e412f) (.leaf 0x922e477))) (.fork (.fork (.fork
      (.leaf 0x22f48bca2f08bba2ec) (.leaf 0x15e9)) (.leaf 0x578d47b)) (.fork (.leaf 0x1d4d)
      (.leaf 0x4c90bc9)))) (.fork (.fork (.fork (.fork (.leaf 0x139a4e613964e51392) (.leaf 0x2e4b))
      (.leaf 0x8bd5215)) (.fork (.leaf 0x7fb494f) (.leaf 0x91d230c86909bc))) (.fork (.fork
      (.leaf 0x137704bc085) (.leaf 0x2b7f7b5deb9)) (.fork (.leaf 0x7f9cd8d)
      (.leaf 0x742d21135e4c4224f00cb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3794de3)
      (.leaf 0x1fdd)) (.leaf 0x4e6516b)) (.fork (.leaf 0x51e4941) (.leaf 0x950251893c))) (.fork
      (.fork (.leaf 0x2734159) (.leaf 0x2b9359ed649)) (.fork (.leaf 0x2e59)
      (.leaf 0xb992e54ae52054810a03875512113768d822750955058414d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x75e5d77) (.leaf 0x1479)) (.leaf 0x1d514de5315)) (.fork (.leaf 0x45a4bcb)
      (.leaf 0x2e50b3a2b80431c9c0))) (.fork (.fork (.leaf 0x37c0d5) (.leaf 0x2b8b86d618b)) (.fork
      (.leaf 0x4e9d0df) (.leaf 0xb992e6237c4161)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x275c9d3) (.leaf 0xd5)) (.leaf 0xb3a50cb)) (.fork (.leaf 0x362c955)
      (.leaf 0x15e8520131835e093d))) (.fork (.fork (.fork (.leaf 0x923648b) (.leaf 0x246c))
      (.leaf 0x1d73599d5e9)) (.fork (.leaf 0x865cc2f) (.leaf 0x150e5411173)))) (.fork (.fork (.fork
      (.fork (.leaf 0x584560b) (.leaf 0x21a7)) (.leaf 0xb96d229)) (.fork (.leaf 0x246b)
      (.leaf 0x59716525920bda))) (.fork (.fork (.leaf 0x15f7037c099) (.leaf 0x2e53810e035)) (.fork
      (.leaf 0x9174ddb) (.leaf 0x166057e15e65781211032c099))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4855211) (.leaf 0x8f)) (.leaf 0x1d09)) (.fork (.leaf 0x742c93d)
      (.leaf 0x8141ee876010d8))) (.fork (.fork (.leaf 0x41ec0ff) (.leaf 0x21bd7615d0d)) (.fork
      (.leaf 0x53e4df1) (.leaf 0x74354794cc916641880e9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x80be029) (.leaf 0x2e4d)) (.leaf 0x21a94e6d335)) (.fork (.leaf 0x5784bdf)
      (.leaf 0x86ea1b08698c2a))) (.fork (.fork (.leaf 0x218504c40e9) (.leaf 0x2cf38c762fd)) (.fork
      (.leaf 0x7465071) (.leaf 0x592164648a517f2f68099))))))

/-- A part of `db7_25`. -/
def db7_25_2 : Bank ℕ :=
  .fork db7_25_0 db7_25_1

/-- A part of `db7_25`. -/
def db7_25_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3580d4) (.leaf 0x12f03a40cb))
      (.leaf 0x8655067)) (.fork (.leaf 0x245704bc0fd) (.leaf 0x2e4b91e646d))) (.fork (.fork (.fork
      (.leaf 0x21aa86a21a686921a2) (.leaf 0x2037)) (.leaf 0x2b974eb537b)) (.fork (.leaf 0x59acbdf)
      (.leaf 0x15e051e093f)))) (.fork (.fork (.fork (.fork (.leaf 0x137c4de93784dd9374)
      (.leaf 0x166b)) (.leaf 0x8615211)) (.fork (.leaf 0x7f6c951) (.leaf 0x245a8bca18a4848dd9)))
      (.fork (.fork (.leaf 0x1313032c085) (.leaf 0x2e677615d67)) (.fork (.leaf 0x1d6537c4d79)
      (.leaf 0x7fcdfdc7439d0657814814d2907a2f7893c037c0cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3630d8a3620d86) (.leaf 0x1fe9)) (.leaf 0x13794845167)) (.fork (.leaf 0x1389)
      (.leaf 0x59494ea4e08de2))) (.fork (.fork (.leaf 0x25040cd) (.leaf 0x247959a561b)) (.fork
      (.leaf 0x2b85) (.leaf 0x8151d07275c16103ac0d4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x756dd59) (.leaf 0x1d0c)) (.leaf 0x1d0d4cdd317)) (.fork (.leaf 0xdd7)
      (.leaf 0x21a0865a18c418cc2e))) (.fork (.fork (.leaf 0x1d4f04bc0cb) (.leaf 0x91de1a7)) (.fork
      (.leaf 0x1061) (.leaf 0x24598bbdeb83774c43250012f037c0cb)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x270c9bd) (.leaf 0xe1)) (.leaf 0xae3d0db)) (.fork (.leaf 0x584157)
      (.leaf 0xbde2f50bca))) (.fork (.fork (.fork (.leaf 0x921647f) (.leaf 0xdf0))
      (.leaf 0x1d67597d5e9)) (.fork (.leaf 0x204f) (.leaf 0x1d627561d4e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15f257c15ee57b15ea) (.leaf 0x2471)) (.leaf 0xb94d227)) (.fork
      (.leaf 0x86fc9d7) (.leaf 0x4e413864df0bca))) (.fork (.fork (.leaf 0x1511058408f)
      (.leaf 0x248f814dff3)) (.fork (.leaf 0x21b7) (.leaf 0xae4a19d4845067))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x45fd17b) (.leaf 0x87)) (.leaf 0x1649485517f)) (.fork
      (.leaf 0x598c9c3) (.leaf 0x80d1ecc7591224))) (.fork (.fork (.leaf 0x379c13b)
      (.leaf 0x218f7565d0d)) (.fork (.leaf 0x4e44df1)
      (.leaf 0x2e63b94eb8e922a48880e203241ecc3e25540df)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1ff27fc1fee7fb1fea) (.leaf 0x13ad)) (.leaf 0x20474e75329)) (.fork (.leaf 0x4e5cbc7)
      (.leaf 0x814204680f0d86))) (.fork (.fork (.leaf 0x203d05340df) (.leaf 0x915e2ef)) (.fork
      (.leaf 0x59fd0df) (.leaf 0x45acbdf04bc0e9032c085))))))

/-- A part of `db7_25`. -/
def db7_25_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x53814c) (.leaf 0xf3)) (.leaf 0x8bb506d))
      (.fork (.leaf 0x50c139) (.leaf 0xb99eb97))) (.fork (.fork (.fork (.leaf 0x231c8c6a3188c5a314)
      (.leaf 0x1318)) (.leaf 0x1d1f52cd481)) (.fork (.leaf 0x7a24c43) (.leaf 0x20327b29d62))))
      (.fork (.fork (.fork (.fork (.leaf 0x526d499) (.leaf 0x203d)) (.leaf 0x91a5229)) (.fork
      (.leaf 0x203f270c955) (.leaf 0x922a32286e89d2))) (.fork (.fork (.leaf 0x139d0564085)
      (.leaf 0x21a98105fdd)) (.fork (.leaf 0x20253764d8d) (.leaf 0x139))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x41e907841d9074) (.leaf 0xbc9)) (.leaf 0x51e5171)) (.fork
      (.leaf 0x54549d7) (.leaf 0x57d15ea5780bdd))) (.fork (.fork (.leaf 0x2f7c09b)
      (.leaf 0x59fd66b)) (.fork (.leaf 0x4854ddb) (.leaf 0x245d484507b2550161)))) (.fork (.fork
      (.fork (.fork (.leaf 0x7ae5eb7) (.leaf 0x2ceb)) (.leaf 0x1d734e5d319)) (.fork
      (.leaf 0x2f7cbcb) (.leaf 0x10da43410c6))) (.fork (.fork (.leaf 0x1fd903a40df)
      (.leaf 0x2b9586f618d)) (.fork (.leaf 0x545d0df) (.leaf 0x59991742f50087)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f78bdc2f68bd8) (.leaf 0x94b)) (.leaf 0xb9450cb)) (.fork
      (.leaf 0x93b) (.leaf 0x580949a4cc9062))) (.fork (.fork (.leaf 0xae06b7f)
      (.leaf 0x1fdb581d5fd)) (.fork (.leaf 0x8bdcc33) (.leaf 0x2e54b929227)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1660597965c5969658) (.leaf 0x1066)) (.leaf 0x57a5319)) (.fork
      (.leaf 0xae4c9d3) (.leaf 0x75a1d5e7550940))) (.fork (.fork (.leaf 0x165b050c099)
      (.leaf 0x814e03f)) (.fork (.leaf 0x2487) (.leaf 0x1211))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x48a12264891222) (.leaf 0xbd5)) (.leaf 0x1e87)) (.fork (.leaf 0x754493d)
      (.leaf 0x107a41c1066))) (.fork (.fork (.leaf 0x45ac087) (.leaf 0x246d7595d1f)) (.fork
      (.leaf 0x1665) (.leaf 0x586d5f84cc9166310c955058414d03a4085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8136047) (.leaf 0x13af)) (.leaf 0x23234ebd341)) (.fork (.leaf 0x57ecbdf)
      (.leaf 0x922a48091d8c3e))) (.fork (.fork (.leaf 0x219b050c0e9) (.leaf 0x2b7f91de459)) (.fork
      (.leaf 0x761d0df) (.leaf 0x9d704bc0e9032c085))))))

/-- A part of `db7_25`. -/
def db7_25_5 : Bank ℕ :=
  .fork db7_25_3 db7_25_4

/-- A part of `db7_25`. -/
def db7_25_6 : Bank ℕ :=
  .fork db7_25_2 db7_25_5

/-- A part of `db7_25`. -/
def db7_25_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x268098)
      (.leaf 0x1d6875793284c90dd925000d7)) (.leaf 0x8615067)) (.fork (.leaf 0x22ed04bc0f5)
      (.leaf 0x2b93923e45d))) (.fork (.fork (.fork (.leaf 0x21a0867a19c866a198) (.leaf 0x13a8))
      (.leaf 0x2b7f4e5d379)) (.fork (.leaf 0x599cbdb) (.leaf 0x2cfcb3cace8486cde4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4d0533b) (.leaf 0x14f)) (.leaf 0x8095215)) (.fork (.leaf 0x7a0c947)
      (.leaf 0x7469d107418d77))) (.fork (.fork (.leaf 0x23c085) (.leaf 0x2e5375bdd69)) (.fork
      (.leaf 0x1d513774d79) (.leaf 0x1fde7f71d0e7418c4203a40df))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x35e4d73) (.leaf 0x15fb)) (.leaf 0x4cb516b)) (.fork (.leaf 0x1343)
      (.leaf 0x59214e04de0dd8))) (.fork (.fork (.leaf 0x2e5cb96ae58b95ae54) (.leaf 0x218d5935603))
      (.fork (.leaf 0x91ecc43) (.leaf 0x91c2468916a2ef862a184419812f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1d547549d507539d4c) (.leaf 0x13a7)) (.leaf 0x1d0b4ccd315)) (.fork
      (.leaf 0x275c9c3) (.leaf 0x219a8642186418cc28))) (.fork (.fork (.leaf 0x1d1303cc0cb)
      (.leaf 0x91b619d)) (.fork (.leaf 0xb99cdf1) (.leaf 0xae4dd0b432c94104bc0e9037c0cb))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x255494f) (.leaf 0x941))
      (.leaf 0x248b437d07b)) (.fork (.leaf 0x55c14d) (.leaf 0xb986e57))) (.fork (.fork (.fork
      (.leaf 0x247a91e247691d2472) (.leaf 0x2035)) (.leaf 0x1d5159355e9)) (.fork (.leaf 0x2031)
      (.leaf 0x24888c821b8)))) (.fork (.fork (.fork (.fork (.leaf 0x5455511) (.leaf 0xff))
      (.leaf 0xae55215)) (.fork (.leaf 0x86ac9c3) (.leaf 0x4e293804dd8bc4))) (.fork (.fork
      (.leaf 0x14a503d4091) (.leaf 0x24798105ff3)) (.fork (.leaf 0x21a3)
      (.leaf 0x7439d0648440fd037c0cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x45d117245c116e) (.leaf 0x15f9)) (.leaf 0x583517b)) (.fork (.leaf 0x1645)
      (.leaf 0x80a9ec2756921a))) (.fork (.fork (.leaf 0x36340e1) (.leaf 0x747dd0b)) (.fork
      (.leaf 0x4de4dd9) (.leaf 0x2b92ae3a48a9222052814204c41ecc3e274c955)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1fde7f71fda7f61fd6) (.leaf 0x2ce4)) (.leaf 0x203f4e5d329)) (.fork
      (.leaf 0x1347310cbcb) (.leaf 0x7609d7875b8d74))) (.fork (.fork (.leaf 0x202b04ec0e1)
      (.leaf 0x2e6386fe1a1)) (.fork (.leaf 0x599d0c7)
      (.leaf 0x59313a94e610672f7cbc804bc0fd03a4085))))))

/-- A part of `db7_25`. -/
def db7_25_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4e8138) (.leaf 0xeb))
      (.leaf 0x21bf437d063)) (.fork (.leaf 0x2b7d053412f) (.leaf 0xb94eb83))) (.fork (.fork (.fork
      (.leaf 0x8c3e30d) (.leaf 0x147e)) (.leaf 0x1d0d5265479)) (.fork (.leaf 0x1d6b)
      (.leaf 0x7418c2d)))) (.fork (.fork (.fork (.fork (.leaf 0x148051f947c51e9478) (.leaf 0x14c))
      (.leaf 0x9175215)) (.fork (.leaf 0x8094955) (.leaf 0x91ea31286a89c2))) (.fork (.fork
      (.leaf 0x138b050c085) (.leaf 0x7f8dfd9)) (.fork (.leaf 0x7fc4d8d)
      (.leaf 0x91d21a68691d7075b1d23270c941))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x41990644189060) (.leaf 0x1ff1)) (.leaf 0x4e9d16b)) (.fork (.leaf 0x54049c3)
      (.leaf 0xd8c3608d78))) (.fork (.fork (.leaf 0x2f2c087) (.leaf 0x2e6759ed661)) (.fork
      (.leaf 0xd87) (.leaf 0x248b91b522441ec161)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d867611d827601d7e) (.leaf 0x21ab)) (.leaf 0x1d6f4e5d315)) (.fork (.leaf 0x45f4bdf)
      (.leaf 0x160055814c))) (.fork (.fork (.leaf 0x1ec304ec0d7) (.leaf 0x2b9786f618b)) (.fork
      (.leaf 0x148d) (.leaf 0x1d0b57995e04cd13164c50c2f2f500e9032c085)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f2cbc5) (.leaf 0x1fe1)) (.leaf 0xb92d0c7)) (.fork
      (.leaf 0x43249c3) (.leaf 0x57d148c4c90953))) (.fork (.fork (.fork
      (.leaf 0x2b82ae02b7eadf2b7a) (.leaf 0x2039)) (.leaf 0x57dd5ed)) (.fork (.leaf 0x8684c2f)
      (.leaf 0x248891fa474)))) (.fork (.fork (.fork (.fork (.leaf 0x594d651) (.leaf 0x161))
      (.leaf 0x54453a9)) (.fork (.leaf 0xae0c9c3) (.leaf 0x7589d58753893a))) (.fork (.fork
      (.leaf 0x161503f4099) (.leaf 0x2e63814e035)) (.fork (.leaf 0x91bcdf1) (.leaf 0x48440cd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x487921c4869218) (.leaf 0x1331)) (.leaf 0x1d1b))
      (.fork (.leaf 0x743c941) (.leaf 0x8159eee76190de))) (.fork (.fork (.leaf 0x4354159)
      (.leaf 0x245d7555d1f)) (.fork (.leaf 0x1513) (.leaf 0x4e711660584087)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2042810203e80f203a) (.leaf 0x15e1)) (.leaf 0x21bd4ebd335)) (.fork
      (.leaf 0x57acbdf) (.leaf 0x8c823168c30c32))) (.fork (.fork (.leaf 0x218f04ec0e9)
      (.leaf 0x91b6459)) (.fork (.leaf 0x75bd0c7) (.leaf 0xae4814f))))))

/-- A part of `db7_25`. -/
def db7_25_9 : Bank ℕ :=
  .fork db7_25_7 db7_25_8

/-- A part of `db7_25`. -/
def db7_25_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e8)
      (.leaf 0x2b82922a466918a45886fa18c861120f432d0704190ddc30f8c2e)) (.leaf 0x21a7431d063))
      (.fork (.leaf 0x247505340fd) (.leaf 0x2e5591fe46d))) (.fork (.fork (.fork (.leaf 0x86c61af)
      (.leaf 0x93c)) (.leaf 0x4e9d39b)) (.fork (.leaf 0x7434c2f) (.leaf 0x16005261330)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4e1d381) (.leaf 0x2ce3)) (.leaf 0x863d21b)) (.fork
      (.leaf 0x7f84955) (.leaf 0x24648bf21944870de3))) (.fork (.fork (.leaf 0x133103a4085)
      (.leaf 0x24577adde85)) (.fork (.leaf 0x761cd79) (.leaf 0x4ca52110534085))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3770dda3760dd6) (.leaf 0x1d0b)) (.leaf 0x1379485516b)) (.fork
      (.leaf 0x4e9c9d7) (.leaf 0x167854413a843609d3))) (.fork (.fork (.leaf 0x25540e1)
      (.leaf 0x2b8359a564b)) (.fork (.leaf 0x2ce7) (.leaf 0x248d917521141ec14c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1d687599d647589d60) (.leaf 0x1169)) (.leaf 0x1d1f4d1d315)) (.fork
      (.leaf 0x41e4c43) (.leaf 0x246c918a45841dcc3e))) (.fork (.fork (.leaf 0x1d6d05340cb)
      (.leaf 0x2b8186a618b)) (.fork (.leaf 0x131b) (.leaf 0x2b93432c12f03a40cb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x270c9c1) (.leaf 0xde)) (.leaf 0xae550df)) (.fork
      (.leaf 0x9d1) (.leaf 0x117e45d116a))) (.fork (.fork (.fork (.leaf 0x922e489) (.leaf 0x246f))
      (.leaf 0x1d7159ad5e7)) (.fork (.leaf 0x861cc29) (.leaf 0x2e4ab3890c9)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1606581160258015fe) (.leaf 0xfc)) (.leaf 0xb945229)) (.fork (.leaf 0x2455)
      (.leaf 0x53e14ee5390bd4))) (.fork (.fork (.leaf 0x15eb035c099) (.leaf 0x2b958156023)) (.fork
      (.leaf 0x2315) (.leaf 0x41e80eb))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x484520f)
      (.leaf 0x84)) (.leaf 0x59a517f)) (.fork (.leaf 0x59f49d7) (.leaf 0x80f9ed675b90c6))) (.fork
      (.fork (.leaf 0x419c0eb) (.leaf 0x21a175a5d0b)) (.fork (.leaf 0x13ab)
      (.leaf 0x91b5ff34844955058c14d)))) (.fork (.fork (.fork (.fork (.leaf 0x809601f)
      (.leaf 0x139a)) (.leaf 0x218d4ded335)) (.fork (.leaf 0x4ea4bc5) (.leaf 0x815a04c8108d8c)))
      (.fork (.fork (.leaf 0x3cc0e9) (.leaf 0x91fe317)) (.fork (.leaf 0x742d063)
      (.leaf 0x13ae4e64085))))))

/-- A part of `db7_25`. -/
def db7_25_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x588160) (.leaf 0xf4)) (.leaf 0x919507b))
      (.fork (.leaf 0x2ce3053413b) (.leaf 0xb936ce5))) (.fork (.fork (.fork (.leaf 0x8c9e321)
      (.leaf 0x1ed6)) (.leaf 0x2cf354154ef)) (.fork (.leaf 0x7facc43) (.leaf 0x13444ce9330))))
      (.fork (.fork (.fork (.fork (.leaf 0x53854df) (.leaf 0x91d8c43)) (.leaf 0x91c5229)) (.fork
      (.leaf 0x2057274c955) (.leaf 0x14204e012e))) (.fork (.fork (.leaf 0x13a90584085)
      (.leaf 0x7fb5fe3)) (.fork (.leaf 0x815cd8d) (.leaf 0xde7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x432d0c7) (.leaf 0x1328)) (.leaf 0x526516f)) (.fork (.leaf 0x579c941)
      (.leaf 0x7fa9e827468c41))) (.fork (.fork (.leaf 0x30e40f5) (.leaf 0x7f6dd0b)) (.fork
      (.leaf 0x4c64d79) (.leaf 0x917521141ec160)))) (.fork (.fork (.fork (.fork (.leaf 0x7b35ecb)
      (.leaf 0x116a)) (.leaf 0x1d834ebd319)) (.fork (.leaf 0x4c94bc7) (.leaf 0x4e9939c4e49169)))
      (.fork (.fork (.leaf 0x1fe303cc0df) (.leaf 0x2ce58696191)) (.fork (.leaf 0x15ef)
      (.leaf 0x245c9169d0a4cc132a4c913184c491743608bde2f5094004bc0e9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x30acc29) (.leaf 0x954)) (.leaf 0x437d0cb)) (.fork
      (.leaf 0x4c5c941) (.leaf 0x58314a44cf106c))) (.fork (.fork (.leaf 0xae5eb95)
      (.leaf 0x203f599d5f9)) (.fork (.leaf 0x91b4c3f) (.leaf 0x158)))) (.fork (.fork (.fork (.fork
      (.leaf 0x167e59f167a59e1676) (.leaf 0x133a)) (.leaf 0x597538d)) (.fork (.leaf 0xb38c9c3)
      (.leaf 0x7b31ec27ae0946))) (.fork (.fork (.leaf 0x3540cb) (.leaf 0x8c361a5)) (.fork
      (.leaf 0xae5cddd) (.leaf 0x2b93275812f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13184c593144c49310) (.leaf 0x248a4328c43)) (.leaf 0x1fd7)) (.fork
      (.leaf 0x1d6f270c941) (.leaf 0x4d1933c4cc9166))) (.fork (.fork (.leaf 0x45fc09b)
      (.leaf 0x247775bdd1f)) (.fork (.leaf 0x741cd79) (.leaf 0x107a35e4940)))) (.fork (.fork (.fork
      (.fork (.leaf 0x815e055) (.leaf 0x2b7e)) (.leaf 0x24774e5d347)) (.fork (.leaf 0x160330bcbdf)
      (.leaf 0x2b94ae2ab80483cdda))) (.fork (.fork (.leaf 0x21b105640eb) (.leaf 0x2b8d920645d))
      (.fork (.leaf 0x7a2d07b) (.leaf 0x2b7fadf164648a517f270c14d))))))

/-- A part of `db7_25`. -/
def db7_25_12 : Bank ℕ :=
  .fork db7_25_10 db7_25_11

/-- A part of `db7_25`. -/
def db7_25_13 : Bank ℕ :=
  .fork db7_25_9 db7_25_12

/-- A part of `db7_25`. -/
def db7_25_14 : Bank ℕ :=
  .fork db7_25_6 db7_25_13

/-- A part of `db7_25`. -/
def db7_25_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24008e) (.leaf 0x4bc0e9032c085))
      (.leaf 0x41ed067)) (.fork (.leaf 0x22ef04bc0f3) (.leaf 0x2b8f922e45d))) (.fork (.fork (.fork
      (.leaf 0x865e195) (.leaf 0x93f)) (.leaf 0x248d4ebd349)) (.fork (.leaf 0x5984bdf)
      (.leaf 0x2cfcb3cace84864de4)))) (.fork (.fork (.fork (.fork (.leaf 0x4cf533b) (.leaf 0x10c7))
      (.leaf 0x8085211)) (.fork (.leaf 0x7a14945) (.leaf 0x5869610581917e))) (.fork (.fork
      (.leaf 0x48a4145) (.leaf 0x2e5375c5d67)) (.fork (.leaf 0x7484d79)
      (.leaf 0x1ff37f715e0520534a41e8c432f7893c037c0cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35e0d7635d0d72) (.leaf 0x132b)) (.leaf 0x4c9516b)) (.fork (.leaf 0x132f)
      (.leaf 0x59194de4dd8dd6))) (.fork (.fork (.leaf 0x2e52b942e4eb932e4a) (.leaf 0x205759fd5f9))
      (.fork (.leaf 0x91dcc3f) (.leaf 0xb3f2cf2b3a121e4870de4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d227481d1e7471d1a) (.leaf 0x9d7)) (.leaf 0x4ca5315)) (.fork (.leaf 0xb9349bd)
      (.leaf 0x80e202e8090954))) (.fork (.fork (.leaf 0x1d0703a40cd) (.leaf 0x917618d)) (.fork
      (.leaf 0xb974df1)
      (.leaf 0xae4eb838635d0b59f167859a966259196004eb13a64c6131605840e9032c085)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2550952254094e) (.leaf 0x1071)) (.leaf 0x2477432d07b))
      (.fork (.leaf 0x2e610584143) (.leaf 0xb99ee53))) (.fork (.fork (.fork
      (.leaf 0x247091ba46c91aa468) (.leaf 0xddd)) (.leaf 0x57f55e9)) (.fork (.leaf 0x201d)
      (.leaf 0x22f68638de5)))) (.fork (.fork (.fork (.fork (.leaf 0x15165451512544150e)
      (.leaf 0xc42)) (.leaf 0xae3d215)) (.fork (.leaf 0x2199) (.leaf 0x12284879214))) (.fork (.fork
      (.leaf 0x147b032c08f) (.leaf 0x2477810dff3)) (.fork (.leaf 0x867cdf1)
      (.leaf 0x2b928675211419c9d7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x45a91684599164)
      (.leaf 0x1167)) (.leaf 0x57f517f)) (.fork (.leaf 0x15ff) (.leaf 0x8091ebc7551214))) (.fork
      (.fork (.leaf 0x360c0d7) (.leaf 0x814dd83)) (.fork (.leaf 0x4cb4d8d) (.leaf 0x245d484507b))))
      (.fork (.fork (.fork (.fork (.leaf 0x7badee9) (.leaf 0x21a8)) (.leaf 0x20254ded32b)) (.fork
      (.leaf 0x133330bcbcb) (.leaf 0x7601d7675b0d72))) (.fork (.fork (.leaf 0x201f04bc0df)
      (.leaf 0x2e6386ee19d)) (.fork (.leaf 0x598d0cb) (.leaf 0x1d0d4d2932b4c54c38032c085))))))

/-- A part of `db7_25`. -/
def db7_25_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c012e) (.leaf 0x432c0eb))
      (.leaf 0x21b54345067)) (.fork (.leaf 0x514131) (.leaf 0xb396b7d))) (.fork (.fork (.fork
      (.leaf 0x8bce2ef) (.leaf 0x1d51)) (.leaf 0x59e5511)) (.fork (.leaf 0x1d61)
      (.leaf 0x15ea5780bdd)))) (.fork (.fork (.fork (.fork (.leaf 0x13ae4eb13aa4ea13a6)
      (.leaf 0x2e51)) (.leaf 0x9165211)) (.fork (.leaf 0x7fac955) (.leaf 0x91da30e86989be))) (.fork
      (.fork (.leaf 0x138304ec087) (.leaf 0x2b937badeb9)) (.fork (.leaf 0x7facd8d)
      (.leaf 0x247091b2468916202a7b09d6241dcde630f80cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x37c4deb) (.leaf 0x1fe7)) (.leaf 0x4ebd169)) (.fork (.leaf 0x51fc941)
      (.leaf 0x9542528940))) (.fork (.fork (.leaf 0x275c163) (.leaf 0x2b9759ed64d)) (.fork
      (.leaf 0x2e5f) (.leaf 0x923645d484507b)))) (.fork (.fork (.fork (.fork (.leaf 0x75f5d77)
      (.leaf 0x1399)) (.leaf 0x1d674e3d319)) (.fork (.leaf 0x45acbc9) (.leaf 0xb92ace2ade90c9)))
      (.fork (.fork (.leaf 0x1e8503f40d5) (.leaf 0x2b9586fe18b)) (.fork (.leaf 0x147d)
      (.leaf 0x245c9169066419094104bc0f5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f28bc82f18bc4) (.leaf 0x1fd9)) (.leaf 0xb3f50df)) (.fork (.leaf 0x3634953)
      (.leaf 0x57814784c4093f))) (.fork (.fork (.fork (.leaf 0x923e48b) (.leaf 0x2033))
      (.leaf 0x1d8559ed5e1)) (.fork (.leaf 0x8674c2b) (.leaf 0x2050811a03c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x164c59296485919644) (.leaf 0x2043)) (.leaf 0xb995229)) (.fork
      (.leaf 0xadfc9bf) (.leaf 0x59816565930bde))) (.fork (.fork (.leaf 0x160103a4099)
      (.leaf 0x2e538106037)) (.fork (.leaf 0x91a4df1) (.leaf 0x121105840cb))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4855213) (.leaf 0x139d)) (.leaf 0x1d11)) (.fork
      (.leaf 0x741c941) (.leaf 0x8149eea76090da))) (.fork (.fork (.leaf 0x432c14f)
      (.leaf 0x24597545d1f)) (.fork (.leaf 0x14fb) (.leaf 0x91dd5f84cc9166310c955058414d03a4085))))
      (.fork (.fork (.fork (.fork (.leaf 0x203880da03480ca030) (.leaf 0x9b)) (.leaf 0x21a74e6d337))
      (.fork (.leaf 0x579cbdf) (.leaf 0x86fa1b486a8c2e))) (.fork (.fork (.leaf 0x218704bc0e9)
      (.leaf 0x9186457)) (.fork (.leaf 0x748d07b) (.leaf 0x2b92599d17f2f68bca053412f0264085))))))

/-- A part of `db7_25`. -/
def db7_25_17 : Bank ℕ :=
  .fork db7_25_15 db7_25_16

/-- A part of `db7_25`. -/
def db7_25_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3800de)
      (.leaf 0x2b9286fa18c8611214437c0e9)) (.leaf 0x867d067)) (.fork (.leaf 0x246104e40fd)
      (.leaf 0x2e5391ee46d))) (.fork (.fork (.fork (.leaf 0x21b486ca1b086ba1ac) (.leaf 0x15fc))
      (.leaf 0x4e9d399)) (.fork (.leaf 0x741cc2f) (.leaf 0x4c90953)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4e0d381) (.leaf 0x2b81)) (.leaf 0x861d20f)) (.fork (.leaf 0x7f7c955)
      (.leaf 0x91522ec8610ddb))) (.fork (.fork (.leaf 0x13250384085) (.leaf 0x7fb5e85)) (.fork
      (.leaf 0x760cd75) (.leaf 0x1329484414d037c085))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3634d89) (.leaf 0x1feb)) (.leaf 0x137d4855167)) (.fork (.leaf 0x4e649c3)
      (.leaf 0x59694f24e28dea))) (.fork (.fork (.leaf 0x252c0d7) (.leaf 0x2b7f599d649)) (.fork
      (.leaf 0x2b91) (.leaf 0x923645d743521141ec14c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x757dd59) (.leaf 0x9c2)) (.leaf 0x1d0b4cdd319)) (.fork (.leaf 0x4194c2f)
      (.leaf 0x866218e8611065))) (.fork (.fork (.leaf 0x1d63050c0cb) (.leaf 0x868618d)) (.fork
      (.leaf 0x1311) (.leaf 0xae4d0cb04bc0e9037c0cb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x270c9bf) (.leaf 0x1d07)) (.leaf 0xae3d0df)) (.fork (.leaf 0xc3d)
      (.leaf 0x117a45c1166))) (.fork (.fork (.fork (.leaf 0x248e923248a9222486) (.leaf 0x12f))
      (.leaf 0x1d6959755e9)) (.fork (.leaf 0x310cc2f) (.leaf 0x218e8611065)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15fc57e95f857d95f4) (.leaf 0x2476)) (.leaf 0xb92d229)) (.fork (.leaf 0x22f1)
      (.leaf 0x53d14ea5380bd0))) (.fork (.fork (.leaf 0x15e3032c099) (.leaf 0x80d6021)) (.fork
      (.leaf 0x8bccddd) (.leaf 0x2b9248440e9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4851212484120e) (.leaf 0x1ff2)) (.leaf 0x165d48a517f)) (.fork (.leaf 0x59a49c3)
      (.leaf 0x80f1ed475b10c4))) (.fork (.fork (.leaf 0x37c4145) (.leaf 0x219d7595d0b)) (.fork
      (.leaf 0x1393) (.leaf 0x484507b)))) (.fork (.fork (.fork (.fork (.leaf 0x2024808a020807a01c)
      (.leaf 0xbde)) (.leaf 0x218b4ded335)) (.fork (.leaf 0x4e6cbcb) (.leaf 0x814a04880f8d88)))
      (.fork (.fork (.leaf 0x205105840df) (.leaf 0x91762ed)) (.fork (.leaf 0x741d067)
      (.leaf 0x59f167a4ebd3960264085))))))

/-- A part of `db7_25`. -/
def db7_25_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x560156) (.leaf 0xcb)) (.leaf 0x916d07b))
      (.fork (.leaf 0x2ce50534139) (.leaf 0xae4eb7f))) (.fork (.fork (.fork (.leaf 0x8c8e321)
      (.leaf 0x1d6f)) (.leaf 0x22f553854a9)) (.fork (.leaf 0x7f74c2f) (.leaf 0x203c7b51d6c))))
      (.fork (.fork (.fork (.fork (.leaf 0x527d499) (.leaf 0x1395)) (.leaf 0x91b5225)) (.fork
      (.leaf 0x2053275c955) (.leaf 0x923a32686f89d6))) (.fork (.fork (.leaf 0x13a7058c085)
      (.leaf 0x21bd8155fdf)) (.fork (.leaf 0x203537c4d8d) (.leaf 0x13a))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x43290c843190c4) (.leaf 0x1fda)) (.leaf 0x51e5175)) (.fork
      (.leaf 0x5784941) (.leaf 0x7f59e6e7418c2d))) (.fork (.fork (.leaf 0x30bc0eb)
      (.leaf 0x7a15d1d)) (.fork (.leaf 0x4c54d75) (.leaf 0x917521141ec954)))) (.fork (.fork (.fork
      (.fork (.leaf 0x7af5eb7) (.leaf 0x203f)) (.leaf 0x1d854ebd317)) (.fork (.leaf 0x4c5cbcb)
      (.leaf 0x10de43510ca))) (.fork (.fork (.leaf 0x1fe103d40df) (.leaf 0x866e191)) (.fork
      (.leaf 0x15e5) (.leaf 0x2b93250412f03a40cb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f7cbdb) (.leaf 0xd83)) (.leaf 0xb9950df)) (.fork (.leaf 0x1223)
      (.leaf 0x581949e4cd9066))) (.fork (.fork (.leaf 0x2b96ae52b92ae42b8e) (.leaf 0x202159355fd))
      (.fork (.leaf 0x919cc43) (.leaf 0x157)))) (.fork (.fork (.fork (.fork
      (.leaf 0x166a59a16665991662) (.leaf 0x162)) (.leaf 0x57e5329)) (.fork (.leaf 0xae5c9d7)
      (.leaf 0x7b29ec07ad8944))) (.fork (.fork (.leaf 0x16790584099) (.leaf 0x8bbe187)) (.fork
      (.leaf 0xae4cdd9) (.leaf 0x2b7e058012f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x48a5225) (.leaf 0x14a5)) (.leaf 0x7ae5211)) (.fork (.leaf 0x7554941)
      (.leaf 0x4d1133a4cc1164))) (.fork (.fork (.leaf 0x45d4091) (.leaf 0x246d75a5d23)) (.fork
      (.leaf 0x1677) (.leaf 0x91b132948449550534085)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20568152052814204e) (.leaf 0x1335)) (.leaf 0x24594de5347)) (.fork
      (.leaf 0x160730bcbdb) (.leaf 0x923a48491e8c42))) (.fork (.fork (.leaf 0x21a505340e9)
      (.leaf 0x2b8391ee459)) (.fork (.leaf 0x7a0d07b) (.leaf 0xadfd6675971652))))))

/-- A part of `db7_25`. -/
def db7_25_20 : Bank ℕ :=
  .fork db7_25_18 db7_25_19

/-- A part of `db7_25`. -/
def db7_25_21 : Bank ℕ :=
  .fork db7_25_17 db7_25_20

/-- A part of `db7_25`. -/
def db7_25_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3300ca) (.leaf 0x270c12f03a40cb))
      (.leaf 0x862d067)) (.fork (.leaf 0x231905640f5) (.leaf 0x2b95923645d))) (.fork (.fork (.fork
      (.leaf 0x868619b) (.leaf 0x1336)) (.leaf 0x2b7f4e6d37d)) (.fork (.leaf 0x598cbdf)
      (.leaf 0xb97ae54b929227)))) (.fork (.fork (.fork (.fork (.leaf 0x134a4d213464d11342)
      (.leaf 0x1663)) (.leaf 0x80e5229)) (.fork (.leaf 0x1eef275c947)
      (.leaf 0x24568bba1864838dd9))) (.fork (.fork (.leaf 0x26c087) (.leaf 0x2e5d75e5d69)) (.fork
      (.leaf 0x1d553764d79) (.leaf 0x7f79fdc7439d0631080df))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x35e4d75) (.leaf 0x1fdf)) (.leaf 0x4d2d16b)) (.fork (.leaf 0x1375)
      (.leaf 0x59314e44df0ddc))) (.fork (.fork (.leaf 0x2e66b992e62b982e5e) (.leaf 0x218d592d605))
      (.fork (.leaf 0x2b7b) (.leaf 0x8bd56484d0121145fd16841c0dd8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7545d4f) (.leaf 0x133d)) (.leaf 0x1d0f4cdd315)) (.fork (.leaf 0xbd9)
      (.leaf 0x219e865218a418cc2c))) (.fork (.fork (.leaf 0x1d1d03f40cb) (.leaf 0x91c61a1)) (.fork
      (.leaf 0x1165) (.leaf 0x2b93432c94104bc0e9037c0cb)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2554951) (.leaf 0xd79)) (.leaf 0xae050cb)) (.fork (.leaf 0x58c14f)
      (.leaf 0x980238084))) (.fork (.fork (.fork (.leaf 0x920647f) (.leaf 0x164d))
      (.leaf 0x1d53592d5e9)) (.fork (.leaf 0x203b) (.leaf 0x165a5941646)))) (.fork (.fork (.fork
      (.fork (.leaf 0x15e857995e457895e0) (.leaf 0x2469)) (.leaf 0xb38d21b)) (.fork
      (.leaf 0x86ec9d3) (.leaf 0x4e313824de0bc6))) (.fork (.fork (.leaf 0x14eb04ec091)
      (.leaf 0x248d8155ff3)) (.fork (.leaf 0x21ad) (.leaf 0x12110534085))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x45f917c45e9178) (.leaf 0x1fed)) (.leaf 0x584517f)) (.fork
      (.leaf 0x1659) (.leaf 0x80c9eca7589222))) (.fork (.fork (.leaf 0x3774131)
      (.leaf 0x218d754dd0d)) (.fork (.leaf 0x4df4ddd) (.leaf 0x80e202e7ad9d64756920e255094a))))
      (.fork (.fork (.fork (.fork (.leaf 0x1fe87f99fe47f89fe0) (.leaf 0x2040))
      (.leaf 0x20434e6d329)) (.fork (.leaf 0x4e44bcb) (.leaf 0x7619d7c75c8d78))) (.fork (.fork
      (.leaf 0x2033050c0df) (.leaf 0x2e6786ee1a1)) (.fork (.leaf 0x59ad0cb)
      (.leaf 0x139a4e61315432cbdf032c085))))))

/-- A part of `db7_25`. -/
def db7_25_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0xe8))
      (.leaf 0x21bb437d067)) (.fork (.leaf 0x2b93058c131) (.leaf 0xb98eb93))) (.fork (.fork (.fork
      (.leaf 0x8c4e30d) (.leaf 0x1481)) (.leaf 0x1d0d526d479)) (.fork (.leaf 0x1d7f)
      (.leaf 0x1fea7a08c41)))) (.fork (.fork (.fork (.fork (.leaf 0x520547f) (.leaf 0x21a5))
      (.leaf 0x918d21b)) (.fork (.leaf 0x80ac951) (.leaf 0x922232086e09d0))) (.fork (.fork
      (.leaf 0x13950534085) (.leaf 0x7fcdfdf)) (.fork (.leaf 0x20213774d8d)
      (.leaf 0x1211053413b0384085))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x419d063)
      (.leaf 0x2057)) (.leaf 0x4eb516b)) (.fork (.leaf 0x543c9d7) (.leaf 0x4c9131a4c40bc9))) (.fork
      (.fork (.leaf 0x2f54091) (.leaf 0x59ed667)) (.fork (.leaf 0x10c5)
      (.leaf 0x245d484507b3770954)))) (.fork (.fork (.fork (.fork (.leaf 0x1e8a7a21e867a11e82)
      (.leaf 0x2b83)) (.leaf 0x1d6f4e6d319)) (.fork (.leaf 0x45fcbdd) (.leaf 0x9d627309c2))) (.fork
      (.fork (.leaf 0x1ecd05140d7) (.leaf 0x2b9386fe18d)) (.fork (.leaf 0x543d0df)
      (.leaf 0xae4c941050c12f03a40cb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f4cbd1) (.leaf 0xd6)) (.leaf 0xb92d0cb)) (.fork (.leaf 0x437c9d5)
      (.leaf 0x58014984cc1060))) (.fork (.fork (.fork (.leaf 0xae06b7d) (.leaf 0x0))
      (.leaf 0x1ed5599d5eb)) (.fork (.leaf 0x86acc2f) (.leaf 0xae39213)))) (.fork (.fork (.fork
      (.fork (.leaf 0x595d651) (.leaf 0x1345)) (.leaf 0x5785319)) (.fork (.leaf 0xae3c9d7)
      (.leaf 0x7591d5a754093c))) (.fork (.fork (.leaf 0x164704bc099) (.leaf 0x2e67815e035)) (.fork
      (.leaf 0x2473) (.leaf 0x48440e9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x487521b)
      (.leaf 0x90)) (.leaf 0x1e6f)) (.fork (.leaf 0x745493d) (.leaf 0xc4230e0c2e))) (.fork (.fork
      (.leaf 0x437c163) (.leaf 0x2463756dd1f)) (.fork (.leaf 0x578cd73)
      (.leaf 0x246d7fcd211255414d)))) (.fork (.fork (.fork (.fork (.leaf 0x8126047) (.leaf 0x15e7))
      (.leaf 0x21bb4ebd337)) (.fork (.leaf 0x57c4bdf) (.leaf 0x922247e91d0c3c))) (.fork (.fork
      (.leaf 0x219104e40e9) (.leaf 0x91c645d)) (.fork (.leaf 0x75cd0cb)
      (.leaf 0x45ac9d704bc0e9032c085))))))

/-- A part of `db7_25`. -/
def db7_25_24 : Bank ℕ :=
  .fork db7_25_22 db7_25_23

/-- A part of `db7_25`. -/
def db7_25_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d00f2) (.leaf 0x3a40cb))
      (.leaf 0x21ab432d063)) (.fork (.leaf 0x248905840fd) (.leaf 0x2e63922e46d))) (.fork (.fork
      (.fork (.leaf 0x21be86f21ba86e21b6) (.leaf 0x1317)) (.leaf 0x4ebd39b)) (.fork
      (.leaf 0x7484c43) (.leaf 0x16465379376)))) (.fork (.fork (.fork (.fork
      (.leaf 0x13904e3938c4e29388) (.leaf 0x2ce9)) (.leaf 0x8bb520f)) (.fork (.leaf 0x7fa4955)
      (.leaf 0x917a2f68638de5))) (.fork (.fork (.leaf 0x134503f4085) (.leaf 0x24617b05e85)) (.fork
      (.leaf 0x7f74d8d) (.leaf 0x1d0b4844d79310893c03a40cb))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3798de43788de0) (.leaf 0x132d)) (.leaf 0x138d48a516b)) (.fork (.leaf 0x4eb49d7)
      (.leaf 0xde03500ca))) (.fork (.fork (.leaf 0x270c14f) (.leaf 0x2b83599d64d)) (.fork
      (.leaf 0x2e4f) (.leaf 0x2b9481520507ad92113768d82275c955)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d7275c1d6e75b1d6a) (.leaf 0x1346)) (.leaf 0x1d234d2d315)) (.fork (.leaf 0x41ecc41)
      (.leaf 0x2e4cb392b7c431c9bc))) (.fork (.fork (.leaf 0x1d8105840cb) (.leaf 0x2b8b86ce18b))
      (.fork (.leaf 0x1327) (.leaf 0x21a08679d507539d0b24f014303a40cb)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x27589d427489d0) (.leaf 0xd77)) (.leaf 0xb38d0cb)) (.fork
      (.leaf 0x35e493f) (.leaf 0x15e651f931635d893d))) (.fork (.fork (.fork (.leaf 0x9236489)
      (.leaf 0x142)) (.leaf 0x1d7159a55e9)) (.fork (.leaf 0x863cc2f) (.leaf 0x13a64e71169))))
      (.fork (.fork (.fork (.fork (.leaf 0x580d601) (.leaf 0x107b)) (.leaf 0xb955229)) (.fork
      (.leaf 0x245f) (.leaf 0x59696505918bd8))) (.fork (.fork (.leaf 0x15ed0354099)
      (.leaf 0x2b958156025)) (.fork (.leaf 0x916cddd) (.leaf 0x4844131))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x485520f) (.leaf 0xc41)) (.leaf 0x59f517f)) (.fork (.leaf 0x2554941)
      (.leaf 0x8109eda75c90ca))) (.fork (.fork (.leaf 0x41c40f5) (.leaf 0x219f75a5d0d)) (.fork
      (.leaf 0x5204d79) (.leaf 0x1fd8742c955)))) (.fork (.fork (.fork (.fork (.leaf 0x80ae029)
      (.leaf 0x2b7d)) (.leaf 0x218d4de5337)) (.fork (.leaf 0x57a4bdd) (.leaf 0x86e21ae8690c28)))
      (.fork (.fork (.leaf 0x3fc0eb) (.leaf 0x2cf38c6e2fd)) (.fork (.leaf 0x743d067)
      (.leaf 0x4eb93a6275c085))))))

/-- A part of `db7_25`. -/
def db7_25_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250093e24f093a) (.leaf 0xcc))
      (.leaf 0x91a507b)) (.fork (.leaf 0x2e4d0534143) (.leaf 0xb95ee4d))) (.fork (.fork (.fork
      (.leaf 0x245c916a458915a454) (.leaf 0x1eb9)) (.leaf 0x2cf3542d4ef)) (.fork (.leaf 0x7fc4c43)
      (.leaf 0x7418d77)))) (.fork (.fork (.fork (.fork (.leaf 0x53954df) (.leaf 0x248b))
      (.leaf 0x4895211)) (.fork (.leaf 0x2189) (.leaf 0xdf03798ddc))) (.fork (.fork
      (.leaf 0x13a70584087) (.leaf 0x246380bdff3)) (.fork (.leaf 0x8614ddd) (.leaf 0x121f)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x437d0d9) (.leaf 0x1fe2)) (.leaf 0x578d179))
      (.fork (.leaf 0x57ac947) (.leaf 0x8079eb6753920e))) (.fork (.fork (.leaf 0x310c0ff)
      (.leaf 0x7fcdd23)) (.fork (.leaf 0x4c94d8d)
      (.leaf 0x2b92ae3a48a9222052814107b3620c3e255414d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7b5ded5) (.leaf 0xbcb)) (.leaf 0x1fdb4ccd329)) (.fork (.leaf 0x4c94bcb)
      (.leaf 0x1514542950045c4bd2))) (.fork (.fork (.leaf 0x1feb03fc0df) (.leaf 0x2e53869e1a1))
      (.fork (.leaf 0x15f5) (.leaf 0xae4c12f03a40cb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3108c4030f8c3c) (.leaf 0xd8c)) (.leaf 0x45fd16b)) (.fork (.leaf 0x4c94955)
      (.leaf 0x58414a84d01070))) (.fork (.fork (.leaf 0x2ceab3a2ce6b392ce2) (.leaf 0x2043599d5fd))
      (.fork (.leaf 0x91a4c43) (.leaf 0x9cd)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1d0e7431d0a7421d06) (.leaf 0x1063)) (.leaf 0x599d397)) (.fork (.leaf 0xb3ac9c3)
      (.leaf 0x80ca028807894e))) (.fork (.fork (.leaf 0x3840cd) (.leaf 0x8c861b9)) (.fork
      (.leaf 0xb394de1) (.leaf 0x742d316051412f03a40df032c09b))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x132c4ca93284c99324) (.leaf 0x92290ca)) (.leaf 0x1fe5)) (.fork
      (.leaf 0x1d85275c93f) (.leaf 0x4d293404cd916a))) (.fork (.fork (.leaf 0x4854131)
      (.leaf 0x247775cdd23)) (.fork (.leaf 0x7434d79) (.leaf 0x57e95f8037c087)))) (.fork (.fork
      (.fork (.fork (.leaf 0x218c862a188861a184) (.leaf 0x2e52)) (.leaf 0x247b4e6d347)) (.fork
      (.leaf 0x161b310cbdb) (.leaf 0x2b96ae32b82483cddc))) (.fork (.fork (.leaf 0x21b905840e9)
      (.leaf 0x2b93922e459)) (.fork (.leaf 0x7fad07b) (.leaf 0xae496674e6117f04bc085))))))

/-- A part of `db7_25`. -/
def db7_25_27 : Bank ℕ :=
  .fork db7_25_25 db7_25_26

/-- A part of `db7_25`. -/
def db7_25_28 : Bank ℕ :=
  .fork db7_25_24 db7_25_27

/-- A part of `db7_25`. -/
def db7_25_29 : Bank ℕ :=
  .fork db7_25_21 db7_25_28

/-- A part of `db7_25`. -/
def db7_25_30 : Bank ℕ :=
  .fork db7_25_14 db7_25_29

/-- The clauses of the refutation of the board 7_25. -/
def db7_25 : Bank ℕ :=
  db7_25_30

end RACatalog.S4N0.RA2963
