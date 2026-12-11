/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 63c3 of $2997_{3013}$

The board of the chart 3 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db63c3.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 63c3. -/
def board63c3 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x8220882208821108, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x20c6306d6b5ad0f7, 0xf7bdef7908b59083, 0x609ad6b5ad0f78c6,
        0xde423de422d6320c, 0xad6b5ad0f78c6f7b, 0x7bdeb22c8418c131, 0xb5ad031bdef7908f,
        0xe459164182631ad6, 0xd031bde423def7bd, 0x8c6404c6422d6b5a, 0x1908f7bde318c631,
        0xa10831ad6b5ad03, 0x6318c6f7bde318c6, 0xc8b23def7bc2420c, 0x8c6f78c6f18c131a,
        0x23def7bc4f7bdef7, 0xf78c63782631916b, 0xef7bc4f7bde31bde, 0xde307c631ac845bd,
        0xbc2f7bdef78c631b, 0x98de3191645bdef7, 0xf7bde31bde31bde0, 0x6f1bdef23def7bc2,
        0xdff7fdff7cc1f78c, 0xbdef23def7bc4f7f, 0xfbfeff826f78c6f1, 0x47bdef7bc2ffbfef,
        0xf307df31bdef1bde, 0xdef7bc4f7fdff7fd, 0xbfe31bdef1bde47b, 0x7bc2ffbfeffbfe09,
        0xf1bc637bc8f7bdef, 0x4f7fdff7cc1f7fdf, 0xc637bc8f7bdef7bc, 0xbfeff826ffbfef1b,
        0x791ef7bdef7bc2ff, 0x307dff7fdf378de3, 0xef7bdef7bc4f7fdf, 0xfeffbfe378de3791,
        0xbdef7bc2ffbfe09b, 0x7fdff7bde323de31, 0xf7bc4f7cc1f7fdff, 0xef7bde323de31bde,
        0xc2ff826ffbfeffbf, 0xbde418c6f7bdef7b, 0x7dff7fdff7fdff7, 0x418c6f7bdef7bc43,
        0xeffbfeffbfef7bde, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x334000000000, 0x0, 0xcc4000000000000, 0x0, 0x8000000000000000, 0x305, 0x0, 0xc0a800, 0x0,
        0x30008c0000, 0x0, 0xc000700000000])⟩

/-- A part of `db63c3`. -/
def db63c3_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdb46d8) (.leaf 0x944))
      (.leaf 0x5b0e927481)) (.fork (.leaf 0x63ed126889) (.leaf 0xb6c5b5ada96d0))) (.fork (.fork
      (.leaf 0x2def6f1) (.leaf 0x1a38d1733cd7b09a8)) (.fork (.leaf 0x52359cecc5)
      (.leaf 0x1a30c91c5c17a89a4)))) (.fork (.fork (.fork (.leaf 0x1bd8dea)
      (.leaf 0x15dea6345fa0cc8b9)) (.fork (.leaf 0x41255a2a6d) (.leaf 0x11728b0c4d9b789b9))) (.fork
      (.fork (.leaf 0x26fe779) (.leaf 0x94938c98047a1)) (.fork (.leaf 0x4a160baff5)
      (.leaf 0xbd44dfa2f9170770))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x135e9ab)
      (.leaf 0xbdb)) (.leaf 0xa8453d294947c6ef)) (.fork (.leaf 0x4de534296f) (.leaf 0x300d7f2929)))
      (.fork (.fork (.leaf 0x1ff4dca6db) (.leaf 0x14faa55)) (.fork (.leaf 0x646dc56e03)
      (.leaf 0x17dcb61d6d292b488932c4e6218ccc6612f394fca554d0a56911a775)))) (.fork (.fork (.fork
      (.leaf 0x8b0457a2b915a) (.leaf 0x17e6bee4509e24aaf)) (.fork (.leaf 0x4de57a2b9f)
      (.leaf 0x20ceef35682a4951c9be4be25e905074c))) (.fork (.fork (.leaf 0x382d126825)
      (.leaf 0x2a79528a6c)) (.fork (.leaf 0x60362ff141) (.leaf 0x6832954f4e78f)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x42d21610ac854) (.leaf 0xf0a703)) (.leaf 0x6886daf6cd))
      (.fork (.leaf 0x3bbd2ee945) (.leaf 0x13589a74451ff8857))) (.fork (.fork (.leaf 0x38c7c5f)
      (.leaf 0x2de96e0b66565a6ccf06)) (.fork (.leaf 0x495dbeedc5)
      (.leaf 0x22e510e7193829c04cb755222ed15c894444a16d05a82940d9e9cef877b)))) (.fork (.fork (.fork
      (.leaf 0x1e86f41) (.leaf 0x2fed6de8273879a0c9bd)) (.fork (.leaf 0x5b8d5b6aa9) (.leaf
      (words [0x7833ae1d58ea872a, 0xec82540d1e74f1e, 0x4159faaca4c32611, 0xc749d62bcf2e6f13,
      0xd0f603ab815be9])))) (.fork (.fork (.leaf 0x686cf06779) (.leaf 0x79632396ee82e)) (.fork
      (.leaf 0x4976293111) (.leaf 0x8bd256d04a7a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1782bbf) (.leaf 0x7563a61cb8e486d9)) (.fork (.leaf 0x68c53929ab)
      (.leaf 0x2def4c58bfb8d93088bc))) (.fork (.fork (.leaf 0x1dfa755) (.leaf 0x31f2f17)) (.fork
      (.leaf 0x52f5e8aef5) (.leaf 0x68fd1687a7)))) (.fork (.fork (.fork (.leaf 0x13869c24e0a70137e)
      (.leaf 0x17fabf82f2d10476a)) (.fork (.leaf 0x36bd92ec83) (.leaf 0x26c6cb5))) (.fork (.fork
      (.leaf 0x4a1516a84d) (.leaf 0x4a5a528e3345f22f1096825)) (.fork (.leaf 0x648e52325d)
      (.leaf 0xe1d))))))

/-- A part of `db63c3`. -/
def db63c3_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3bf1df0ef4778) (.leaf 0x2f61120778))
      (.leaf 0x5baeba7597)) (.fork (.leaf 0x2e252b2927) (.leaf 0x24babd5))) (.fork (.fork
      (.leaf 0x3247921) (.leaf 0x2515276931493a47510e)) (.fork (.leaf 0x6cf5a0acfb)
      (.leaf 0x127f7952b30ef2703)))) (.fork (.fork (.fork (.leaf 0x1db8eda)
      (.leaf 0x26dd3647ff373996c96d)) (.fork (.leaf 0x4a4d5d6a7d)
      (.leaf 0x1809bf756fa4fee14682ab5d3709b6))) (.fork (.fork (.leaf 0x56f4f0a753)
      (.leaf 0xaca3789994987)) (.fork (.leaf 0x5fd609b025) (.leaf 0x30053a49aa))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x154aaa3) (.leaf 0x99f)) (.leaf 0x138693738397bc77b)) (.fork
      (.leaf 0x572d386987) (.leaf 0xc06ceb66d936a))) (.fork (.fork (.leaf 0x17aa773)
      (.leaf 0x250ae2d)) (.fork (.leaf 0x719dc66e23) (.leaf 0x38d3a3f79c38657aa9c34cfa6192bc7a2))))
      (.fork (.fork (.fork (.leaf 0x24df26b) (.leaf 0xad456529050086ec)) (.fork (.leaf 0x2daebc1)
      (.leaf 0x12ee927))) (.fork (.fork (.leaf 0x207a895) (.leaf 0x942b2116d8a7d)) (.fork
      (.leaf 0x530e527239) (.leaf 0x128b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x123c91c) (.leaf 0x224110c818)) (.leaf 0x71b701b7fb)) (.fork (.leaf 0x44ad30695b)
      (.leaf 0xbf85e82ef1750b8a))) (.fork (.fork (.leaf 0x116f) (.leaf 0x5e02aa10f0760)) (.fork
      (.leaf 0x531dc6addb) (.leaf 0xd1fa95535c889)))) (.fork (.fork (.fork (.leaf 0x20a304d)
      (.leaf 0x9aa4d0256928c91f)) (.fork (.leaf 0x3c657a2b77) (.leaf 0x15c3))) (.fork (.fork
      (.leaf 0x177e879) (.leaf 0xe346d411707a0)) (.fork (.leaf 0x565626b12b)
      (.leaf 0xe2971038095b67a7))))) (.fork (.fork (.fork (.fork (.leaf 0x196ecb5)
      (.leaf 0x2b3d48689f409978c87d)) (.fork (.leaf 0x37b554aa55) (.leaf 0x577abb08bf))) (.fork
      (.fork (.leaf 0x44dcebe72f) (.leaf 0x294b15d)) (.fork (.leaf 0x5fc5e5ef11)
      (.leaf 0xc91e46a4c125c5fca9553a27a6)))) (.fork (.fork (.fork (.leaf 0x298f4c3)
      (.leaf 0x11788b73285710958)) (.fork (.leaf 0x49259a6cad) (.leaf 0xc045ff9788aac))) (.fork
      (.fork (.leaf 0x296a8b5) (.leaf 0x3b31d94ec6)) (.fork (.leaf 0x5fae71736d)
      (.leaf 0xf0665b2a054aa72b))))))

/-- A part of `db63c3`. -/
def db63c3_2 : Bank ℕ :=
  .fork db63c3_0 db63c3_1

/-- A part of `db63c3`. -/
def db63c3_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ab1d50ea4750) (.leaf 0x36a0ad7))
      (.leaf 0x644e967495)) (.fork (.leaf 0x68f517e895) (.leaf 0x112681b))) (.fork (.fork
      (.leaf 0x300b801) (.leaf 0x8b444621e10a0828)) (.fork (.leaf 0x5ad59bacd3)
      (.leaf 0x1a389d738d9c64bd45e92f40f4c7a2)))) (.fork (.fork (.fork (.leaf 0x1c46e1f)
      (.leaf 0xbc65de2e016d8927)) (.fork (.leaf 0x22d2ad9) (.leaf 0x6039c6cad74bea57904a799)))
      (.fork (.fork (.leaf 0x5234eea747) (.leaf 0x52ba2cc8a7)) (.fork (.leaf 0x4e9e0cf001)
      (.leaf 0x415cf38798))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14aaa53) (.leaf 0xa55))
      (.leaf 0x13669273c1977c75d)) (.fork (.leaf 0x526d356979) (.leaf 0x36a36f77a63cade0c944)))
      (.fork (.fork (.leaf 0x26ccf066e3) (.leaf 0x203adb1)) (.fork (.leaf 0x68d5c56e0d)
      (.leaf 0x68fd4aa8bf)))) (.fork (.fork (.fork (.leaf 0x22ff179) (.leaf 0x1a30c8c45c1e80adf))
      (.fork (.leaf 0x5305802ba7) (.leaf 0x117c833bcf9c54a554a522bcf3a72f))) (.fork (.fork
      (.leaf 0x3c350fa82d) (.leaf 0x70e2db14a8829)) (.fork (.leaf 0x71be2ff16b)
      (.leaf 0x3418f4e78f)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1126891)
      (.leaf 0x2bbd5d8)) (.leaf 0x6896fe77e5)) (.fork (.leaf 0x2002971) (.leaf 0x9cd4e4197485a)))
      (.fork (.fork (.leaf 0xefb) (.leaf 0x14b0828)) (.fork (.leaf 0x5235c0addb)
      (.leaf 0xe2c71538094aa9be)))) (.fork (.fork (.fork (.leaf 0x2006ffd)
      (.leaf 0x180ab794189c649d3)) (.fork (.leaf 0x6d255c2acd)
      (.leaf 0x1c6cc04d29674527f833c0f1c289b84db25f12f4724))) (.fork (.fork (.leaf 0x25bd0ae7fd)
      (.leaf 0xc90339d79c99e)) (.fork (.leaf 0x4dc628311b) (.leaf 0x38a5c3ea55))))) (.fork (.fork
      (.fork (.fork (.leaf 0x17bebdd) (.leaf 0x77e3bc9d9482d)) (.fork (.leaf 0x2fe55c2a41)
      (.leaf 0x1716b81))) (.fork (.fork (.leaf 0x4094eca71f) (.leaf 0x2b9f057)) (.fork
      (.leaf 0x5765e92ef9) (.leaf 0x5bca6cd36294ac9aa4d124f600aef10f275e)))) (.fork (.fork (.fork
      (.leaf 0xa45522290d484) (.leaf 0x1c68da8300d1707a0)) (.fork (.leaf 0x4025982c99)
      (.leaf 0x4d526812b491d))) (.fork (.fork (.leaf 0x4e7d15e855) (.leaf 0x26cd136783)) (.fork
      (.leaf 0x6d4e527275) (.leaf 0x139065d2b6d2e485a))))))

/-- A part of `db63c3`. -/
def db63c3_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xff87fa) (.leaf 0x45a2281118))
      (.leaf 0x71a6bb35c5)) (.fork (.leaf 0x1b7a95f) (.leaf 0x24bacb1))) (.fork (.fork
      (.leaf 0x346ba2f) (.leaf 0x13a09bc4d426012d8944)) (.fork (.leaf 0x44fdbeedbb)
      (.leaf 0xd1c443dc04a7e52aa6b92b494545721c8ef2703)))) (.fork (.fork (.fork (.leaf 0x1e44f20)
      (.leaf 0x2b34985)) (.fork (.leaf 0x530d5d6a91) (.leaf 0x717a0ce79c))) (.fork (.fork
      (.leaf 0x6014f3a76b) (.leaf 0x9bc445996ca87)) (.fork (.leaf 0x6cf609b043)
      (.leaf 0x1d81da4e48f0016d8b6838a17f2ada45aa094f4e72b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15c0ade) (.leaf 0x976)) (.leaf 0x13a49463d11c58797)) (.fork (.leaf 0x2fe69bf)
      (.leaf 0x6d4ab769b3))) (.fork (.fork (.leaf 0x1b7a72f) (.leaf 0x1e32ed3)) (.fork
      (.leaf 0x4a15e86edb) (.leaf 0x531a51117b71930052bc7a7)))) (.fork (.fork (.fork
      (.leaf 0x252f293) (.leaf 0x128293c32c1726850)) (.fork (.leaf 0x3222bd5) (.leaf 0x296abf9)))
      (.fork (.fork (.leaf 0x22e68b5) (.leaf 0x4959becbc6)) (.fork (.leaf 0x5bde52b249)
      (.leaf 0x26cd36294ac9aa490edb70fb00977884e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12e296f) (.leaf 0x13a9)) (.leaf 0x7187693b3f)) (.fork (.leaf 0x24b2969)
      (.leaf 0x341d9fa81b))) (.fork (.fork (.leaf 0x15b3) (.leaf 0x1010)) (.fork
      (.leaf 0x5b05c02ded) (.leaf 0x5e8a23111082d)))) (.fork (.fork (.fork (.leaf 0x222310f)
      (.leaf 0x24d125e8853b69954a81)) (.fork (.leaf 0x44f578ab89)
      (.leaf 0xc0749fdde4e3670a251904a724))) (.fork (.fork (.leaf 0x33cd12681b) (.leaf 0xcf1))
      (.fork (.leaf 0x5bae2eb137) (.leaf 0x714b8095b67a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x19f8cfa) (.leaf 0x15bca52457208889b)) (.fork (.leaf 0x1e0eaa9)
      (.leaf 0x301b6f08bf45f1c6ce333d39d80e5c71f))) (.fork (.fork (.leaf 0x2492761)
      (.leaf 0x9b13c0977475d)) (.fork (.leaf 0x6d55e9af2f)
      (.leaf 0x641e72138c9bc4dd996e85a42c2060ee4770)))) (.fork (.fork (.fork
      (.leaf 0x15deaee576abb15d6) (.leaf 0x2968cc3)) (.fork (.leaf 0x4d5d992cbb)
      (.leaf 0x41614da71e))) (.fork (.fork (.leaf 0x5b1511a879) (.leaf 0x49e24ed274)) (.fork
      (.leaf 0x68be74b37f) (.leaf 0x347b17f7832a48ef2747))))))

/-- A part of `db63c3`. -/
def db63c3_5 : Bank ℕ :=
  .fork db63c3_3 db63c3_4

/-- A part of `db63c3`. -/
def db63c3_6 : Bank ℕ :=
  .fork db63c3_2 db63c3_5

/-- A part of `db63c3`. -/
def db63c3_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a721) (.leaf 0x96d))
      (.leaf 0x5bce98747d)) (.fork (.leaf 0x649517a88d) (.leaf 0x68fb479a38))) (.fork (.fork
      (.leaf 0x2fe37ef) (.leaf 0x1c6ae3034155ac9be)) (.fork (.leaf 0x569d9cecc9)
      (.leaf 0xd1fa95515e72f)))) (.fork (.fork (.fork (.leaf 0x1c2ee15) (.leaf 0x87e43a20910347fb))
      (.fork (.leaf 0x2232a89) (.leaf 0x36a180eb7845fa2fb13683338cdb78bbc4282094f30760))) (.fork
      (.fork (.leaf 0x274e7a3) (.leaf 0xad340b979c889)) (.fork (.leaf 0x4e1607f001)
      (.leaf 0x6d420a271e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13869bf)
      (.leaf 0x137295f)) (.leaf 0x26a12387783761750747)) (.fork (.leaf 0x4e6d386973)
      (.leaf 0x77eaa60ea06ef))) (.fork (.fork (.leaf 0x2294f1a6d9) (.leaf 0x19aac85)) (.fork
      (.leaf 0x687dc32e0d) (.leaf 0x5bce2d11186002f7d7b0a55)))) (.fork (.fork (.fork
      (.leaf 0x22d7169) (.leaf 0x34359028ad3ca99f4ad1)) (.fork (.leaf 0x51e577aba7)
      (.leaf 0x105c81eab695ac94a4129e58e5c725))) (.fork (.fork (.leaf 0x1d96833)
      (.leaf 0xae552ca2d5052)) (.fork (.leaf 0x648e2f7149) (.leaf 0x16e83d39e70f30766)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687d) (.leaf 0x9d44e79976a84))
      (.leaf 0x6d36ddb6d9)) (.fork (.leaf 0x3cc537294b) (.leaf 0x3cd1e5482c))) (.fork (.fork
      (.leaf 0xdc3) (.leaf 0x71b347980caee4eb20c8f4c)) (.fork (.leaf 0x4a25c52dc5)
      (.leaf 0x6869e54cac)))) (.fork (.fork (.fork (.leaf 0x7fc3fd9fe8ff2)
      (.leaf 0x1804b764171c589c7)) (.fork (.leaf 0x3202ad1)
      (.leaf 0x367b80eb6fd702b7d38e93ab7899faad14c3261104a79d3c19d58ea872a))) (.fork (.fork
      (.leaf 0x6cf4f1a783) (.leaf 0xe2f2fe515c796)) (.fork (.leaf 0x4a362eb111)
      (.leaf 0x38c3a33c8845c1e80e34715a95538099f))))) (.fork (.fork (.fork (.fork (.leaf 0x17aabcf)
      (.leaf 0x54f2a514d8807)) (.fork (.leaf 0x2e4d4f6a3f)
      (.leaf 0x2def6ebb745682b314c48bd45e228113889ab8d90f079d))) (.fork (.fork (.leaf 0x1e9a7a5)
      (.leaf 0x26d7001)) (.fork (.leaf 0x56bde42efd) (.leaf 0xe337102f3d33c829)))) (.fork (.fork
      (.fork (.leaf 0x274739f) (.leaf 0x3444bdd)) (.fork (.leaf 0x3b45942c8d) (.leaf 0x2b36ccf)))
      (.fork (.fork (.leaf 0x4d950ea857) (.leaf 0x38c5a32ae94e8a0b2f42)) (.fork
      (.leaf 0x68f652b26d) (.leaf 0x1045))))))

/-- A part of `db63c3`. -/
def db63c3_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf32797)
      (.leaf 0x49a97b4bd844b2251120825)) (.leaf 0x6036bbb5a3)) (.fork (.leaf 0x2fe5392929)
      (.leaf 0x2742bf9))) (.fork (.fork (.leaf 0x3443a1b) (.leaf 0x6d2b2356eaa5d4a2a2e4e2a)) (.fork
      (.leaf 0x3fd5b8adb1) (.leaf 0x1a34d1968a22eae16706ab594f899e4ada2b9128886416a08903477e))))
      (.fork (.fork (.fork (.leaf 0x7843c19e08f02) (.leaf 0x1488a3f3769984979)) (.fork
      (.leaf 0x4e7d5bea85) (.leaf 0x15c8ae15702b7d06770f3851bcacb46562b5d3709b64bea5950f272b)))
      (.fork (.fork (.leaf 0x5b7cf1e75d) (.leaf 0x5ffa0ac9c7)) (.fork (.leaf 0x68a60a703d)
      (.leaf 0x2ba4e2c6dda6a916a7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x159aacb)
      (.leaf 0x1150)) (.leaf 0x139493e3cd1c3878d)) (.fork (.leaf 0x2dae9b9)
      (.leaf 0x3b31d70e40702))) (.fork (.fork (.leaf 0x334ceb6701) (.leaf 0x2d82e01)) (.fork
      (.leaf 0x4485de2ed3) (.leaf 0x347ebd55e5a67d16a7a7)))) (.fork (.fork (.fork (.leaf 0x250727f)
      (.leaf 0x104c82132596fe71e)) (.fork (.leaf 0x5f7d7b6bcb) (.leaf 0x22a2bd9))) (.fork (.fork
      (.leaf 0x2232859) (.leaf 0x79b)) (.fork (.leaf 0x5b364db24f) (.leaf 0xda8341114e785))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12b6959) (.leaf 0xd15e8860a103f))
      (.leaf 0x718723390f)) (.fork (.leaf 0x45ad38695f) (.leaf 0x65a2a112d8854))) (.fork (.fork
      (.leaf 0x1383) (.leaf 0xd0656b26f914c78e)) (.fork (.leaf 0x574dc56de5)
      (.leaf 0x3468f3e71938357bea554dca6a117c892444213505a7a7)))) (.fork (.fork (.fork
      (.leaf 0x20bb059) (.leaf 0x207102e7f43b1992ca67)) (.fork (.leaf 0x4045762b7f)
      (.leaf 0x4a524ff0677f93bc95a0a7e52927193849c04b7259928c945494212cf2c764))) (.fork (.fork
      (.leaf 0x323d05e81b) (.leaf 0x34159f6701)) (.fork (.leaf 0x5b662c3139)
      (.leaf 0x641b20127f93b45995ae775))))) (.fork (.fork (.fork (.fork (.leaf 0x6673331994cc8)
      (.leaf 0x291888b)) (.fork (.leaf 0x38a55c2a55) (.leaf 0x180db7bc5f20c28ba3d31e88ee071f)))
      (.fork (.fork (.leaf 0x45d4f3a72f) (.leaf 0x320315f)) (.fork (.leaf 0x6485e92f17)
      (.leaf 0x492537e72f)))) (.fork (.fork (.fork (.leaf 0x15b6ada56cab615ae)
      (.leaf 0x13ac9d132dd510970)) (.fork (.leaf 0x250acab) (.leaf 0x14a8824))) (.fork (.fork
      (.leaf 0x2b5688d) (.leaf 0x419a0c9060)) (.fork (.leaf 0x641e71f37d)
      (.leaf 0x117f7a63c1996ca55))))))

/-- A part of `db63c3`. -/
def db63c3_9 : Bank ℕ :=
  .fork db63c3_7 db63c3_8

/-- A part of `db63c3`. -/
def db63c3_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xece765) (.leaf 0x3226e02568a225050822))
      (.leaf 0x689695b499)) (.fork (.leaf 0x71a51728a5) (.leaf 0x1c62c01))) (.fork (.fork
      (.leaf 0x3213907) (.leaf 0x33f19d0cd466032b1944c84)) (.fork (.leaf 0x63e59e2ce7)
      (.leaf 0x5eca6b933e95b)))) (.fork (.fork (.fork (.leaf 0x1c6ae31)
      (.leaf 0x227d1347f536e994495b)) (.fork (.leaf 0x24baa81)
      (.leaf 0x8be45ce26f11856ba2d10ec825))) (.fork (.fork (.leaf 0x52f4f3a74d)
      (.leaf 0x9b2373996c96d)) (.fork (.leaf 0x56be07b011)
      (.leaf 0x345ce2c52aa6b93588ae4251de4eea72a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5452a2150ca84) (.leaf 0x180e)) (.leaf 0x26ed25e78b37f979c76f)) (.fork
      (.leaf 0x2b36983) (.leaf 0xcd2))) (.fork (.fork (.leaf 0x2abcece6ef) (.leaf 0x124d)) (.fork
      (.leaf 0x6d4dc66e15) (.leaf 0x457137e95b)))) (.fork (.fork (.fork (.leaf 0x12509274932495248)
      (.leaf 0x1a38c9045e1e90aeb)) (.fork (.leaf 0x575d802bb3) (.leaf 0x6d33695b48))) (.fork (.fork
      (.leaf 0x3d3d17e833) (.leaf 0x245ab9d)) (.fork (.leaf 0x4e9650b22f) (.leaf 0x8b9)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x116a8af) (.leaf 0x3231170)) (.leaf 0x6d5701b7ef))
      (.fork (.leaf 0x20a29c3) (.leaf 0x45fa2e895e))) (.fork (.fork (.leaf 0x103b)
      (.leaf 0x6582a012d0850)) (.fork (.leaf 0x52cdc42ddb)
      (.leaf 0x68e343ce3471938297b4bd852aa6ad16a8ae444a0b10368043d39e70efc77c)))) (.fork (.fork
      (.fork (.leaf 0x206b033) (.leaf 0x44b2231064805)) (.fork (.leaf 0x371572ab6d)
      (.leaf 0x14c3600a5f12f4927))) (.fork (.fork (.leaf 0x2a1d0ae807) (.leaf 0x22090f0828)) (.fork
      (.leaf 0x51ce257121) (.leaf 0x15aa8bac0c9c54e057012f495b6a594d025c10507a7))))) (.fork (.fork
      (.fork (.fork (.leaf 0x191ec8d) (.leaf 0x26b134e88a3ff1738857)) (.fork (.leaf 0x1b7aa59)
      (.leaf 0x16f7b74c5fd71495f))) (.fork (.fork (.leaf 0x4174f3a725) (.leaf 0x246b10f)) (.fork
      (.leaf 0x5bb5e86f07) (.leaf 0x22ce9bf)))) (.fork (.fork (.fork (.leaf 0xa5952c295d4ac)
      (.leaf 0xe32714320d6d8a54)) (.fork (.leaf 0x454d9e6ca3) (.leaf 0x38c9c50a54))) (.fork (.fork
      (.leaf 0x28f2879) (.leaf 0x2256b8b)) (.fork (.leaf 0x56ee717359) (.leaf 0x68e2718cb5))))))

/-- A part of `db63c3`. -/
def db63c3_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20c905c82c) (.leaf 0x1548aa2))
      (.leaf 0x643edbf6c1)) (.fork (.leaf 0x1c1a9ad) (.leaf 0x2b4ecc9))) (.fork (.fork
      (.leaf 0x1b4cda56d2368db44) (.leaf 0x199ccba)) (.fork (.leaf 0x45c5c52dbb)
      (.leaf 0x1a3f7a4b8094aa88942ba0b503677a)))) (.fork (.fork (.fork (.leaf 0x79d3ce1e6cf34)
      (.leaf 0x17e6b6740f9c1c9ab)) (.fork (.leaf 0x572d5b6a9f)
      (.leaf 0x36a9a1ed0d5fbab7d03d797270d36a9a84ada251120825))) (.fork (.fork (.leaf 0x643cf1e771)
      (.leaf 0xc874599a0cad5)) (.fork (.leaf 0x48e624310d) (.leaf 0x36ed1687a7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1728b92) (.leaf 0xf13)) (.leaf 0x27512907a438c18007a3)) (.fork
      (.leaf 0x643d37e9a1) (.leaf 0x2def6e8b705b590ec75e))) (.fork (.fork (.leaf 0x1c1a77d)
      (.leaf 0x2716f2b)) (.fork (.leaf 0x4e2de56ee5) (.leaf 0x1a3f4cfa2ed16a7a7)))) (.fork (.fork
      (.fork (.leaf 0x26d3363) (.leaf 0x15c6ade3329766752)) (.fork (.leaf 0x68c57f2bdb)
      (.leaf 0x2baec01))) (.fork (.fork (.leaf 0x49450f2851) (.leaf 0x9b13c1d77475e)) (.fork
      (.leaf 0x6006513257) (.leaf 0x1e0ed04)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4d2268934099e) (.leaf 0x17b2bd5)) (.leaf 0x85642620b90486db)) (.fork
      (.leaf 0x4a1538e965) (.leaf 0x9d64e899becb5))) (.fork (.fork (.leaf 0x180b)
      (.leaf 0x109a825)) (.fork (.leaf 0x6005c52df7) (.leaf 0x1921a604a4dc6ee34444221d05272b))))
      (.fork (.fork (.fork (.leaf 0x226f135) (.leaf 0x293148e88f3bb997ca91)) (.fork
      (.leaf 0x495578ab93) (.leaf 0x1064601299d38e9bc4d925f12f097745fa2bce9874a))) (.fork (.fork
      (.leaf 0x373d0ae825) (.leaf 0x52b197c746)) (.fork (.leaf 0x5fce2d7141)
      (.leaf 0x38a5c047a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1b88dc2)
      (.leaf 0x15d4a5e45d20b88af)) (.fork (.leaf 0x3ff550aa67) (.leaf 0x6036def17e8be4199c6c7a7)))
      (.fork (.fork (.leaf 0x250a79d) (.leaf 0x93538297b4779)) (.fork (.leaf 0x44f604afe9)
      (.leaf 0x137e72e)))) (.fork (.fork (.fork (.leaf 0x2dc36df) (.leaf 0x16f6b76334d780aa8))
      (.fork (.leaf 0x4e359facb7) (.leaf 0x24fef427793851372944))) (.fork (.fork
      (.leaf 0x5bd517a879) (.leaf 0x525292548c)) (.fork (.leaf 0x68fe75f387) (.leaf 0xf03))))))

/-- A part of `db63c3`. -/
def db63c3_12 : Bank ℕ :=
  .fork db63c3_10 db63c3_11

/-- A part of `db63c3`. -/
def db63c3_13 : Bank ℕ :=
  .fork db63c3_9 db63c3_12

/-- A part of `db63c3`. -/
def db63c3_14 : Bank ℕ :=
  .fork db63c3_6 db63c3_13

/-- A part of `db63c3`. -/
def db63c3_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe06701) (.leaf 0xefd))
      (.leaf 0x5bae96b481)) (.fork (.leaf 0x647516a88d) (.leaf 0xc076033011806))) (.fork (.fork
      (.leaf 0x17e6bf25f8afc17de) (.leaf 0x1b52da433ed5989b4)) (.fork (.leaf 0x298acc5)
      (.leaf 0x115e891)))) (.fork (.fork (.fork (.leaf 0x1c0ae03) (.leaf 0x7663ae1c80e046e3))
      (.fork (.leaf 0x41855d2a67) (.leaf 0xba6))) (.fork (.fork (.leaf 0x274679b)
      (.leaf 0xac94069774879)) (.fork (.leaf 0x4a560ceff7) (.leaf 0x290c9bf))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13729b5) (.leaf 0x9aa)) (.leaf 0x8003fd9d9471f)) (.fork
      (.leaf 0x4e2d36696d) (.leaf 0x64222fd16a829))) (.fork (.fork (.leaf 0x2224ee26db)
      (.leaf 0x172ab6d)) (.fork (.leaf 0x6475c5ae05) (.leaf 0x1a3f706a95535c7a7)))) (.fork (.fork
      (.fork (.leaf 0x8b545a22cd164) (.leaf 0x1a20c844581e60acb)) (.fork (.leaf 0x4e857f2b9f)
      (.leaf 0x51e22b8ef370c3771bb0a924dc25f12f489b4129d30e90747))) (.fork (.fork
      (.leaf 0x38a5162825) (.leaf 0x2066773)) (.fork (.leaf 0x64062bf149)
      (.leaf 0x715b8354aa7a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x43c21d90e8872) (.leaf 0x13849bc)) (.leaf 0x6d26dd76d1)) (.fork (.leaf 0x1e2294b)
      (.leaf 0x936498a21ca7b))) (.fork (.fork (.leaf 0x38dbc69) (.leaf 0x6d5343d7eeadf4e3a08cf2e))
      (.fork (.leaf 0x49d5c2adc5) (.leaf
      (words [0x89b4449e9cf1e728, 0xe68dbc682b2b1502, 0x5a223111782d3d09, 0x19574a7172889344,
      0xd]))))) (.fork (.fork (.fork (.leaf 0x1e9af49) (.leaf 0x2fe49c1)) (.fork (.leaf 0x2fcaab3)
      (.leaf 0x6cfb4375c8ae15702b7d38c833b8799faaca52ca70d30c98444a206ceac754))) (.fork (.fork
      (.leaf 0x68ccf3677f) (.leaf 0xa5632f9752746)) (.fork (.leaf 0x4a062d310f)
      (.leaf 0x1800b79b8a18029d1))))) (.fork (.fork (.fork (.fork (.leaf 0x1796bc7)
      (.leaf 0x4c325f12bc7fb)) (.fork (.leaf 0x76053a29c7) (.leaf 0x2b414798a02f2104881a))) (.fork
      (.fork (.leaf 0x1e22769) (.leaf 0x3472f49)) (.fork (.leaf 0x531de9aef3)
      (.leaf 0x93fafe55a09bf4dca5f12f472e)))) (.fork (.fork (.fork (.leaf 0x272338b)
      (.leaf 0x3200bd3)) (.fork (.leaf 0x37d59bac83) (.leaf 0x28f2cc5))) (.fork (.fork
      (.leaf 0x4a4d17684d) (.leaf 0x5771c5ade554e1d74ea8750)) (.fork (.leaf 0x68c651326b)
      (.leaf 0x9c1))))))

/-- A part of `db63c3`. -/
def db63c3_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782) (.leaf 0x273cbf6))
      (.leaf 0x5feeb975a3)) (.fork (.leaf 0x2ecd306929) (.leaf 0x26d6bcb))) (.fork (.fork
      (.leaf 0x324f923) (.leaf 0x3469a20b67527a4dce0e)) (.fork (.leaf 0x3b95b9ada5)
      (.leaf 0x4e2d9f68ae44320b5044819)))) (.fork (.fork (.fork (.leaf 0x1de6ef1)
      (.leaf 0x26d4971)) (.fork (.leaf 0x270aa8b)
      (.leaf 0x17f8bf95722b855986f33339998cca4daa61930897d3c69d58ea872b))) (.fork (.fork
      (.leaf 0x5754f3a757) (.leaf 0xbf541099f49b9)) (.fork (.leaf 0x646e0bb033)
      (.leaf 0x117d719a56d178825))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x155eaad)
      (.leaf 0x979)) (.leaf 0x139093c3cc1c30783)) (.fork (.leaf 0x2d869a5)
      (.leaf 0x36a980db7bd31275b3a29c74db22f8854))) (.fork (.fork (.leaf 0x32fce8e701)
      (.leaf 0x28f2ddb)) (.fork (.leaf 0x415de7eec7) (.leaf 0x2526aeb54029f917684b)))) (.fork
      (.fork (.fork (.leaf 0x24ff27d) (.leaf 0x71138616d6828)) (.fork (.leaf 0x5bcd806bbd)
      (.leaf 0x1536a41))) (.fork (.fork (.leaf 0x20ca8bd) (.leaf 0x4a156d8823)) (.fork
      (.leaf 0x56f64eb243) (.leaf 0x347acb5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x128e945) (.leaf 0x2dbce1e)) (.leaf 0x6d3723b909)) (.fork (.leaf 0x454d35695b)
      (.leaf 0x32114a8824))) (.fork (.fork (.leaf 0x1273) (.leaf 0x5ea2691118774)) (.fork
      (.leaf 0x56fdc32de5) (.leaf 0x1c64bd85652ac14aa8b5426a0b10367a7)))) (.fork (.fork (.fork
      (.leaf 0x20b3057) (.leaf 0x7063809b78a53)) (.fork (.leaf 0x3fad716b81)
      (.leaf 0x24ff0678283bc9c28ddb568271d28c825))) (.fork (.fork (.leaf 0x17aa88b)
      (.leaf 0xe306d21160798)) (.fork (.leaf 0x5af6293137)
      (.leaf 0x17ffae949fe2e31676f2ab69538a8053f212cf2e72b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x6623309980cbe) (.leaf 0x2b34881)) (.fork (.leaf 0x385559aa55) (.leaf 0xb7f))) (.fork
      (.fork (.leaf 0x454cef672b) (.leaf 0x2b5312b)) (.fork (.leaf 0x6035e9af11)
      (.leaf 0x387937e829)))) (.fork (.fork (.fork (.leaf 0x2b2f595) (.leaf 0x129494532b54fc966))
      (.fork (.leaf 0x49759cecb1) (.leaf 0x7a23c71de8ecc752))) (.fork (.fork (.leaf 0x298a8bf)
      (.leaf 0x3d39e98f48)) (.fork (.leaf 0x603675f371) (.leaf 0x1e0cbd84cfa240ee8772))))))

/-- A part of `db63c3`. -/
def db63c3_17 : Bank ℕ :=
  .fork db63c3_15 db63c3_16

/-- A part of `db63c3`. -/
def db63c3_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xebe75d) (.leaf 0x321d166))
      (.leaf 0x649698b493)) (.fork (.leaf 0x6d4517289b) (.leaf 0x14a6a3f))) (.fork (.fork
      (.leaf 0x301f809) (.leaf 0x15c0acc5522a414f8a54)) (.fork (.leaf 0x2dcacd3)
      (.leaf 0x449222105c81a)))) (.fork (.fork (.fork (.leaf 0x1c5ae29)
      (.leaf 0x1e18f027633691918945)) (.fork (.leaf 0x4945552a81)
      (.leaf 0x64722e91728303cb9c5ade554e22c4f4c79d3af1d68e3e702))) (.fork (.fork
      (.leaf 0x52b4f1a747) (.leaf 0xa6145e98048bb)) (.fork (.leaf 0x521604b007)
      (.leaf 0xe336dda9551687a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14daa69)
      (.leaf 0xe32)) (.leaf 0x137092c3c41790767)) (.fork (.leaf 0x52bd37e979) (.leaf 0xcdd)))
      (.fork (.fork (.leaf 0x2724f326e5) (.leaf 0x226adbb)) (.fork (.leaf 0x6cfdc3ee15)
      (.leaf 0x1a3fbee5b65c08bd556da67d16a7a7)))) (.fork (.fork (.fork (.leaf 0x245d22c)
      (.leaf 0x1a34c8e45d1e88ae1)) (.fork (.leaf 0x56bd7b2bb3) (.leaf 0x1294944))) (.fork (.fork
      (.leaf 0x3cad13682d) (.leaf 0x419a0b8a6c)) (.fork (.leaf 0x4e364eb22f) (.leaf 0x1a0a7a7))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114c8a4) (.leaf 0x3d31e70f10))
      (.leaf 0x68ff01f7e7)) (.fork (.leaf 0x207a9ad) (.leaf 0x3d21e7c944))) (.fork (.fork
      (.leaf 0xf4b) (.leaf 0x14d8724)) (.fork (.leaf 0x529dc32ddb) (.leaf 0x4e2d0aa81b)))) (.fork
      (.fork (.fork (.leaf 0x203901a) (.leaf 0x77a3b81ca8e046ef)) (.fork (.leaf 0x76055d2adf)
      (.leaf 0xc0738d9c2e825))) (.fork (.fork (.leaf 0x26fd14e7fd) (.leaf 0xe3034155ac9be)) (.fork
      (.leaf 0x4e8e2eb119) (.leaf 0x38a5c1a72e))))) (.fork (.fork (.fork (.fork (.leaf 0x1806c01)
      (.leaf 0x24852388863fd172884b)) (.fork (.leaf 0x195ea81) (.leaf 0x2def6e98bfc4d971495a)))
      (.fork (.fork (.leaf 0x40f4efa725) (.leaf 0x2fd7043)) (.fork (.leaf 0x5b65e62f09)
      (.leaf 0x682a2e914c856)))) (.fork (.fork (.fork (.leaf 0x2937499) (.leaf 0x8ba458206500c7fc))
      (.fork (.leaf 0x41159fac99) (.leaf 0x413208471e))) (.fork (.fork (.leaf 0x4e9d17e857)
      (.leaf 0x1e34f06701)) (.fork (.leaf 0x717e50b283) (.leaf 0x1e0cacb))))))

/-- A part of `db63c3`. -/
def db63c3_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a1048822) (.leaf 0x1e6a9bd))
      (.leaf 0x641edb36c3)) (.fork (.leaf 0x1bca987) (.leaf 0x26fecbb))) (.fork (.fork
      (.leaf 0x1a3ed1e68eb471a36) (.leaf 0x15d4ad65572a6950ca68)) (.fork (.leaf 0x4585c32dbf)
      (.leaf 0x14baa563d31e90f2e54925e9296779)))) (.fork (.fork (.fork (.leaf 0x1e62f2b)
      (.leaf 0x17dab6140c9c049a1)) (.fork (.leaf 0x2b5ea99) (.leaf 0x9ca49f1e68e1c))) (.fork (.fork
      (.leaf 0x603cf4e76b) (.leaf 0xd0d3ca99f4acb)) (.fork (.leaf 0x71a60c304d)
      (.leaf 0x22eb1728b444de23110e82d415a08cdbb5ec27012b67a7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1700b7e) (.leaf 0x15d8)) (.leaf 0x273d28679f38997ec79d)) (.fork
      (.leaf 0x63ed3569a1) (.leaf 0xaefce3252b17f8013cf9c6c7a3))) (.fork (.fork (.leaf 0x1bca757)
      (.leaf 0x26aeefd)) (.fork (.leaf 0x4d5ddfaee5) (.leaf 0x347e99f4ada2ed16a7a7)))) (.fork
      (.fork (.fork (.leaf 0x135e9ae4d6a6b1356) (.leaf 0x14aca5132f974e746)) (.fork
      (.leaf 0x3446bdb) (.leaf 0x2b36bcb))) (.fork (.fork (.leaf 0x48b50aa84b) (.leaf 0x1b62cdd))
      (.fork (.leaf 0x5fd64fb255) (.leaf 0x1e0ecfb5659e34f066d8)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4c32611304980) (.leaf 0x179c771)) (.leaf 0x85442520b10446d9)) (.fork
      (.leaf 0x49e5372969) (.leaf 0x19aac99))) (.fork (.fork (.leaf 0x16d3) (.leaf 0xea271f))
      (.fork (.leaf 0x5b7dc3eded) (.leaf 0x1a31935bb29c64bd855829553548bb45aa23505a7a7)))) (.fork
      (.fork (.fork (.leaf 0x2237119) (.leaf 0x270537888b3b9996ca87)) (.fork (.leaf 0x48bd73eb95)
      (.leaf 0x947))) (.fork (.fork (.leaf 0x341d14e81b) (.leaf 0xce6)) (.fork (.leaf 0x5bd62fb137)
      (.leaf 0x93fb41d3869b84db2094ee8770))))) (.fork (.fork (.fork (.fork (.leaf 0x1b4cda4)
      (.leaf 0x15caa5945aa0a48a5)) (.fork (.leaf 0x1e5ead1) (.leaf 0x3d31e20eca56da965386828)))
      (.fork (.fork (.leaf 0x24c6775) (.leaf 0x92b37d978c76b)) (.fork (.leaf 0x71a5e92f35)
      (.leaf 0x82c41215b6a6d)))) (.fork (.fork (.fork (.leaf 0x2d8b6c3)
      (.leaf 0x15dcae9332d538984)) (.fork (.leaf 0x4ddd9cecb5) (.leaf 0x56ed9f6cb4))) (.fork (.fork
      (.leaf 0x5bad16a877) (.leaf 0x4e1a70937e)) (.fork (.leaf 0x68f675b385)
      (.leaf 0x3d25e0c833))))))

/-- A part of `db63c3`. -/
def db63c3_20 : Bank ℕ :=
  .fork db63c3_18 db63c3_19

/-- A part of `db63c3`. -/
def db63c3_21 : Bank ℕ :=
  .fork db63c3_17 db63c3_20

/-- A part of `db63c3`. -/
def db63c3_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e72b) (.leaf 0x1a2e))
      (.leaf 0x5fd695b485)) (.fork (.leaf 0x68c5162893) (.leaf 0xede701))) (.fork (.fork
      (.leaf 0x30037ff) (.leaf 0xf307843b81d70e9072a)) (.fork (.leaf 0x2baeccb)
      (.leaf 0xd1c64822f0f48)))) (.fork (.fork (.fork (.leaf 0x1c3ee1d) (.leaf 0xaac55129994a491d))
      (.fork (.leaf 0x2282ab1) (.leaf 0x1c60a5d416a064e346f229652b6799))) (.fork (.fork
      (.leaf 0x51c4ea2747) (.leaf 0xa4d45497b4897)) (.fork (.leaf 0x4e4608f001)
      (.leaf 0x8be45edb76c0252aa74d16a7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x13a49d0)
      (.leaf 0xa84)) (.leaf 0x26b524277d3789764753)) (.fork (.leaf 0x28fe97d)
      (.leaf 0xbfc5fb978a880))) (.fork (.fork (.leaf 0x25dce8e6e3) (.leaf 0x1dbada7)) (.fork
      (.leaf 0x68a5c46e0d) (.leaf 0x68e17be9af)))) (.fork (.fork (.fork (.leaf 0x22eb173)
      (.leaf 0x1a2ac8945a9e74ad7)) (.fork (.leaf 0x52357aaba7)
      (.leaf 0x1a2f9d1419e078f4256d2a9129472f))) (.fork (.fork (.leaf 0x1dfa833) (.leaf
      (words [0xb9c565aa19296854, 0xde4e0c6e732d9968, 0xa1607900079dbc31, 0x185fd2fe56cc9bf4,
      0xd]))) (.fork (.leaf 0x6d4e2f715d) (.leaf 0x16e89442fe51607a73cc1e08edc75a)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x111a887) (.leaf 0x20baecd)) (.leaf 0x7186dd36df))
      (.fork (.leaf 0x3d253a2945) (.leaf 0x93f49d195884c))) (.fork (.fork (.leaf 0xe13)
      (.leaf 0x1480928)) (.fork (.leaf 0x4e85c52dcf)
      (.leaf 0x347fa1b9d64e9a716e0e7052f797b8bda56526b928877b)))) (.fork (.fork (.fork
      (.leaf 0x1feeff5) (.leaf 0x1808b784181c609d1)) (.fork (.leaf 0x343eacf)
      (.leaf 0x9352f697b09a844b2251120825))) (.fork (.fork (.leaf 0x7184f3278f)
      (.leaf 0x8bc3285710958)) (.fork (.leaf 0x4a5e2fb10f)
      (.leaf 0x68e6974f4f7a13cc5958bdf4d726b12b694b))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17b6bd9) (.leaf 0x6f33771b7c823)) (.fork (.leaf 0x2eed546a3f) (.leaf 0x1807)))
      (.fork (.fork (.leaf 0x2002725) (.leaf 0x159d)) (.fork (.leaf 0x570de76efd)
      (.leaf 0x3809bb4bcf56f26790f27a6)))) (.fork (.fork (.fork (.leaf 0x13ae9d64eaa7513a6)
      (.leaf 0x1c5eda32fe515c796)) (.fork (.leaf 0x3c659d2c8f) (.leaf 0x2fe6d05))) (.fork (.fork
      (.leaf 0x4de5112857) (.leaf 0xc045bc20c0e30)) (.fork (.leaf 0x6d2650b277) (.leaf 0xbd3))))))

/-- A part of `db63c3`. -/
def db63c3_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf467a1) (.leaf 0x4142079000))
      (.leaf 0x6886b7f5b5)) (.fork (.leaf 0x1962967) (.leaf 0x1fd2c97))) (.fork (.fork
      (.leaf 0x3457a29) (.leaf 0x7a63bf1da8eac724)) (.fork (.leaf 0x4435b8adbb)
      (.leaf 0x34716f38873835c04dda6de26b92b48b545722190448193d39de4eea703)))) (.fork (.fork (.fork
      (.leaf 0x7893c41e1cf0c) (.leaf 0x15a0acb3791998981)) (.fork (.leaf 0x2926a95)
      (.leaf 0x89b419dc28ad74dc25f504a72b))) (.fork (.fork (.leaf 0x5bdcf4e761)
      (.leaf 0x9343b69954a7b)) (.fork (.leaf 0x68ce0bb03d)
      (.leaf 0x129393fb8517f2ae94dc26d915c84c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15aead5) (.leaf 0xadf)) (.leaf 0x139a9413ce9c4478f)) (.fork (.leaf 0x2fbe9a9)
      (.leaf 0x1fd6b8b))) (.fork (.fork (.leaf 0x33ecf06701) (.leaf 0x2dbee1f)) (.fork
      (.leaf 0x48b5dcaedb) (.leaf
      (words [0x8bb45aa1d904a75d, 0x510a7e51fa67d2b6, 0x57a4bd05df2a8d, 0x624a4e510f497833,
      0x16e8b]))))) (.fork (.fork (.fork (.leaf 0x94b4a52525290) (.leaf 0x11668ae328971272a))
      (.fork (.leaf 0x2ff2bcb) (.leaf 0x290abc5))) (.fork (.fork (.leaf 0x2272877) (.leaf 0xb95))
      (.fork (.leaf 0x5bae51724f) (.leaf 0xda8bc1da088a7)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x12d2965) (.leaf 0x648de90bd4)) (.leaf 0x718745fa23)) (.fork (.leaf 0x2492963)
      (.leaf 0x45f92bc79d))) (.fork (.fork (.leaf 0x148f) (.leaf 0xdc4)) (.fork
      (.leaf 0x575dc66de5) (.leaf 0x68f2de8a5545a22b8f4e77e)))) (.fork (.fork (.fork
      (.leaf 0x20cf061) (.leaf 0x126c931443995ca7b)) (.fork (.leaf 0x4485752b8b)
      (.leaf 0x93fc19ddfaef270a26e528c724))) (.fork (.fork (.leaf 0x32dd0ae81b)
      (.leaf 0xd9eb4155ae701)) (.fork (.leaf 0x5b8e2d3137)
      (.leaf 0x190f82d4119e70d054451e9ce98700))))) (.fork (.fork (.fork (.fork (.leaf 0x19a8cd2)
      (.leaf 0x2b6549a8a940e97b4893)) (.fork (.leaf 0x1de6a95)
      (.leaf 0xda83d31e20eca70136f0f3a74d))) (.fork (.fork (.leaf 0x246a74d) (.leaf 0x324717b))
      (.fork (.leaf 0x68e5e92f21) (.leaf 0xd06662af4137e770)))) (.fork (.fork (.fork
      (.leaf 0x2b7f5bd) (.leaf 0x29854b865faea1520978)) (.fork (.leaf 0x252acb1)
      (.leaf 0x6642a61300750))) (.fork (.fork (.leaf 0x2bae8b9) (.leaf 0x45d22e5170)) (.fork
      (.leaf 0x649675f37b) (.leaf 0x3d25e0ca55))))))

/-- A part of `db63c3`. -/
def db63c3_24 : Bank ℕ :=
  .fork db63c3_22 db63c3_23

/-- A part of `db63c3`. -/
def db63c3_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea76f) (.leaf 0x760d7f2ae1))
      (.leaf 0x6d4e9874a5)) (.fork (.leaf 0x2b8539291f) (.leaf 0x2492bbd))) (.fork (.fork
      (.leaf 0x191cc8d646322d914) (.leaf 0x7a23cc1e10ef4)) (.fork (.leaf 0x322ace7)
      (.leaf 0x34696f388c3835800bd852aa25d064779)))) (.fork (.fork (.fork (.leaf 0x1c6ee35)
      (.leaf 0x24a924a7f93709954965)) (.fork (.leaf 0x49e55a2a81) (.leaf
      (words [0x8b44592209100825, 0xbcabc656baac9560, 0xe8a2e913e7a138a9, 0x91e027009802bfac,
      0xc])))) (.fork (.fork (.leaf 0x5654eba753) (.leaf 0xa42401997c979)) (.fork
      (.leaf 0x575e0cf011) (.leaf 0xe31b8adc38a55))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x152aa91) (.leaf 0x117e)) (.leaf 0x26ed25e78b37f979c775)) (.fork (.leaf 0x56ed366981)
      (.leaf 0x1e569b3))) (.fork (.fork (.leaf 0x2bacf466ef) (.leaf 0x24c2e01)) (.fork
      (.leaf 0x7185c52e1f) (.leaf 0x320b3ac8b945a17a09a04b81e88efc72e)))) (.fork (.fork (.fork
      (.leaf 0x126493149824bd25c) (.leaf 0x2709370927)) (.fork (.leaf 0x5af57a2bc1)
      (.leaf 0x1046819))) (.fork (.fork (.leaf 0x2002859) (.leaf 0x42a2129058822)) (.fork
      (.leaf 0x52be4ff239) (.leaf 0x14c5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11768b9) (.leaf 0x271acb7)) (.leaf 0x7186fff7f3)) (.fork (.leaf 0x44452d295f)
      (.leaf 0xc9164617a09a0))) (.fork (.fork (.leaf 0x111f) (.leaf 0x6622a512f874c)) (.fork
      (.leaf 0x52f5c5addd) (.leaf 0x149b71938297b4bd852aa6ad2f08bb45aa014f4e77b)))) (.fork (.fork
      (.fork (.leaf 0x208f043) (.leaf 0x9a84cf256128891d)) (.fork (.leaf 0x38c5802b6b)
      (.leaf 0x14c493fc19e0a0ef270a376d5aca904e3a6e52f094645fa2c904a725))) (.fork (.fork
      (.leaf 0x2b5d14e807) (.leaf 0xd1c68b97b09a8)) (.fork (.leaf 0x52962bb121)
      (.leaf 0x32335aa8bab8a9c0ae0252ca6ad33c97045aa094f4e775))))) (.fork (.fork (.fork (.fork
      (.leaf 0x195acab) (.leaf 0x1596a3f44d977c873)) (.fork (.leaf 0x376d526a59) (.leaf 0xb88)))
      (.fork (.fork (.leaf 0x223272f) (.leaf 0x28e712b)) (.fork (.leaf 0x5bdde9ef09)
      (.leaf 0x274137e9a04b925b12b4928)))) (.fork (.fork (.fork (.leaf 0x29674af)
      (.leaf 0x833417192ea6c)) (.fork (.leaf 0x48ed98acaf) (.leaf 0x14c2a5c3305520978))) (.fork
      (.fork (.leaf 0x292688b) (.leaf 0x3771bb4dd8)) (.fork (.leaf 0x5bde75b367)
      (.leaf 0x347b03d))))))

/-- A part of `db63c3`. -/
def db63c3_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x428213909884a) (.leaf 0x9d632dd510970))
      (.leaf 0x646edd76c5)) (.fork (.leaf 0x1c429c1) (.leaf 0x3446d05))) (.fork (.fork
      (.leaf 0x36abb51) (.leaf 0x106482840f2000eca)) (.fork (.leaf 0x45fdc6edbf)
      (.leaf 0x3471a349d2446221ce32706b2dd5b6a5545f22b912e84d416a06cef2771)))) (.fork (.fork (.fork
      (.leaf 0x7a23d09e80f3e) (.leaf 0x17f0b6c4121c309b5)) (.fork (.leaf 0x2d7aaa3)
      (.leaf 0x6cf5a0ecfd))) (.fork (.fork (.leaf 0x648cf46771) (.leaf 0x68b9e7cae1)) (.fork
      (.leaf 0x492626f111) (.leaf 0x117a719a56d04a7a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x5e02ef9778bba) (.leaf 0x274c7a5)) (.fork (.leaf 0x686d3669a9)
      (.leaf 0x6d4301d8069d345fe281118830b2ecf4c71e))) (.fork (.fork (.leaf 0x1c6a7a7)
      (.leaf 0x2752f49)) (.fork (.leaf 0x4ea5e92ee5) (.leaf 0xda9a2f4f40756)))) (.fork (.fork
      (.fork (.leaf 0x26f3377) (.leaf 0x2da0bbf)) (.fork (.leaf 0x38cec01) (.leaf 0x208acfd)))
      (.fork (.fork (.leaf 0x49bd12e851) (.leaf 0x25c92d094a)) (.fork (.leaf 0x643e4ff261)
      (.leaf 0xcfb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4d726b13549a8)
      (.leaf 0xbd5)) (.leaf 0x96e4b225192506e5)) (.fork (.leaf 0x26d696d) (.leaf 0x9bca6810ae770)))
      (.fork (.fork (.leaf 0x1a3b) (.leaf 0x12da945)) (.fork (.leaf 0x6445c42e03)
      (.leaf 0x1921c88641ade6e025e829612b688d)))) (.fork (.fork (.fork (.leaf 0x228713f)
      (.leaf 0x2b5ca9d)) (.fork (.leaf 0x4a45802b93) (.leaf 0x301ce3670a299d37e825))) (.fork (.fork
      (.leaf 0x37dd0fe825) (.leaf 0x2714f2a)) (.fork (.leaf 0x600e2eb141)
      (.leaf 0x2dbee1e682a9550e87a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1bb6dd9)
      (.leaf 0x2b9d4b68b741597ec8b5)) (.fork (.leaf 0x409555aa67)
      (.leaf 0x603b0136f78be4199e20dbc45d20c904a7a7))) (.fork (.fork (.leaf 0x26e276b)
      (.leaf 0x49f9c3c78d)) (.fork (.leaf 0x49b607aff9) (.leaf 0x52bda0ecac)))) (.fork (.fork
      (.fork (.leaf 0x2ddb6e9) (.leaf 0x1920c8b339d79c99e)) (.fork (.leaf 0x51e59a6cc1)
      (.leaf 0x17a09a84ac251112c770))) (.fork (.fork (.leaf 0x5ffd15e87d) (.leaf 0xadb56d2b615ae))
      (.fork (.leaf 0x717e73f395) (.leaf 0x94b))))))

/-- A part of `db63c3`. -/
def db63c3_27 : Bank ℕ :=
  .fork db63c3_25 db63c3_26

/-- A part of `db63c3`. -/
def db63c3_28 : Bank ℕ :=
  .fork db63c3_24 db63c3_27

/-- A part of `db63c3`. -/
def db63c3_29 : Bank ℕ :=
  .fork db63c3_21 db63c3_28

/-- A part of `db63c3`. -/
def db63c3_30 : Bank ℕ :=
  .fork db63c3_14 db63c3_29

/-- A part of `db63c3`. -/
def db63c3_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xddc6ec) (.leaf 0x82d))
      (.leaf 0x5b66953481)) (.fork (.leaf 0x643d14e889) (.leaf 0xbf35f92fc17de))) (.fork (.fork
      (.leaf 0x2def6f3) (.leaf 0x1a3ed1a33cd7bc9ae)) (.fork (.leaf 0x52bda0ecc1)
      (.leaf 0x648d7f0bd8)))) (.fork (.fork (.fork (.leaf 0x7023809c00dfe) (.leaf 0x2bac8bd))
      (.fork (.leaf 0x414d5b6a6d) (.leaf 0xc91ca59c66bbc45f22f10a0825))) (.fork (.fork
      (.leaf 0x26fe77f) (.leaf 0x94938c98047a7)) (.fork (.leaf 0x4a160b6ff9)
      (.leaf 0x44dda0c9bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x136a9b3) (.leaf 0xbbb))
      (.leaf 0x32e9960701)) (.fork (.leaf 0x4df534a973) (.leaf 0xc07601a2ff118830c1720008bf)))
      (.fork (.fork (.leaf 0x201cdde6db) (.leaf 0x1532a67)) (.fork (.leaf 0x6475c56e03)
      (.leaf 0x1a34d194a4e2eae3771a38357bca554d72220f3877e)))) (.fork (.fork (.fork
      (.leaf 0x22c315d) (.leaf 0x34359028ad3ca99f4acb)) (.fork (.leaf 0x4dfd7beb9f)
      (.leaf 0xf3870fb771bb0ad6542a9053849be4129e74e9872e))) (.fork (.fork (.leaf 0x385513a825)
      (.leaf 0x345cf3e)) (.fork (.leaf 0x603e2ff143) (.leaf 0x68fa2e4e2b706b41d4f872e)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x10b6855) (.leaf 0x367e9b3)) (.leaf 0x68cedd76cd))
      (.fork (.leaf 0x3bd52fa94b) (.leaf 0x113e89a3fa9b7495b))) (.fork (.fork (.leaf 0x38c7c61)
      (.leaf 0x3249910bed56aa6f5032)) (.fork (.leaf 0x4975c0adc5)
      (.leaf 0x68e1c64e0a7012a914b08be4572251112856416a06cef877b)))) (.fork (.fork (.fork
      (.leaf 0x1e8af43) (.leaf 0x2fed6de8273879a0c9bf)) (.fork (.leaf 0x5bcd5d6aa5)
      (.leaf 0x6cfb4397f8bf95fb2b915c2ae056fab7938c8223cb19f4aca4c3261113687e))) (.fork (.fork
      (.leaf 0x68c4f3277b) (.leaf 0x9c632d973e856)) (.fork (.leaf 0x49de2c310f)
      (.leaf 0x117e8be38d1c58e294ada2d50e8828))))) (.fork (.fork (.fork (.fork (.leaf 0x178ebc5)
      (.leaf 0x7563a61cb8e486db)) (.fork (.leaf 0x6d4d3a69b5)
      (.leaf 0xc8edbae2f51788a044d5c6ce2a70138010f0774))) (.fork (.fork (.leaf 0x1e0e75f)
      (.leaf 0x344af35)) (.fork (.leaf 0x5315e9aef3) (.leaf 0x22e91608ae4129e9cf3a72b)))) (.fork
      (.fork (.fork (.leaf 0x271b38b) (.leaf 0x1912c842f3d118774)) (.fork (.leaf 0x373596ac83)
      (.leaf 0x26d6cbb))) (.fork (.fork (.leaf 0x4a3516a851) (.leaf 0x192ec83)) (.fork
      (.leaf 0x648e52f25d) (.leaf 0xbdd))))))

/-- A part of `db63c3`. -/
def db63c3_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe779) (.leaf 0x68f97bc9ae))
      (.leaf 0x5bdebbf599)) (.fork (.leaf 0x2e7d2de929) (.leaf 0x26cabbd))) (.fork (.fork
      (.leaf 0x324f921) (.leaf 0x2ba55bead5565a488de4)) (.fork (.leaf 0x3b4db76da7)
      (.leaf 0x1a3179fa6b9358945)))) (.fork (.fork (.fork (.leaf 0x77a3bc9de0eee)
      (.leaf 0x26d93627fe373196896f)) (.fork (.leaf 0x26f6a8b)
      (.leaf 0x93e44d996abbe53e270d2fa825))) (.fork (.fork (.leaf 0x573cf2e751)
      (.leaf 0xbf541099f49b5)) (.fork (.leaf 0x6406087033) (.leaf 0x13ac9bc45d6232970))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1552aa5) (.leaf 0x1922)) (.leaf 0x138a9393ca9c24783))
      (.fork (.leaf 0x2d7a99f) (.leaf 0x1e1087843b215d05a825))) (.fork (.fork (.leaf 0x3264e42703)
      (.leaf 0x2526e33)) (.fork (.leaf 0x760dc66e29)
      (.leaf 0x1c69ae949fdbcabd556d2b615a8a9c5402611096797)))) (.fork (.fork (.fork
      (.leaf 0x24f3275) (.leaf 0xe1c70932096d6822)) (.fork (.leaf 0x5ba57f2bbd) (.leaf 0x14d2a41)))
      (.fork (.fork (.leaf 0x20b68b3) (.leaf 0x942adb14fa822)) (.fork (.leaf 0x56864b3245)
      (.leaf 0x2dad36279dbc1d0ec75e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1252927) (.leaf 0x1c04dda5e7ab7933c879)) (.leaf 0x68c72338fb)) (.fork
      (.leaf 0x228295f) (.leaf 0xc005ec2f11760b7e))) (.fork (.fork (.leaf 0x124b)
      (.leaf 0x5e52ac910476a)) (.fork (.leaf 0x56adc0ade5)
      (.leaf 0xd1a3cf9c64e0d701af7d4aa9ae4d422d4f4e77e)))) (.fork (.fork (.fork (.leaf 0x20a7051)
      (.leaf 0x2f797a8a3f)) (.fork (.leaf 0x3d057f2b77) (.leaf 0x1a0ecfd))) (.fork (.fork
      (.leaf 0x1796881) (.leaf 0xe346d4b6a08bf)) (.fork (.leaf 0x57462e312b)
      (.leaf 0x128d94549fe2ccf4271532c55b484b3ce1dd4eac72e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1976cb7) (.leaf 0x2b3d48689f409978c87f)) (.fork (.leaf 0x1c06a59)
      (.leaf 0xc0745fe0cce36))) (.fork (.fork (.leaf 0x4504ed272f) (.leaf 0x2973171)) (.fork
      (.leaf 0x5fede76f13) (.leaf 0x4a5251527c53f29f12cc964)))) (.fork (.fork (.fork
      (.leaf 0xacc565ab29592) (.leaf 0x8bf45d194295e)) (.fork (.leaf 0x495d9becad)
      (.leaf 0x2fe17a0bbc))) (.fork (.fork (.leaf 0x29768b5) (.leaf 0x3c49e20f0c)) (.fork
      (.leaf 0x5ffe74336b) (.leaf 0x78332d950aa55))))))

/-- A part of `db63c3`. -/
def db63c3_33 : Bank ℕ :=
  .fork db63c3_31 db63c3_32

/-- A part of `db63c3`. -/
def db63c3_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeae753) (.leaf 0x19218bdbd357aa779))
      (.leaf 0x648698b48d)) (.fork (.leaf 0x6cf514a89b) (.leaf 0x12c6927))) (.fork (.fork
      (.leaf 0x180ec06602b011806) (.leaf 0x13909b44d025e12c895a)) (.fork (.leaf 0x5b459facd3)
      (.leaf 0x718b8c191a9d14a29e84e2a7142f7d1688ae44b2240f30778)))) (.fork (.fork (.fork
      (.leaf 0x71638a9c50e26) (.leaf 0xbc65de2e016d8929)) (.fork (.leaf 0x48b550aa7b)
      (.leaf 0x22f91748af446221c8b54141e60f2c72a))) (.fork (.fork (.leaf 0x5264ef2747)
      (.leaf 0xae741597ec8b5)) (.fork (.leaf 0x4ebe0cf003)
      (.leaf 0x298d17c8b94431c64e3060129f13a27a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14b2a55) (.leaf 0x824)) (.leaf 0x26dd25678737d978c765)) (.fork (.leaf 0x52a537297d)
      (.leaf 0xc97))) (.fork (.fork (.leaf 0x26fcf1e6e5) (.leaf 0x221adbb)) (.fork
      (.leaf 0x68f5c6ee0d) (.leaf 0x347ea55)))) (.fork (.fork (.fork (.leaf 0x22ff17b)
      (.leaf 0x1a2ec8b45b9e7cae1)) (.fork (.leaf 0x566d78abb3) (.leaf 0x14aa9ab44b2240ef272e)))
      (.fork (.fork (.leaf 0x3c5d10e82d) (.leaf 0x68c2d9937e942c8be078ff97792e714fa725)) (.fork
      (.leaf 0x4dae4ab22f) (.leaf 0x1c3e7a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x112e893) (.leaf 0x323a775)) (.leaf 0x68cefff7df)) (.fork (.leaf 0x20669a3)
      (.leaf 0x1a24d0d2f7d120778))) (.fork (.fork (.leaf 0xf23) (.leaf 0x1294832)) (.fork
      (.leaf 0x5255c0addd) (.leaf 0x1a3f52aa6b911282d)))) (.fork (.fork (.fork (.leaf 0x2011006)
      (.leaf 0x77a3b81ca8e046ed)) (.fork (.leaf 0x71855c2ad7)
      (.leaf 0xe366d5b6a9809b79d31a9894a5833c0f5c46e1456d2b453869b3))) (.fork (.fork
      (.leaf 0x26cd1367fb) (.leaf 0xda833ed5949b2)) (.fork (.leaf 0x4e462bf119)
      (.leaf 0x38852b67a7))))) (.fork (.fork (.fork (.fork (.leaf 0x17f2bf7)
      (.leaf 0x77e3bc9d9482f)) (.fork (.leaf 0x300d5d6a41) (.leaf 0x22f6bd05c5268116279d))) (.fork
      (.fork (.leaf 0x40d4eea725) (.leaf 0x2bb3061)) (.fork (.leaf 0x577de9aefd)
      (.leaf 0xe3670e295117e878)))) (.fork (.fork (.fork (.leaf 0x1494a49524291d48c)
      (.leaf 0x1e98f38701)) (.fork (.leaf 0x40759aac99) (.leaf 0xe0a70036e9b4ca55))) (.fork (.fork
      (.leaf 0x4e9d17e855) (.leaf 0x2b44987)) (.fork (.leaf 0x718651327f)
      (.leaf 0x7832b2d508857))))))

/-- A part of `db63c3`. -/
def db63c3_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1034818) (.leaf 0x3434f2a))
      (.leaf 0x71bebbf5cb)) (.fork (.leaf 0x1bb697d) (.leaf 0x26eecb5))) (.fork (.fork
      (.leaf 0x346ba31) (.leaf 0x9c24d726192e494a)) (.fork (.leaf 0x4575c2adbb)
      (.leaf 0x68fe9753ac9d3443de98a9252c252cef2728)))) (.fork (.fork (.fork (.leaf 0x1e5af2b)
      (.leaf 0x17dab6140c9c0499f)) (.fork (.leaf 0x565554aa9b)
      (.leaf 0x1c61833b8794b29c33ab1d50e56724))) (.fork (.fork (.leaf 0x6034f4a769)
      (.leaf 0xa4c3bb997ca8f)) (.fork (.leaf 0x6d460c3043)
      (.leaf 0x5baa8f12518bec5ca21cdbb5ec25f52b67a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16d8b6a) (.leaf 0xeef)) (.leaf 0x13a49463d11c58799)) (.fork (.leaf 0x2ff29c3)
      (.leaf 0xc07601a2ff118830c1220007a6))) (.fork (.fork (.leaf 0x1bb674d) (.leaf 0x245aedb))
      (.fork (.leaf 0x4a15e7eedd) (.leaf 0x347f9207192f517a29a44ada2d511a7a7)))) (.fork (.fork
      (.fork (.leaf 0x26a734f) (.leaf 0x13969c632d973e856)) (.fork (.leaf 0x648d806bd1)
      (.leaf 0x2b2abbd))) (.fork (.fork (.leaf 0x22fa8bf) (.leaf 0x1362783aee8ebc75a)) (.fork
      (.leaf 0x5bde52b24f) (.leaf 0x3c19a0878d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4be25e92f0976) (.leaf 0x9d1)) (.leaf 0x760f6a7b49)) (.fork (.leaf 0x49ad356965)
      (.leaf 0x8324122000724))) (.fork (.fork (.leaf 0x15db) (.leaf 0x1120)) (.fork
      (.leaf 0x5b45c32ded) (.leaf 0x1c64cac45da2c111888844320b50487a7)))) (.fork (.fork (.fork
      (.leaf 0x2233117) (.leaf 0x13849bd4461970a85)) (.fork (.leaf 0x45e5802b89)
      (.leaf 0x6012a6147e9804bc22fcf4672a))) (.fork (.fork (.leaf 0x33f513a81b) (.leaf 0x1a37))
      (.fork (.leaf 0x5bb62eb139) (.leaf
      (words [0x7a73bd1d70e8e703, 0x3809844b321d1096, 0x879c38de268332a9, 0x274442218ff87fb3,
      0xa3f51e24d92519])))))) (.fork (.fork (.fork (.fork (.leaf 0x1a0cd04)
      (.leaf 0x15c4a5645920988a5)) (.fork (.leaf 0x1e22ab3) (.leaf 0x6036def17e8be38d8f4e71f)))
      (.fork (.fork (.leaf 0x24ba771) (.leaf 0x92b37d978c767)) (.fork (.leaf 0x717de7ef35)
      (.leaf 0xd065e8aef137e72e)))) (.fork (.fork (.fork (.leaf 0x2d6d6b4)
      (.leaf 0x2bb55d0664aec9534982)) (.fork (.leaf 0x4dad9becb5) (.leaf 0x4eb2744cb5))) (.fork
      (.fork (.leaf 0x5b7d14e875) (.leaf 0x9af4d726b1356)) (.fork (.leaf 0x68ce747385)
      (.leaf 0x68f5e92f06))))))

/-- A part of `db63c3`. -/
def db63c3_36 : Bank ℕ :=
  .fork db63c3_34 db63c3_35

/-- A part of `db63c3`. -/
def db63c3_37 : Bank ℕ :=
  .fork db63c3_33 db63c3_36

/-- A part of `db63c3`. -/
def db63c3_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe56729) (.leaf 0xf3f))
      (.leaf 0x5bde98f481)) (.fork (.leaf 0x686d136891) (.leaf 0xe3771b38d1c66))) (.fork (.fork
      (.leaf 0x2ff77f9) (.leaf 0x1c6ae30341d5ac9be)) (.fork (.leaf 0x56f59faccb)
      (.leaf 0xda9b8cdc18829)))) (.fork (.fork (.fork (.leaf 0x1c32e17) (.leaf 0x87e43a20910347fd))
      (.fork (.leaf 0x226eaa7) (.leaf 0x14a1))) (.fork (.fork (.leaf 0x275a7a7)
      (.leaf 0xa4d45497b4891)) (.fork (.leaf 0x4e2e086ffd)
      (.leaf 0x22f917a7143835804a554e9a6b916a7a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13909c6) (.leaf 0x273ca84)) (.leaf 0x246874b)) (.fork (.leaf 0x28f2979)
      (.leaf 0xaddce2d9f6c96))) (.fork (.fork (.leaf 0x2474dda6e3) (.leaf 0x19bac97)) (.fork
      (.leaf 0x6885c32e0f) (.leaf 0xd1fa95535c7a7)))) (.fork (.fork (.fork (.leaf 0x22e7171)
      (.leaf 0x1a2ac8945a9e74ad5)) (.fork (.leaf 0x521578aba7)
      (.leaf 0xa3c419dc2addc6ec2a492f897a4129d30e9472b))) (.fork (.fork (.leaf 0x3b950aa82d)
      (.leaf 0x48bdb9ab95)) (.fork (.leaf 0x6d262e315d) (.leaf 0xf4e773)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4462229110886) (.leaf 0x77c3bb9da0ec6)) (.leaf 0x6d46def6d1))
      (.fork (.leaf 0x3ced38694b) (.leaf 0x8b3457171272a))) (.fork (.fork (.leaf 0xdeb)
      (.leaf 0x40c2010ff46d8)) (.fork (.leaf 0x4d95bdadcf) (.leaf 0x68fdc04a554e1222505a81b))))
      (.fork (.fork (.fork (.leaf 0x1feeff3) (.leaf 0x1800b744161c509c9)) (.fork (.leaf 0x320ead1)
      (.leaf 0xe30e03a4eae3670bb79504a725))) (.fork (.fork (.leaf 0x6d4cf46785)
      (.leaf 0xda9300d1747a2)) (.fork (.leaf 0x4a562fb10f) (.leaf 0x79f38a12b67a7))))) (.fork
      (.fork (.fork (.fork (.leaf 0x17aabd3) (.leaf 0x333998881b)) (.fork (.leaf 0x2e9d51ea3f)
      (.leaf 0xb7bdba10f0760))) (.fork (.fork (.leaf 0x3face56721) (.leaf 0x290b007)) (.fork
      (.leaf 0x56fde5eefd) (.leaf 0x1c66e206ed2f3d5d6aa34cf26090f27a6)))) (.fork (.fork (.fork
      (.leaf 0x274b3a1) (.leaf 0x1c5eda32fdd15c796)) (.fork (.leaf 0x3b7595ac8f)
      (.leaf 0x2dbad05))) (.fork (.fork (.leaf 0x4db50fa855) (.leaf 0x56f1994752)) (.fork
      (.leaf 0x6cfe4ff275) (.leaf 0x16d1))))))

/-- A part of `db63c3`. -/
def db63c3_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a799) (.leaf 0x26b934895e))
      (.leaf 0x6426b835ad)) (.fork (.leaf 0x300d3a6929) (.leaf 0x1dbacad))) (.fork (.fork
      (.leaf 0x1a2ad14689b449a22) (.leaf 0x6d532496f4a624a522f8e34)) (.fork (.leaf 0x4075bdadb1)
      (.leaf 0xd1c5bce23304679c2a2135c9ac4cf256928a8b53d39e70eea766)))) (.fork (.fork (.fork
      (.leaf 0x1e12f03) (.leaf 0x290947a803375997c97d)) (.fork (.leaf 0x521d55ea91)
      (.leaf 0x4b7259128c928))) (.fork (.fork (.leaf 0x5bb4f3a761) (.leaf 0x5bc9c649d1)) (.fork
      (.leaf 0x68be0af039) (.leaf 0x105a71636ed1687a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15a2acd) (.leaf 0xed1)) (.leaf 0x139493e3cd1c3878f)) (.fork (.leaf 0x2dc29c3) (.leaf
      (words [0x98443c21510647a3, 0xc38ccc65a2f2177c, 0xd6252b17c830c109, 0xd7ce3a71936c9af4,
      0x6036def5a09])))) (.fork (.fork (.leaf 0x339cede701) (.leaf 0x2da2e19)) (.fork
      (.leaf 0x4545e42ed1) (.leaf 0x347ebd54cfa2e916a7a7)))) (.fork (.fork (.fork (.leaf 0x2517285)
      (.leaf 0x104c821325970271e)) (.fork (.leaf 0x2fdebcb) (.leaf 0x28f2bbd))) (.fork (.fork
      (.leaf 0x226e877) (.leaf 0xb75)) (.fork (.leaf 0x5b664f3251)
      (.leaf 0x1295895c18208ce366e6aa8d2947a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12be95b) (.leaf 0x3d217a8889)) (.leaf 0x6cf744ba1b)) (.fork (.leaf 0x45ed3a695b)
      (.leaf 0x5ec26a1120778))) (.fork (.fork (.leaf 0x13ab) (.leaf 0x116879c)) (.fork
      (.leaf 0x5755c56de5) (.leaf 0x26fd14e78f)))) (.fork (.fork (.fork (.leaf 0x83341920c5060)
      (.leaf 0x81f40d1d98a67)) (.fork (.leaf 0x41657f2b81)
      (.leaf 0xc0749fe0ceef256827193849c04a3251504a724))) (.fork (.fork (.leaf 0x32b509a81b)
      (.leaf 0xd9fb415366700)) (.fork (.leaf 0x5b862d3137) (.leaf 0xe297103808f4e775))))) (.fork
      (.fork (.fork (.fork (.leaf 0x199ecc9) (.leaf 0x2b6549a8a940e97b4891)) (.fork
      (.leaf 0x1d96a6d) (.leaf 0x603adef17e8be41991747a6))) (.fork (.fork (.leaf 0x45fcf4e72f)
      (.leaf 0x321f167)) (.fork (.leaf 0x6895e6af21) (.leaf 0x6832f5537e770)))) (.fork (.fork
      (.fork (.leaf 0x2b7b5bb) (.leaf 0x274ccb9)) (.fork (.leaf 0x250acb1) (.leaf 0x12b472a)))
      (.fork (.fork (.leaf 0x2ba68b3) (.leaf 0x44e226d134)) (.fork (.leaf 0x6486753377)
      (.leaf 0x68f596ebd9))))))

/-- A part of `db63c3`. -/
def db63c3_40 : Bank ℕ :=
  .fork db63c3_38 db63c3_39

/-- A part of `db63c3`. -/
def db63c3_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed6767)
      (.leaf 0x644e73f38a65a2b5d15c889)) (.leaf 0x68fe98b49d)) (.fork (.leaf 0x29f52ca91f)
      (.leaf 0x1e82bf9))) (.fork (.fork (.leaf 0x322390f) (.leaf 0xe2a70b3809bb4dbc)) (.fork
      (.leaf 0x64059face7) (.leaf 0x1a3f701a95535c889)))) (.fork (.fork (.fork (.leaf 0x1c6ae33)
      (.leaf 0x8a144e1b7c95b)) (.fork (.leaf 0x24daa7f)
      (.leaf 0x38c5923c00ce8a2e8f4271538a1bcaa59))) (.fork (.fork (.leaf 0x530cf46749)
      (.leaf 0x9b2373996c973)) (.fork (.leaf 0x571609b011) (.leaf 0x1c68e0c6dda954efc72a)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1516a85) (.leaf 0x95f))
      (.leaf 0x137a93138097a4771)) (.fork (.leaf 0x2b42987) (.leaf 0x16e5))) (.fork (.fork
      (.leaf 0x2b5cf1e6ef) (.leaf 0x24bae03)) (.fork (.leaf 0x6d55c6ee17)
      (.leaf 0x1172702af555b6a544dfa67d2e07a7)))) (.fork (.fork (.fork (.leaf 0x24af255)
      (.leaf 0x1a3ec9345f9e9caeb)) (.fork (.leaf 0x5af57aabbb) (.leaf 0xeb6701))) (.fork (.fork
      (.leaf 0x1fee851) (.leaf 0xb9e)) (.fork (.leaf 0x524e4c723b) (.leaf 0x1065)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x116a8b1) (.leaf 0x25c92e096e))
      (.leaf 0x6d5f01b7ef)) (.fork (.leaf 0x44352ca95b) (.leaf 0x13a89cf32ed50896c))) (.fork (.fork
      (.leaf 0x1063) (.leaf 0x65d2a292e485a)) (.fork (.leaf 0x52edc5addb)
      (.leaf 0x68be2e513971938b1c14bda5ec29553568bb3d39e70ef272b)))) (.fork (.fork (.fork
      (.leaf 0x207b039) (.leaf 0x89244420b9034807)) (.fork (.leaf 0x373d73eb6d)
      (.leaf 0x40f538e8af))) (.fork (.fork (.leaf 0x2ab50fa805) (.leaf 0xf4c79c)) (.fork
      (.leaf 0x51f626b121) (.leaf 0x190e8b334195b4ad8))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1944ca0) (.leaf 0x26ac859)) (.fork (.leaf 0x373d50ea55)
      (.leaf 0x180eb7bdba6bbf4c48bfc5f20c2f0671b2e290ea79d))) (.fork (.fork (.leaf 0x419cf4e725)
      (.leaf 0x24bb10f)) (.fork (.leaf 0x5bd5e9af07) (.leaf 0x38cdc54e1e70b274d340829)))) (.fork
      (.fork (.fork (.leaf 0x29634ad) (.leaf 0xf4879f323d6e8944)) (.fork (.leaf 0x48d598acab)
      (.leaf 0x41820aca66))) (.fork (.fork (.leaf 0x291a889) (.leaf 0x32c1958caa)) (.fork
      (.leaf 0x5b0e6f7367) (.leaf 0x8bd457a21c95f))))))

/-- A part of `db63c3`. -/
def db63c3_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x106682d) (.leaf 0x26c4bba))
      (.leaf 0x646eddb6c3)) (.fork (.leaf 0x1c2e9b7) (.leaf 0x321ad05))) (.fork (.fork
      (.leaf 0xdab6d536a5b50) (.leaf 0x71b3889c1cde6)) (.fork (.leaf 0x45d5c5adbf)
      (.leaf 0x9abbd310ac832)))) (.fork (.fork (.fork (.leaf 0x1e76f35)
      (.leaf 0x2fd56d282138499f49b3)) (.fork (.leaf 0x5ad555aaa3) (.leaf 0x9c849e1e60e18))) (.fork
      (.fork (.leaf 0x6474f3a775) (.leaf 0xc874599a0cadb)) (.fork (.leaf 0x48d6243111)
      (.leaf 0x22fd17a719b0052b6825))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1750ba6)
      (.leaf 0x0)) (.leaf 0x13ac94a3d31c687a3)) (.fork (.leaf 0x64853a299f)
      (.leaf 0x6d4301d80dc035bdebbf17f830bcf9c6c7a3))) (.fork (.fork (.leaf 0x1c5679d)
      (.leaf 0x273ef3f)) (.fork (.leaf 0x4e7de7eee5) (.leaf 0x347f91da4aa67d16a7a7)))) (.fork
      (.fork (.fork (.leaf 0x13729b84dba6d936a) (.leaf 0x16e0b6b2eed0ec75e)) (.fork
      (.leaf 0x368abf7) (.leaf 0x1c3ad05))) (.fork (.fork (.leaf 0x498511284d) (.leaf 0xc8e))
      (.fork (.leaf 0x64264f3265) (.leaf 0xd07)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x134a99f) (.leaf 0x17bcbd5)) (.leaf 0x96e4b225192506e3)) (.fork (.leaf 0x4a4d3a6965)
      (.leaf 0x6d41136783))) (.fork (.fork (.leaf 0x1917) (.leaf 0x10aa82d)) (.fork
      (.leaf 0x6425c32e05) (.leaf 0x68d3465910a4645d2078e375e82f391148884149e9cf3877e)))) (.fork
      (.fork (.fork (.leaf 0x8a1450227d13c) (.leaf 0x2918a93)) (.fork (.leaf 0x49757aab93)
      (.leaf 0x1980c02575a5e117e7a3))) (.fork (.fork (.leaf 0x1bca829) (.leaf 0xa4c3bcd97ca92))
      (.fork (.leaf 0x5fee2d7143) (.leaf 0x5b7e4f916b682aa912be874))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1b9edcd) (.leaf 0x15d2a5d45ca0b48b1)) (.fork (.leaf 0x4045532a67)
      (.leaf 0xc076026de917c8333c41e10e3445d20c8f4e725))) (.fork (.fork (.leaf 0x252a7a5)
      (.leaf 0x4e29e54783)) (.fork (.leaf 0x45e60c2fe9) (.leaf 0x2fe17789bf)))) (.fork (.fork
      (.fork (.leaf 0x16ecb755ba2dcd6e4) (.leaf 0x180ac00337d78caae)) (.fork (.leaf 0x274ecb7)
      (.leaf 0x4d426792b0944))) (.fork (.fork (.leaf 0x5fad13687d) (.leaf 0xa5e52ea9714b4)) (.fork
      (.leaf 0x6d2674338d) (.leaf 0x75f))))))

/-- A part of `db63c3`. -/
def db63c3_43 : Bank ℕ :=
  .fork db63c3_41 db63c3_42

/-- A part of `db63c3`. -/
def db63c3_44 : Bank ℕ :=
  .fork db63c3_40 db63c3_43

/-- A part of `db63c3`. -/
def db63c3_45 : Bank ℕ :=
  .fork db63c3_37 db63c3_44

/-- A part of `db63c3`. -/
def db63c3_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4271f) (.leaf 0x8b5))
      (.leaf 0x5bb697b481)) (.fork (.leaf 0x648d176889) (.leaf 0x6473235918))) (.fork (.fork
      (.leaf 0x2fdf7eb) (.leaf 0x1b52da433f55989b4)) (.fork (.leaf 0x566d9becc9)
      (.leaf 0xd1fa95528a8af)))) (.fork (.fork (.fork (.leaf 0x1c1ee0d) (.leaf 0x7663ae1c80e046e5))
      (.fork (.leaf 0x221ea81) (.leaf 0x648d7f0bbc))) (.fork (.fork (.leaf 0x274a79b)
      (.leaf 0xa4344f978c87f)) (.fork (.leaf 0x4a5e0ceff9) (.leaf 0x9273fd5954965))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x137e9bd) (.leaf 0x97b)) (.leaf 0x88c4439b7872b)) (.fork
      (.leaf 0x4e45372973) (.leaf 0x6d42716cfd65c32d9968ad154425c92e095b))) (.fork (.fork
      (.leaf 0x226cf066d9) (.leaf 0x1762b7f)) (.fork (.leaf 0x6495c6ee03)
      (.leaf 0x6d4a526f49710b3f14f884c)))) (.fork (.fork (.fork (.leaf 0x22d3167)
      (.leaf 0x3200acf)) (.fork (.leaf 0x51c5762ba7) (.leaf 0x20cee207061e9ce9872e))) (.fork (.fork
      (.leaf 0x38cd176825) (.leaf 0x295d166)) (.fork (.leaf 0x643e2cf149) (.leaf 0x14aa7a7))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10f2877) (.leaf 0x38bc8ae))
      (.leaf 0x6d2edd76d7)) (.fork (.leaf 0x3c85352945) (.leaf 0x70f3851908824))) (.fork (.fork
      (.leaf 0x3b07d81) (.leaf 0x718b465802ae94e8a0b4f42)) (.fork (.leaf 0x4a15c56dc5)
      (.leaf 0x347fa32ae94e2e6fd288934446222f05a7a13cd1958adb52c22250367a7)))) (.fork (.fork (.fork
      (.leaf 0x1e9ef4d) (.leaf 0x17feb734159c4c9c7)) (.fork (.leaf 0x60055c2aaf)
      (.leaf 0x180e9c749d60c8f3870bb7959facca4129e74f06752))) (.fork (.fork (.leaf 0x68e4f42779)
      (.leaf 0xade3329766752)) (.fork (.leaf 0x4a0e2d310f) (.leaf
      (words [0xa7c4b222f9178797, 0xc58cc26012f055b6, 0xa4e2f517582ebd11, 0x5d4e9274139e94a4,
      0xa])))))) (.fork (.fork (.fork (.fork (.leaf 0x5ea2f497a0bce) (.leaf 0x4c325f12bc7fd))
      (.fork (.leaf 0x2dad4a6a3f) (.leaf 0x5bcadd117a8b8450226aa55))) (.fork (.fork
      (.leaf 0x1e8679b) (.leaf 0x2252fe9)) (.fork (.leaf 0x5685e26efd) (.leaf 0x3d257a299e))))
      (.fork (.fork (.fork (.leaf 0x139a9cc4e5a729392) (.leaf 0x3449a1a6782f6d120778)) (.fork
      (.leaf 0x382d9e6c85) (.leaf 0x2b26cc9))) (.fork (.fork (.leaf 0x26ae857)
      (.leaf 0xc005ba20b0e28)) (.fork (.leaf 0x68be50b26d) (.leaf 0x1a1d))))))

/-- A part of `db63c3`. -/
def db63c3_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0x36a47a2))
      (.leaf 0x6036bbb5a1)) (.fork (.leaf 0x2f45342929) (.leaf 0x26febd9))) (.fork (.fork
      (.leaf 0xd10687b439a1a) (.leaf 0xe2f6cf32196dca5649f22c8e1c)) (.fork (.leaf 0x3d05c52da7)
      (.leaf 0x79522b910c82d4112064ef2703)))) (.fork (.fork (.fork (.leaf 0x77f3bf1df4ef8)
      (.leaf 0x290947a803375997c977)) (.fork (.leaf 0x4e555aaa85)
      (.leaf 0x15c8ae15702b7d38d833b879bcacb46562b5d3709b64bea5950f272b))) (.fork (.fork
      (.leaf 0x5b04ee275d) (.leaf 0xb6f3879a0c9bf)) (.fork (.leaf 0x688608f03d)
      (.leaf 0xdbb5fca6a916a7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1566aaf)
      (.leaf 0xbf8)) (.leaf 0x138c93a3cb1c28785)) (.fork (.leaf 0x2da29b3)
      (.leaf 0x9d7cdb26c535e9aa373196ccb454425bd0ae7a3))) (.fork (.fork (.leaf 0x3324ea2701)
      (.leaf 0x2d6edf7)) (.fork (.leaf 0x419de9eecd) (.leaf 0x16f3b76d1fa8f0c02574a56d1768b5))))
      (.fork (.fork (.fork (.leaf 0x250727d) (.leaf 0xf3679632396ee82e)) (.fork
      (.leaf 0x5f7d7bebc5) (.leaf 0x20b2bf9))) (.fork (.fork (.leaf 0x221e84f) (.leaf 0xb6a))
      (.fork (.leaf 0x5b0e4cb24f) (.leaf 0x6d41e9af064a29e14ed0766)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1296947) (.leaf 0xd15e885c1ee02)) (.leaf 0x6d4f247905)) (.fork
      (.leaf 0x458537295f) (.leaf 0x2e292b472a))) (.fork (.fork (.leaf 0x135b)
      (.leaf 0x5ef26b912c77e)) (.fork (.leaf 0x570dc46de5)
      (.leaf 0x38c97b0aca558295516a89244421350587a7)))) (.fork (.fork (.fork (.leaf 0x20bb057)
      (.leaf 0x7063809b78a55)) (.fork (.leaf 0x401d74eb7f) (.leaf 0x93fc19e0a0ef270b385128c825)))
      (.fork (.fork (.leaf 0x17be895) (.leaf 0xec1b0057eea3f)) (.fork (.leaf 0x5b5e2c3137)
      (.leaf 0x49fe2e9166714b2c55b484b3ce1dd4eac72e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x198acbf) (.leaf 0x2b4d48e8a340b979c889)) (.fork (.leaf 0x387d5aea55)
      (.leaf 0x1b54c06dbde2f90613d31e88ee071f))) (.fork (.fork (.leaf 0x459cf1e72b)
      (.leaf 0x2d7b137)) (.fork (.leaf 0x603de9af11) (.leaf 0x387937e75e)))) (.fork (.fork (.fork
      (.leaf 0x15a2ad0567ab3959a) (.leaf 0x13ac9d132d5510970)) (.fork (.leaf 0x49f5a0acab)
      (.leaf 0x30017b0bc4))) (.fork (.fork (.leaf 0x2b36883) (.leaf 0x40fa079038)) (.fork
      (.leaf 0x603e75f373) (.leaf 0x347ae307012f3d4aa99e))))))

/-- A part of `db63c3`. -/
def db63c3_48 : Bank ℕ :=
  .fork db63c3_46 db63c3_47

/-- A part of `db63c3`. -/
def db63c3_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xec275f) (.leaf 0x139f9c532d114c886))
      (.leaf 0x649698b495)) (.fork (.leaf 0x717d15e8a5) (.leaf 0x150ea41))) (.fork (.fork
      (.leaf 0x31f58f8) (.leaf 0x2fe17a0bbc5d42e51714b6c)) (.fork (.leaf 0x5fcda0acdf)
      (.leaf 0x68fd4aa77f)))) (.fork (.fork (.fork (.leaf 0x71b38d1c64e30) (.leaf 0x7893c21d98945))
      (.fork (.leaf 0x24baa7b) (.leaf 0x324717c8b8c19d5ae97d4129e98f3072f))) (.fork (.fork
      (.leaf 0x52d4f3a747) (.leaf 0x92a3fc9954963)) (.fork (.leaf 0x564e037011)
      (.leaf 0xd1ce48d7b0a554d5a2f917877f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14faa7b)
      (.leaf 0xe37)) (.leaf 0x26dd25678737d978c769)) (.fork (.leaf 0x53053a2977) (.leaf 0xc85)))
      (.fork (.fork (.leaf 0x2a3ce8e6ed) (.leaf 0x245edcf)) (.fork (.leaf 0x6d2dc56e17)
      (.leaf 0x347f920b6ad2e9c2ce015eaa6f53407a7)))) (.fork (.fork (.fork (.leaf 0x248f243)
      (.leaf 0x1a3ac9145e9e94ae9)) (.fork (.leaf 0x2b86bb3) (.leaf 0x5bb2dd56e8))) (.fork (.fork
      (.leaf 0x3d1516a833) (.leaf 0x1285917ae7d5a2965)) (.fork (.leaf 0x4e7e50b22f)
      (.leaf 0x8be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x45a22c91608ae)
      (.leaf 0x38bfa25)) (.leaf 0x6cfefe77eb)) (.fork (.leaf 0x208e9b9) (.leaf 0x45e1710958)))
      (.fork (.fork (.leaf 0x1013) (.leaf 0x12bc72e)) (.fork (.leaf 0x52bdc3edd9)
      (.leaf 0x68e1c64e0a5ed29f13568b5457222505882240da010f4e77b)))) (.fork (.fork (.fork
      (.leaf 0x206702f) (.leaf 0x89044320b1030805)) (.fork (.leaf 0x36956eab6b)
      (.leaf 0x648ede6c03))) (.fork (.fork (.leaf 0x27451727fb) (.leaf 0x15b4ad0)) (.fork
      (.leaf 0x4eb62ff119) (.leaf 0x649a2fcf3e4d4251116a7a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x190ac83) (.leaf 0x124691e4441ff084d)) (.fork (.leaf 0x1976a89)
      (.leaf 0x106682c1e74e4071e))) (.fork (.fork (.leaf 0x4134f1a71f) (.leaf 0x3013061)) (.fork
      (.leaf 0x5bade86f07) (.leaf 0x2492966)))) (.fork (.fork (.fork (.leaf 0x293f49b)
      (.leaf 0x8b8457206d0087fa)) (.fork (.leaf 0x45259d2ca3) (.leaf 0x45aa2c072e))) (.fork (.fork
      (.leaf 0x4ebd17e85b) (.leaf 0x324517a)) (.fork (.leaf 0x760e527289)
      (.leaf 0x1b509c5c141e6aad154a252d15e74c))))))

/-- A part of `db63c3`. -/
def db63c3_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1052823) (.leaf 0x1e24ecc))
      (.leaf 0x643edc36bd)) (.fork (.leaf 0x1c069a5) (.leaf 0x291acc5))) (.fork (.fork
      (.leaf 0x347fa3d) (.leaf 0x17bcbca)) (.fork (.leaf 0x45a5c42dbf)
      (.leaf 0x32496f471a22f91748b8)))) (.fork (.fork (.fork (.leaf 0x1e62f2d) (.leaf 0x2d789a3))
      (.fork (.leaf 0x2b5ea9f) (.leaf 0x9cac9fde62e14))) (.fork (.fork (.leaf 0x63ecef6771)
      (.leaf 0xd0d3ca99f4acf)) (.fork (.leaf 0x76060c3057) (.leaf 0x82d38b1b767a7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1714b88) (.leaf 0xefe)) (.leaf 0x27552927a538c98047a1))
      (.fork (.leaf 0x64253729a5) (.leaf 0x3c41e0c945))) (.fork (.fork (.leaf 0x1c06775)
      (.leaf 0x26eef17)) (.fork (.leaf 0x4ddde2eee5) (.leaf 0x19185e82681176770)))) (.fork (.fork
      (.fork (.leaf 0x26cb363) (.leaf 0x14aca5132f9752746)) (.fork (.leaf 0x3452bdf)
      (.leaf 0x2b5ebdf))) (.fork (.fork (.leaf 0x2476851) (.leaf 0xb745b91e86f07)) (.fork
      (.leaf 0x600e50b255) (.leaf 0x6d45e0ed04)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x130e981) (.leaf 0x648d7b0bd5)) (.leaf 0x85a42820c90506d9)) (.fork
      (.leaf 0x49fd37e965) (.leaf 0x138b65da6cd2e489b))) (.fork (.fork (.leaf 0x17e3)
      (.leaf 0xe9272b)) (.fork (.leaf 0x5bcdc66ded) (.leaf 0x1c6ce0e52aa2b8f4e77e)))) (.fork (.fork
      (.fork (.leaf 0x2255128) (.leaf 0x270537888b3b9996ca8b)) (.fork (.leaf 0x492577ab93)
      (.leaf 0x104681ebfd97ee82d))) (.fork (.fork (.leaf 0x1b7a829) (.leaf 0x8bf32852bc79d)) (.fork
      (.leaf 0x5bde2ff139) (.leaf 0x5b7eb2b4ac93e3871a0a8743d11e38ef4766))))) (.fork (.fork (.fork
      (.fork (.leaf 0x6df36f1b74db8) (.leaf 0x15c6a57459a09c8a7)) (.fork (.leaf 0x3fcd4f6a67)
      (.leaf 0x6035e228b5))) (.fork (.fork (.leaf 0x250a797) (.leaf 0x9bb3c5979c771)) (.fork
      (.leaf 0x4486012feb) (.leaf 0x300537e72e)))) (.fork (.fork (.fork (.leaf 0x2db36d7)
      (.leaf 0x16f0b73334d774aa2)) (.fork (.leaf 0x4dfd9e6cbb) (.leaf 0x117b5e8268116279d))) (.fork
      (.fork (.leaf 0x5bc5172873) (.leaf 0x9d74eb27513a6)) (.fork (.leaf 0x68fe75b385)
      (.leaf 0x1e92f06))))))

/-- A part of `db63c3`. -/
def db63c3_51 : Bank ℕ :=
  .fork db63c3_49 db63c3_50

/-- A part of `db63c3`. -/
def db63c3_52 : Bank ℕ :=
  .fork db63c3_48 db63c3_51

/-- A part of `db63c3`. -/
def db63c3_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe92747) (.leaf 0x1a35))
      (.leaf 0x641e94f493)) (.fork (.leaf 0x68d516a897) (.leaf 0x105e81b))) (.fork (.fork
      (.leaf 0x300b7ff) (.leaf 0x115c89a44321c9094822)) (.fork (.leaf 0x2baeccf)
      (.leaf 0x5bcd806bd0)))) (.fork (.fork (.fork (.leaf 0x1c46e1d) (.leaf 0xaae55229a14a891f))
      (.fork (.leaf 0x22beacf) (.leaf 0x603a4ff17e89baef95ae97d4ada2d51067993a41d1ce3e701))) (.fork
      (.fork (.leaf 0x521cece749) (.leaf 0x56ea08489d)) (.fork (.leaf 0x4e8e0bb001)
      (.leaf 0xb79c5fa2f917a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1482a3f)
      (.leaf 0xaa4)) (.leaf 0x26c524a78137a977475b)) (.fork (.leaf 0x525534a97d)
      (.leaf 0x301b5dfad1bd21e18eff))) (.fork (.fork (.leaf 0x267cede6e3) (.leaf 0x1e0ada7)) (.fork
      (.leaf 0x68cdc56e0d) (.leaf 0x3b03c60d1fe8beba13a08324162078f40)))) (.fork (.fork (.fork
      (.leaf 0x22f7179) (.leaf 0x344d90e8b33cd9a0cadb)) (.fork (.leaf 0x2942ba7)
      (.leaf 0x79f3c1dc06aa44ada51515e79d))) (.fork (.fork (.leaf 0x3c1d0ee833) (.leaf
      (words [0xb9354029f924c854, 0xc32e1665b32d1738, 0xcede70f0c7793b29, 0x3b49d645f03c8003,
      0xf2b6b5b326fd2859, 0xda568c2fe97]))) (.fork (.leaf 0x718e2e7169)
      (.leaf 0x1c5eb745b8adc11668b244f998abf84e022c0f4e798)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x111a889) (.leaf 0x5feaff17f4)) (.leaf 0x646f0077db)) (.fork (.leaf 0x1fee969)
      (.leaf 0x9ca4e29968854))) (.fork (.fork (.leaf 0xec9) (.leaf 0x1034702)) (.fork
      (.leaf 0x51e5bdaddd)
      (.leaf 0x68ff469a32d0dce2dc64e0e70532b17f2bdc56529f137c9ae4a22240f4e77b)))) (.fork (.fork
      (.fork (.leaf 0x8014001ffcffc) (.leaf 0x180eb7b4199c6c9d1)) (.fork (.leaf 0x3446adb)
      (.leaf 0x180e71b385dbca825))) (.fork (.fork (.leaf 0x247d00e7fd) (.leaf 0xb78334d774aa2))
      (.fork (.leaf 0x4d9e26f11b) (.leaf 0x1e84cac5efa6b92b67a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17babdb) (.leaf 0x6f23769b78825)) (.fork (.leaf 0x2f1d55ea41)
      (.leaf 0xf0670136f0f3a74b))) (.fork (.fork (.leaf 0x4044ea271f) (.leaf 0x2b77043)) (.fork
      (.leaf 0x574de86efd) (.leaf 0x94938c98047a6)))) (.fork (.fork (.fork (.leaf 0x28e5470)
      (.leaf 0x1c68da830051707a0)) (.fork (.leaf 0x3cb59fac8f) (.leaf 0x1d48e9072a))) (.fork (.fork
      (.leaf 0x4e2d136855) (.leaf 0xca3)) (.fork (.leaf 0x6d2650b279) (.leaf 0x82c3cade0cacb))))))

/-- A part of `db63c3`. -/
def db63c3_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a3)
      (.leaf 0x417207aada56b2094e5c725)) (.leaf 0x6cf6b8b5bb)) (.fork (.leaf 0x198a97b)
      (.leaf 0x22cad05))) (.fork (.fork (.leaf 0x3463a2f) (.leaf 0x11748a644921f90ac82e)) (.fork
      (.leaf 0x4485bb2dbb) (.leaf 0x68e22faf48)))) (.fork (.fork (.fork (.leaf 0x1e26f11)
      (.leaf 0x2b3d5948093789994983)) (.fork (.leaf 0x52c55b6a93) (.leaf 0x20cee1456ba5f504a72b)))
      (.fork (.fork (.leaf 0x5ffcf2e765) (.leaf 0x9343b69954a81)) (.fork (.leaf 0x68f60cf03d)
      (.leaf 0x1c64e2c6dda2d4f4e72e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x15b2ad7)
      (.leaf 0x97d)) (.leaf 0x27412887a038a17f0797)) (.fork (.leaf 0x2fca9af)
      (.leaf 0xd9fd6f22f517888741112be89b))) (.fork (.fork (.leaf 0x3414f1a701) (.leaf 0x2de6e33))
      (.fork (.leaf 0x49a5e42edb) (.leaf 0x2f517a69a4)))) (.fork (.fork (.fork (.leaf 0x252f291)
      (.leaf 0x127c93932a972684a)) (.fork (.leaf 0x3202bd5) (.leaf 0x291abd5))) (.fork (.fork
      (.leaf 0x2282883) (.leaf 0x1271)) (.fork (.leaf 0x5bae517251) (.leaf 0x341114e78d))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12de96d) (.leaf 0xf48))
      (.leaf 0x71b747ba2b)) (.fork (.leaf 0x2492969) (.leaf 0x38714a8829))) (.fork (.fork
      (.leaf 0x14b7) (.leaf 0xee4)) (.fork (.leaf 0x5addbeeded)
      (.leaf 0x68e324b6f345f22e911082d)))) (.fork (.fork (.fork (.leaf 0x888443a21910a)
      (.leaf 0x126c931443995ca7d)) (.fork (.leaf 0x44ad766b8b)
      (.leaf 0x26e136a93fc145e84ef271120b0ed4724))) (.fork (.fork (.leaf 0x337d0fe81b)
      (.leaf 0x7a2323d2948bf)) (.fork (.leaf 0x5ba62e3135) (.leaf 0x714b808f4e775))))) (.fork
      (.fork (.fork (.fork (.leaf 0x19d0ce6) (.leaf 0x2b6549a8a940e97b4897)) (.fork
      (.leaf 0x1dfaa9f) (.leaf 0x71a3851c0672e))) (.fork (.fork (.leaf 0x249275b)
      (.leaf 0x9213789764753)) (.fork (.leaf 0x6d35e8af31) (.leaf 0xb7045ae21ed055682a5137e84e))))
      (.fork (.fork (.fork (.leaf 0xaea574aba15ce) (.leaf 0x29854b8660aea1520978)) (.fork
      (.leaf 0x4d5d99ecb5) (.leaf 0x5e22ab10f8764))) (.fork (.fork (.leaf 0x2bba8bf)
      (.leaf 0x494249d248)) (.fork (.leaf 0x68a6733385) (.leaf 0x1a3d7a4bc18ee8772))))))

/-- A part of `db63c3`. -/
def db63c3_55 : Bank ℕ :=
  .fork db63c3_53 db63c3_54

/-- A part of `db63c3`. -/
def db63c3_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea771) (.leaf 0x347e897))
      (.leaf 0x71869734af)) (.fork (.leaf 0x2bad3a691f) (.leaf 0x24aabc5))) (.fork (.fork
      (.leaf 0x323b919) (.leaf 0x82e4122068ff8)) (.fork (.leaf 0x688da0acf3)
      (.leaf 0x71b38094aa8ae)))) (.fork (.fork (.fork (.leaf 0x1d9aec7) (.leaf 0x2490967)) (.fork
      (.leaf 0x49fd5aea7d) (.leaf 0x5feebb95c06f33789992a9c4c326112b6756))) (.fork (.fork
      (.leaf 0x56b4eea757) (.leaf 0xaca3789994981)) (.fork (.leaf 0x5ad604b01b)
      (.leaf 0x574a2fd05a82c3d21c68e2c6dda95535472a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x153ea9b) (.leaf 0x72b)) (.leaf 0x138493638317b8779)) (.fork (.leaf 0x5705372987)
      (.leaf 0x6d4701b6f7aefd68e0c2cfb))) (.fork (.fork (.leaf 0x1796769) (.leaf 0x24fee1f)) (.fork
      (.leaf 0x718dc56e23) (.leaf 0xd1faf55796adb4e1267d16a7a7)))) (.fork (.fork (.fork
      (.leaf 0x24d7269) (.leaf 0x2709370929)) (.fork (.leaf 0x5b3d7bebc1) (.leaf 0x10fe81b)))
      (.fork (.fork (.leaf 0x206688b) (.leaf 0x3799bc4ddc6ec2db14a8823)) (.fork
      (.leaf 0x52f651b23d) (.leaf 0xe2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x117e8b9) (.leaf 0x367aad7)) (.leaf 0x71a701b7f3)) (.fork (.leaf 0x44652e295f)
      (.leaf 0x68c17b49aa))) (.fork (.fork (.leaf 0x1147) (.leaf 0x6672a7930c756)) (.fork
      (.leaf 0x5315c6addb) (.leaf 0x6d41c14bda52aa6ad174891416206d00a779)))) (.fork (.fork (.fork
      (.leaf 0x2093047) (.leaf 0x9ae4d2257929491d)) (.fork (.leaf 0x3b7572ab77) (.leaf 0xbb1)))
      (.fork (.fork (.leaf 0x2b85162807) (.leaf 0xe3471795a89bc)) (.fork (.leaf 0x52e62e3121)
      (.leaf 0x5b32ba538578338c1bcabde5ee2b695389734162094f4e77c))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1962cad) (.leaf 0x28f0877)) (.fork (.leaf 0x379553aa59)
      (.leaf 0x180eb74c5fe0cce36))) (.fork (.fork (.leaf 0x44acea672b) (.leaf 0x28fb135)) (.fork
      (.leaf 0x5f7de42f13) (.leaf 0x38797f09bf)))) (.fork (.fork (.fork (.leaf 0xa6353129854c0)
      (.leaf 0x106282c3265700a68)) (.fork (.leaf 0x48f598acb1) (.leaf 0xb795ba1778aa4))) (.fork
      (.fork (.leaf 0x293a897) (.leaf 0x3861c2ce14)) (.fork (.leaf 0x5bde75f369) (.leaf 0xecb))))))

/-- A part of `db63c3`. -/
def db63c3_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10a284b) (.leaf 0x22c91608ae))
      (.leaf 0x648edef6bd)) (.fork (.leaf 0x1d9694b) (.leaf 0xef87773b41d8c833))) (.fork (.fork
      (.leaf 0xe32718b8c1c5e) (.leaf 0x8bf45aa28511a)) (.fork (.leaf 0x48d5bb6dc5)
      (.leaf 0x22fce3265b2a21112856416a0910367a7)))) (.fork (.fork (.fork (.leaf 0x1e86f3f)
      (.leaf 0x2fd56d282138499f49b7)) (.fork (.leaf 0x5b5559aaa5)
      (.leaf 0x687afdd5beacace3a4eb17a79737899948bf3c19d44e54720))) (.fork (.fork
      (.leaf 0x6494f4a775) (.leaf 0x648a2f4aeb)) (.fork (.leaf 0x4946273111)
      (.leaf 0x252717a71530092b68be45e22e90507a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1782bbb)
      (.leaf 0x7503a31ca0e3c6d9)) (.fork (.leaf 0x688d3869ab) (.leaf 0x38d94b08b5))) (.fork (.fork
      (.leaf 0x1de674b) (.leaf 0x2fbef11)) (.fork (.leaf 0x529de62ef3)
      (.leaf 0x1a3fc91267d16a7a7)))) (.fork (.fork (.fork (.leaf 0x26f7379)
      (.leaf 0x17f8bf72f1d100768)) (.fork (.leaf 0x7605802bf7) (.leaf 0x2492cb1))) (.fork (.fork
      (.leaf 0x49fd14e84d) (.leaf 0x1da8ec0724)) (.fork (.leaf 0x646e517265) (.leaf 0x1165))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x135e9a9) (.leaf 0xbc0))
      (.leaf 0xa8453d294947c6ed)) (.fork (.leaf 0x26e2973) (.leaf 0xaca3789994984))) (.fork (.fork
      (.leaf 0x1c6b) (.leaf 0x12f295b)) (.fork (.leaf 0x644dc46e05)
      (.leaf 0x68d34656f3949c5c1c04bde52c26b92b68be4441e70efc77c)))) (.fork (.fork (.fork
      (.leaf 0x2291146) (.leaf 0x2d78aa7)) (.fork (.leaf 0x4dad78ab9f) (.leaf 0x833b859bb4825)))
      (.fork (.fork (.leaf 0x380d116829) (.leaf 0x414a090724)) (.fork (.leaf 0x60162eb143)
      (.leaf 0x1c6ed0652aa1d4f4e78f))))) (.fork (.fork (.fork (.fork (.leaf 0x1bcade3)
      (.leaf 0x2bb54c28bd41898048b9)) (.fork (.leaf 0x207aa6d)
      (.leaf 0x1b54da85fb9c68e14568a964eca703))) (.fork (.fork (.leaf 0x26f6775)
      (.leaf 0x9cf3cf97ec797)) (.fork (.leaf 0x4a0e0a2ff7) (.leaf 0x1b524dfa2d0f0875c)))) (.fork
      (.fork (.fork (.leaf 0x2de76f1) (.leaf 0x1926c8e339d7a89a4)) (.fork (.leaf 0x521d9becc1)
      (.leaf 0x3cf9e2ea554a2a2bd11072f))) (.fork (.fork (.leaf 0x602517287d)
      (.leaf 0xaef5772bb15d6)) (.fork (.leaf 0x5b0e92747f) (.leaf 0xaa9))))))

/-- A part of `db63c3`. -/
def db63c3_58 : Bank ℕ :=
  .fork db63c3_56 db63c3_57

/-- A part of `db63c3`. -/
def db63c3_59 : Bank ℕ :=
  .fork db63c3_55 db63c3_58

/-- A part of `db63c3`. -/
def db63c3_60 : Bank ℕ :=
  .fork db63c3_52 db63c3_59

/-- A part of `db63c3`. -/
def db63c3_61 : Bank ℕ :=
  .fork db63c3_45 db63c3_60

/-- A part of `db63c3`. -/
def db63c3_62 : Bank ℕ :=
  .fork db63c3_30 db63c3_61

/-- A part of `db63c3`. -/
def db63c3_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xdc86e2) (.leaf 0xf44))
      (.leaf 0x5b1692b481)) (.fork (.leaf 0x641513a889) (.leaf 0xb765baadd16e4))) (.fork (.fork
      (.leaf 0x2deb6f3) (.leaf 0x1a3ad1833cd7b49aa)) (.fork (.leaf 0x526d9e6cc1)
      (.leaf 0x760747f37e7a73cf97f2a554e4a2d0f4c7a2)))) (.fork (.fork (.fork (.leaf 0x1becdf4)
      (.leaf 0x2bb54c28bd41898048bb)) (.fork (.leaf 0x41355aaa67) (.leaf 0x8bec43dc66825))) (.fork
      (.fork (.leaf 0x26fe77b) (.leaf 0x94938c98047a3)) (.fork (.leaf 0x4a2e0baff7)
      (.leaf 0xa61d21d5229bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x4dc26d93689b2)
      (.leaf 0x9af)) (.leaf 0x5452a014b06ef)) (.fork (.leaf 0x4ded346973) (.leaf 0x1806bf9)))
      (.fork (.fork (.leaf 0x2014dda6d9) (.leaf 0x154aa55)) (.fork (.leaf 0x646dc5ae03)
      (.leaf 0x3469a32949c5d5c6ee34706b8097bca554d72220f3877e)))) (.fork (.fork (.fork
      (.leaf 0x22bf15d) (.leaf 0x2fbcab1)) (.fork (.leaf 0x4dfd7b2b9f)
      (.leaf 0x180e71b3851252825))) (.fork (.fork (.leaf 0x383512a829) (.leaf 0x2b75042)) (.fork
      (.leaf 0x603e2fb141) (.leaf 0x34194aa7a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10ae855) (.leaf 0x114a819)) (.leaf 0x6886db36cf)) (.fork (.leaf 0x3bcd2f694b)
      (.leaf 0xf0c7813b19b48945))) (.fork (.fork (.leaf 0x38cbc5f) (.leaf 0x2ded6e2b6756626d0f08))
      (.fork (.leaf 0x4975c06dc5) (.leaf 0xda8686e70b282711270d1288904191e3cef8778)))) (.fork
      (.fork (.fork (.leaf 0x1e8af41) (.leaf 0x17fab714149c449bd)) (.fork (.leaf 0x5ba55c2aa5)
      (.leaf
      (words [0x79d3c19d58ea872a, 0x5949864c221d904a, 0x9d62bcf2e6f133f5, 0x75b7eb815be9c74,
      0x367ba1ec])))) (.fork (.fork (.leaf 0x68bcf2e779) (.leaf 0x93e32a972684a)) (.fork
      (.leaf 0x49ae2a710d) (.leaf 0x52ea96917c8bac5c9c68e2956d256d0e8828))))) (.fork (.fork (.fork
      (.fork (.leaf 0x5e52f2178cbc4) (.leaf 0x7523a41ca8e406db)) (.fork (.leaf 0x6d453a29b3)
      (.leaf 0x6492de94c48be38d11747a7))) (.fork (.fork (.leaf 0x1dfa757) (.leaf 0x3436f2b)) (.fork
      (.leaf 0x5305e92eef) (.leaf 0x14b28ba3d39e74eac72e)))) (.fork (.fork (.fork
      (.leaf 0x9c84e3a71938a) (.leaf 0x1910c832f3d114772)) (.fork (.leaf 0x36c5932c85)
      (.leaf 0x26d6cb5))) (.fork (.fork (.leaf 0x4a1516a84f) (.leaf 0x42d2141064828)) (.fork
      (.leaf 0x648e52b25d) (.leaf 0xad9))))))

/-- A part of `db63c3`. -/
def db63c3_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef6779) (.leaf 0x3831c04a55))
      (.leaf 0x5baebab597)) (.fork (.leaf 0x2e4d2c6927) (.leaf 0x2522c01))) (.fork (.fork
      (.leaf 0x324b921) (.leaf 0x274538e9bd4d9a6a5118)) (.fork (.leaf 0x6cfda0ecfd)
      (.leaf 0xd173879c04a554e1a6b8ef2703)))) (.fork (.fork (.fork (.leaf 0x1dccee4)
      (.leaf 0x13709b3400197096d)) (.fork (.leaf 0x4d8d546a85) (.leaf 0x301ce3656ba5f52bc825)))
      (.fork (.fork (.leaf 0x5714f1a751) (.leaf 0xbf541099f49b3)) (.fork (.leaf 0x60260c3025)
      (.leaf 0x2dd7294949c4e6218c0153f28fd2c884c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1552aa3) (.leaf 0x95a)) (.leaf 0x26fc77d)) (.fork (.leaf 0x573d38e981)
      (.leaf 0x38d9c668bb))) (.fork (.fork (.leaf 0x17be77d) (.leaf 0x2512e29)) (.fork
      (.leaf 0x71b5c6ae23) (.leaf 0x68fd7aabcb56da67d16a7a7)))) (.fork (.fork (.fork
      (.leaf 0x127893b49d24e5270) (.leaf 0x2b695a0a41)) (.fork (.leaf 0x2dc2bc1)
      (.leaf 0x1306929))) (.fork (.fork (.leaf 0x207a897) (.leaf 0x172ab77)) (.fork
      (.leaf 0x531e52f23d) (.leaf 0x13a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1250926) (.leaf 0x1e929d1)) (.leaf 0x76070137ff)) (.fork (.leaf 0x226e95f)
      (.leaf 0xcfc66a3301958c84))) (.fork (.fork (.leaf 0x1237) (.leaf 0xcdc5e22ab10f8764)) (.fork
      (.leaf 0x531dc6eddd) (.leaf 0x15b0a5545aa2b8f4e79d)))) (.fork (.fork (.fork (.leaf 0x20a704d)
      (.leaf 0x9ae4d2257929491f)) (.fork (.leaf 0x3cfd7eeb75) (.leaf 0x26fd372979))) (.fork (.fork
      (.leaf 0x1782877) (.leaf 0x6d491747a2)) (.fork (.leaf 0x56a629312b)
      (.leaf 0x38c34af946ca2a4712348883d09c54cb14259e70eac72e))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1976cb5) (.leaf 0x15a0a44450179087d)) (.fork (.leaf 0x37dd55ea55)
      (.leaf 0xb7bd3162fee36))) (.fork (.fork (.leaf 0x44fcece72b) (.leaf 0x295f167)) (.fork
      (.leaf 0x5fe5e76f11) (.leaf 0x8bfb87937e829)))) (.fork (.fork (.fork (.leaf 0x298f4c5)
      (.leaf 0x117a8b8328571495a)) (.fork (.leaf 0x49259a6cb1) (.leaf 0x600178caae))) (.fork (.fork
      (.leaf 0x29768b3) (.leaf 0x3bf9df8ef8)) (.fork (.leaf 0x5fee737373)
      (.leaf 0x19235ec2749120778))))))

/-- A part of `db63c3`. -/
def db63c3_65 : Bank ℕ :=
  .fork db63c3_63 db63c3_64

/-- A part of `db63c3`. -/
def db63c3_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea6751) (.leaf 0xda82b45050779))
      (.leaf 0x647697b495)) (.fork (.leaf 0x68fd17e897) (.leaf 0x128e929))) (.fork (.fork
      (.leaf 0x300b803) (.leaf 0x138c9b24cf25d92c4958)) (.fork (.leaf 0x5add9becd5)
      (.leaf 0x19213d09e74ee8772)))) (.fork (.fork (.fork (.leaf 0x1c46e21) (.leaf 0x2f29780927))
      (.fork (.leaf 0x22d2adb) (.leaf 0x419cf38798))) (.fork (.fork (.leaf 0x5254eea74d)
      (.leaf 0xae741597ec8b1)) (.fork (.leaf 0x4eb60cf001) (.leaf 0xdbb601a95516a7a7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x14b2a53) (.leaf 0x16f3)) (.leaf 0x249075f)) (.fork
      (.leaf 0x529536a979) (.leaf 0x5faa084cfa))) (.fork (.fork (.leaf 0x26f4f1a6e3)
      (.leaf 0x1beadaf)) (.fork (.leaf 0x68f5c6ae0d) (.leaf 0xc84df72db305a82338115b699f)))) (.fork
      (.fork (.fork (.leaf 0x22fb17b) (.leaf 0x1a34c8e45d1e88adf)) (.fork (.leaf 0x565577abb3)
      (.leaf 0xd1f649a2fcf4e))) (.fork (.fork (.leaf 0x3c45102833) (.leaf 0x54229e94a4a3e)) (.fork
      (.leaf 0x760e2f7171) (.leaf 0xf4e78f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x112e891) (.leaf 0x68fb24d17e)) (.leaf 0x68aeff77e7)) (.fork (.leaf 0x2002973)
      (.leaf 0x1a24d0d2f6d120778))) (.fork (.fork (.leaf 0xf0f) (.leaf 0x6462dd128882c)) (.fork
      (.leaf 0x524dc0addb) (.leaf 0xd1fe8cb43d38b71938397b6aca53e225d12882d40d9e9cef877b)))) (.fork
      (.fork (.fork (.leaf 0x2007001) (.leaf 0x180eb7b4199c6c9d3)) (.fork (.leaf 0x717d5bead5)
      (.leaf 0xe36602694b3a293fc19e078e144dc26d92f897a))) (.fork (.fork (.leaf 0x26ad1267fd)
      (.leaf 0xd1833cd7b49aa)) (.fork (.leaf 0x4e3e2bf119) (.leaf 0x7a138352b67a7))))) (.fork
      (.fork (.fork (.fork (.leaf 0x17f0bf6) (.leaf 0x77f3bd1d9882d)) (.fork (.leaf 0x30055d2a3f)
      (.leaf 0x6486de8e3445fa2e8f487a0))) (.fork (.fork (.leaf 0x40ccee6725) (.leaf 0x2baf067))
      (.fork (.leaf 0x575de92efd) (.leaf 0xb794d9a6c52959354921db6e36600aef109c825)))) (.fork
      (.fork (.fork (.leaf 0x290f485) (.leaf 0x1c6ada9300d1747a2)) (.fork (.leaf 0x406d9a6c97)
      (.leaf 0x4d526812b491f))) (.fork (.fork (.leaf 0x4e9516a85b) (.leaf 0x2b2d136783)) (.fork
      (.leaf 0x717e50b27f) (.leaf 0x65a2b2d508857))))))

/-- A part of `db63c3`. -/
def db63c3_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x100c804) (.leaf 0x1e68f2a))
      (.leaf 0x71a6baf5cb)) (.fork (.leaf 0x1bb697b) (.leaf 0x24d6cad))) (.fork (.fork
      (.leaf 0x3467a31) (.leaf 0x13a49be4d526092dc946)) (.fork (.leaf 0x4525c02dbb)
      (.leaf 0x1a3f52aa6b911281a)))) (.fork (.fork (.fork (.leaf 0x7983cb9e58f2a)
      (.leaf 0x2b3d5948093789994987)) (.fork (.leaf 0x564d546a99)
      (.leaf 0x419d4b28ba3d39e74eac72e))) (.fork (.fork (.leaf 0x6024f42765)
      (.leaf 0x9bc445996ca8b)) (.fork (.leaf 0x6d2e0bb047) (.leaf 0x1c58dbb4d5a2d4f4e72e)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x15d4ae8) (.leaf 0x15a2))
      (.leaf 0x13a29453d09c54799)) (.fork (.leaf 0x2fe69c3) (.leaf 0x13ae94abcf9c6c7a3))) (.fork
      (.fork (.leaf 0x1bb674b) (.leaf 0x22a2ed1)) (.fork (.leaf 0x4a15e8aedb)
      (.leaf 0xc93dbd298d4c47152f4578a9d14bd25e104a7a7)))) (.fork (.fork (.fork (.leaf 0x252f295)
      (.leaf 0x13949c532d173e854)) (.fork (.leaf 0x6485802bcf) (.leaf 0x2982c01))) (.fork (.fork
      (.leaf 0x22fa8bd) (.leaf 0x1794bc0)) (.fork (.leaf 0x5bd652b24f) (.leaf 0x2716d04))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12e696f) (.leaf 0x1a39))
      (.leaf 0x71a76a3b3d)) (.fork (.leaf 0x499534a969) (.leaf 0x4ebe52b12b832418208cffc))) (.fork
      (.fork (.leaf 0x15c7) (.leaf 0x1024)) (.fork (.leaf 0x5b45c2eded)
      (.leaf 0x34716f36562f7d4aa9a945d22d51107a7)))) (.fork (.fork (.fork (.leaf 0x2237115)
      (.leaf 0x270537888b3b9996ca85)) (.fork (.leaf 0x45457b2b89)
      (.leaf 0x20cf05c8244001e9cef276538d95a0a674e3a7093809be4a2a1d8f4679d))) (.fork (.fork
      (.leaf 0x33ed136819) (.leaf 0xcf2)) (.fork (.leaf 0x5bb62e7137)
      (.leaf 0xb6fd2be8fd47894a49fe4d92519274442218ff87fb32a92cc84b))))) (.fork (.fork (.fork
      (.fork (.leaf 0x19facfb) (.leaf 0x15baa51456a08489d)) (.fork (.leaf 0x1e22ab1)
      (.leaf 0xda86036def5d28be45ca21cf4c6f2b6f14b295e45d1d80eac71f))) (.fork (.fork
      (.leaf 0x249e761) (.leaf 0x92b37d978c765)) (.fork (.leaf 0x6d5de9af2f)
      (.leaf 0x643e232d055e8aef1774a884df9dc8ee075c)))) (.fork (.fork (.fork (.leaf 0x2bbf5dd)
      (.leaf 0x14c6a5e331552897c)) (.fork (.leaf 0x4d8d9a6cb5) (.leaf 0xb754a2a4a2e29))) (.fork
      (.fork (.leaf 0x5b7514a873) (.leaf 0x4a32515288)) (.fork (.leaf 0x68ce74337f)
      (.leaf 0xd1ebd25e0cbd8))))))

/-- A part of `db63c3`. -/
def db63c3_68 : Bank ℕ :=
  .fork db63c3_66 db63c3_67

/-- A part of `db63c3`. -/
def db63c3_69 : Bank ℕ :=
  .fork db63c3_65 db63c3_68

/-- A part of `db63c3`. -/
def db63c3_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1cb8e54728) (.leaf 0x9a9))
      (.leaf 0x5bde98b47f)) (.fork (.leaf 0x649d17e88d) (.leaf 0xda66d2b691b44))) (.fork (.fork
      (.leaf 0x17fabfc5fdafe97f2) (.leaf 0x1c68e2f341d5a89bc)) (.fork (.leaf 0x56ed9f6cc9)
      (.leaf 0x68fd4aa8af)))) (.fork (.fork (.fork (.leaf 0x1c32e15) (.leaf 0x44121e10507fb))
      (.fork (.leaf 0x2232a8b) (.leaf 0x603a0cce36))) (.fork (.fork (.leaf 0x274e7a7)
      (.leaf 0xad340b979c88d)) (.fork (.leaf 0x4e1607b003) (.leaf 0x76058029d1))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13869c1) (.leaf 0x2a952be779)) (.leaf 0x135491e3bd1bb8747))
      (.fork (.leaf 0x28f2977) (.leaf 0x17ea82133e936c9b2))) (.fork (.fork (.leaf 0x229cf1e6db)
      (.leaf 0x19e2c8d)) (.fork (.leaf 0x6885c2ee0d)
      (.leaf 0x68e3240e32710b0054aa8be458222105a7a7)))) (.fork (.fork (.fork
      (.leaf 0x8ba45ca2e116e) (.leaf 0x344d90e8b33cd9a0cad5)) (.fork (.leaf 0x51e5782ba7)
      (.leaf 0xd17ab5d3568ba457a26d12c894))) (.fork (.fork (.leaf 0x3b6d09682d)
      (.leaf 0x252928a65832b94fc966)) (.fork (.leaf 0x68c62e3153) (.leaf 0x6831e9cf1e700))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x110687f) (.leaf 0x1dfcef8))
      (.leaf 0x6d46de76d1)) (.fork (.leaf 0x3cd537a945) (.leaf 0x3ce9e60832))) (.fork (.fork
      (.leaf 0xdd7) (.leaf 0x3801bb0dc46d8)) (.fork (.leaf 0x4a4dc66dc5)
      (.leaf 0x3469a32d0d416a08ce0a656afe578ca55416a06cf3877b)))) (.fork (.fork (.fork
      (.leaf 0x1feaff3) (.leaf 0x17feb734159c4c9c9)) (.fork (.leaf 0x320eacf)
      (.leaf 0x301d38b833b85dbca825))) (.fork (.fork (.leaf 0x6cfcf1e785) (.leaf 0xda930051747a2))
      (.fork (.leaf 0x4a4e2f710d) (.leaf 0x7142b6d2b67a7))))) (.fork (.fork (.fork (.fork
      (.leaf 0x17aabd1) (.leaf 0x3339988819)) (.fork (.leaf 0x2e7d50ea41) (.leaf 0xb782ef50f0760)))
      (.fork (.fork (.leaf 0x1e9a7a7) (.leaf 0x28e3007)) (.fork (.leaf 0x56ede56ef9)
      (.leaf 0x2b7d38e8af)))) (.fork (.fork (.fork (.leaf 0x27473a1)
      (.leaf 0x3449a1a6782f7d120778)) (.fork (.leaf 0x3b4d946c8f) (.leaf 0x2da2cfd))) (.fork (.fork
      (.leaf 0x4da50f285b) (.leaf 0x199ccc4)) (.fork (.leaf 0x68f652b26f) (.leaf 0x17ed))))))

/-- A part of `db63c3`. -/
def db63c3_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf3a797) (.leaf 0x14a8829))
      (.leaf 0x603ebbf5a3)) (.fork (.leaf 0x30053a2927) (.leaf 0x274ec01))) (.fork (.fork
      (.leaf 0x343fa1d) (.leaf 0xec06d432416f0a604a422f0e30)) (.fork (.leaf 0x3ff5b9adaf)
      (.leaf 0x347ea554d7256d11281a)))) (.fork (.fork (.fork (.leaf 0x1e0ef03) (.leaf 0x28f097b))
      (.fork (.leaf 0x4ea55d2a85) (.leaf 0xae4570ab815be833b879c28de565a2b5d3709b64bea5950f272b)))
      (.fork (.fork (.leaf 0x5ba4f3275d) (.leaf 0x5ffa0ac9c9)) (.fork (.leaf 0x68ae0a703f)
      (.leaf 0x2578f4e79d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x15a2acb) (.leaf 0xbf7))
      (.leaf 0x139693f3cd9c3c78d)) (.fork (.leaf 0x2dc29c1)
      (.leaf 0x4d9649d00070e2ef90f087642ba0c8ecc75c))) (.fork (.fork (.leaf 0x337cece703)
      (.leaf 0x2da2e17)) (.fork (.leaf 0x4525e32ed3)
      (.leaf 0x68fe2f09ae4cfa56d1788ba4572250f4e77c)))) (.fork (.fork (.fork
      (.leaf 0x128c9454a2250d284) (.leaf 0x82941216fe724)) (.fork (.leaf 0x5f9d7bebcb)
      (.leaf 0x22f2c01))) (.fork (.fork (.leaf 0x223285b) (.leaf 0xcaf)) (.fork
      (.leaf 0x5b364df24f) (.leaf 0xda8dbd1e0ecb5)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12be959) (.leaf 0x7a42f517a0889)) (.leaf 0x760f247919)) (.fork (.leaf 0x45c539295b)
      (.leaf 0x5e82681110770))) (.fork (.fork (.leaf 0x1397) (.leaf 0x15b49c2)) (.fork
      (.leaf 0x574dc5ade5) (.leaf 0x38c97b0aa445da134f4e76a)))) (.fork (.fork (.fork
      (.leaf 0x20bb05b) (.leaf 0x81e40c9d94a67)) (.fork (.leaf 0x407577ab81)
      (.leaf 0xc073ce1df8bc551fa47504a724))) (.fork (.fork (.leaf 0x32ad096819) (.leaf 0x1a0acfb))
      (.fork (.leaf 0x5b7e2cf135) (.leaf 0x341514a78d))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1996cc9) (.leaf 0x2b4d48e8a340b979c88d)) (.fork (.leaf 0x38cd5d6a55)
      (.leaf 0x1c5fbffdfcab411407a13cfde20f066002ec1064764))) (.fork (.fork (.leaf 0x45ecf4672b)
      (.leaf 0x320b15d)) (.fork (.leaf 0x686de56f21) (.leaf 0x24929bf)))) (.fork (.fork (.fork
      (.leaf 0xae056fab795ba) (.leaf 0x13ae9d232dd514972)) (.fork (.leaf 0x250acad)
      (.leaf 0x14cc71e))) (.fork (.fork (.leaf 0x2b6a897) (.leaf 0x444221d10c)) (.fork
      (.leaf 0x644673737b) (.leaf 0x347b2947a638094aa7a3))))))

/-- A part of `db63c3`. -/
def db63c3_72 : Bank ℕ :=
  .fork db63c3_70 db63c3_71

/-- A part of `db63c3`. -/
def db63c3_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xed2767) (.leaf 0x3226e02568a2b9112822))
      (.leaf 0x68c697349b)) (.fork (.leaf 0x28fd24e91d) (.leaf 0x1e32bd1))) (.fork (.fork
      (.leaf 0xc89644321d90c) (.leaf 0x1988cb0)) (.fork (.leaf 0x63ed9e6ce9)
      (.leaf 0x648533e95b)))) (.fork (.fork (.fork (.leaf 0x1c6ee31) (.leaf 0x8a044d9b7895b))
      (.fork (.leaf 0x24c6a81) (.leaf 0x1c67))) (.fork (.fork (.leaf 0x5304f42747)
      (.leaf 0x9b2373996c96f)) (.fork (.leaf 0x56ee087011) (.leaf
      (words [0x9584482134efc774, 0x4fca554d726b1350, 0x54a21ce2c706b6f9, 0x17641251926092e4,
      0xd])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1512a85) (.leaf 0x878))
      (.leaf 0x26ed25e78b37f979c771)) (.fork (.leaf 0x2b36987) (.leaf 0xc82))) (.fork (.fork
      (.leaf 0x2b2cf066ed) (.leaf 0x24aedf7)) (.fork (.leaf 0x6d55c6ae17)
      (.leaf 0x71a38c9c32e055eaa95137e99f)))) (.fork (.fork (.fork (.leaf 0x92d49624ad254)
      (.leaf 0x1a3ac9145e9e94aeb)) (.fork (.leaf 0x5add78ebbd) (.leaf 0x71bb8d9c68))) (.fork (.fork
      (.leaf 0x1fee84f) (.leaf 0xb9d)) (.fork (.leaf 0x52064a323d) (.leaf 0x8bb)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x11668b1) (.leaf 0x9d44e7996ea84)) (.leaf 0x6d5701f7ef))
      (.fork (.leaf 0x20a69c1) (.leaf 0x13a89cf32dd50896c))) (.fork (.fork (.leaf 0x104f)
      (.leaf 0xcb45ce2a112d8854)) (.fork (.leaf 0x52d5c52ddb) (.leaf 0xc025bb20b8e2c)))) (.fork
      (.fork (.fork (.leaf 0x81f40f2075038) (.leaf 0x89044320b1030807)) (.fork (.leaf 0x373573ab6b)
      (.leaf 0x81ea71d28a8af))) (.fork (.fork (.leaf 0x2a8d0e6805) (.leaf 0x117c8b4)) (.fork
      (.leaf 0x51e626f121) (.leaf 0xc8364024ed1758b945a15109a04b8212cf4e775))))) (.fork (.fork
      (.fork (.fork (.leaf 0x1930c96) (.leaf 0x135e9aa446a004857)) (.fork (.leaf 0x37154faa55)
      (.leaf 0x14af45a22c115c796))) (.fork (.fork (.leaf 0x4184f4271f) (.leaf 0x246b111)) (.fork
      (.leaf 0x5bc5e92f03) (.leaf 0x52be4fed07)))) (.fork (.fork (.fork (.leaf 0x295f4ad)
      (.leaf 0x71b38b1906a58)) (.fork (.leaf 0x4595a0aca1) (.leaf 0x38d9c58a58))) (.fork (.fork
      (.leaf 0x28fe879) (.leaf 0x1e70f30796)) (.fork (.leaf 0x577e75f35f) (.leaf 0x36a0f06))))))

/-- A part of `db63c3`. -/
def db63c3_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x105e82d) (.leaf 0x32d1508854))
      (.leaf 0x646edd76c3)) (.fork (.leaf 0x1c1a9af) (.leaf 0x3202cfd))) (.fork (.fork
      (.leaf 0x3697b49) (.leaf 0x71a3881c18de4)) (.fork (.leaf 0x45cdc56dbf)
      (.leaf 0xd1fb8094aa88942ba0b503677a)))) (.fork (.fork (.fork (.leaf 0x1e72f35)
      (.leaf 0x2fbc9ad)) (.fork (.leaf 0x573d5bea99) (.leaf 0x180e79a38d92fa825))) (.fork (.fork
      (.leaf 0x6464f32771) (.leaf 0xc874599a0cad7)) (.fork (.leaf 0x48d624310f)
      (.leaf 0x36ed2b47a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x173cb9c) (.leaf 0xecd))
      (.leaf 0x27552927a538c98047a3)) (.fork (.leaf 0x64653929a1) (.leaf 0x16f78bfc465e987a3)))
      (.fork (.fork (.leaf 0x1c1a77f) (.leaf 0x272af35)) (.fork (.leaf 0x4e55e6aee5)
      (.leaf 0x1a38c93648b23b4baa5a52557b4bd84cfa5e911879c)))) (.fork (.fork (.fork
      (.leaf 0x26cf365) (.leaf 0x15caae03339766756)) (.fork (.leaf 0x68e5802bd9)
      (.leaf 0x1b9acb5))) (.fork (.fork (.leaf 0x49550fa84b) (.leaf 0xc8d)) (.fork
      (.leaf 0x603652b259) (.leaf 0xd04)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x134299f) (.leaf 0x2f7935c77e)) (.leaf 0x85a42820c90506db)) (.fork
      (.leaf 0x4a25392965) (.leaf 0x13af9c5c4ae234cfc65db2d117e79d))) (.fork (.fork (.leaf 0x1903)
      (.leaf 0x10ea825)) (.fork (.leaf 0x641dc32e03)
      (.leaf 0xd1a68cb22148c8ba40f1c6ebd05e722291108293d39e70efc72b)))) (.fork (.fork (.fork
      (.leaf 0x2273137) (.leaf 0x149ca493bc9984a91)) (.fork (.leaf 0x49757a2b93)
      (.leaf 0x1c5f82e41615a0a6745922c115c798))) (.fork (.fork (.leaf 0x1bb6829)
      (.leaf 0x2274f06702)) (.fork (.leaf 0x5fe62d7141) (.leaf 0x1c527a7))))) (.fork (.fork (.fork
      (.fork (.leaf 0x1b9cdcc) (.leaf 0x2b9d4b68b741597ec8b1)) (.fork (.leaf 0x4005512a6d)
      (.leaf 0x760ede917c832c175fece34568a52d1747a7))) (.fork (.fork (.leaf 0x251679d)
      (.leaf 0x93538297b477b)) (.fork (.leaf 0x45c60b2feb) (.leaf 0x341d7f09bf)))) (.fork (.fork
      (.fork (.leaf 0x2dc76df) (.leaf 0x1808bff337d788aac)) (.fork (.leaf 0x2746cbb)
      (.leaf 0x49fe0cf0507793859c28825))) (.fork (.fork (.leaf 0x5bdd17e879)
      (.leaf 0xa54529a9494a0)) (.fork (.leaf 0x6cf672b38b) (.leaf 0xf09))))))

/-- A part of `db63c3`. -/
def db63c3_75 : Bank ℕ :=
  .fork db63c3_73 db63c3_74

/-- A part of `db63c3`. -/
def db63c3_76 : Bank ℕ :=
  .fork db63c3_72 db63c3_75

/-- A part of `db63c3`. -/
def db63c3_77 : Bank ℕ :=
  .fork db63c3_69 db63c3_76

/-- A part of `db63c3`. -/
def db63c3_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c90e4071e) (.leaf 0xf4f))
      (.leaf 0x5bae977481)) (.fork (.leaf 0x6485172887) (.leaf 0xc84641b209900))) (.fork (.fork
      (.leaf 0xbf85fbafd97ea) (.leaf 0x1b50da333f55949b2)) (.fork (.leaf 0x564d9a6cc9)
      (.leaf 0x1e7e8af)))) (.fork (.fork (.fork (.leaf 0x1c1ae0b) (.leaf 0x3b51d80e486e3)) (.fork
      (.leaf 0x221ea7f) (.leaf 0x1802bf7))) (.fork (.fork (.leaf 0x274679d)
      (.leaf 0xa4344f978c87d)) (.fork (.leaf 0x4a5e0caff7) (.leaf 0x9bf))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x4e1270137c9bc) (.leaf 0x1362)) (.leaf 0x8003fd9d94721)) (.fork
      (.leaf 0x4e3536a96f) (.leaf 0x22fd16a833))) (.fork (.fork (.leaf 0x2244ef26d9)
      (.leaf 0x173ab75)) (.fork (.leaf 0x648dc66e01) (.leaf 0x42b213105c824)))) (.fork (.fork
      (.fork (.leaf 0x22d7165) (.leaf 0x34359028ad3ca99f4acd)) (.fork (.leaf 0x4e9d802b9f)
      (.leaf 0x20cef2e779252ce9872e))) (.fork (.fork (.leaf 0x38b516a829) (.leaf 0x1feea7f)) (.fork
      (.leaf 0x64162bb149) (.leaf 0x38354aa7a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x10f2875) (.leaf 0x38c0ad6)) (.leaf 0x6d26dd36d5)) (.fork (.leaf 0x3c5d33e945)
      (.leaf 0x936498a21ca7d))) (.fork (.fork (.leaf 0x3b05d80)
      (.leaf 0xec17183461800ae84e820b0f40)) (.fork (.leaf 0x49fdc3edc5)
      (.leaf 0x68ff4655d29c5cdfa51126888c445e0b4f4279a33f5958adb52c22250367a7)))) (.fork (.fork
      (.fork (.leaf 0x1e9ef49) (.leaf 0x2fed6de8273879a0c9c3)) (.fork (.leaf 0x5fad596aad)
      (.leaf 0xf3877e3b292968af))) (.fork (.fork (.leaf 0x68d4f3a77f) (.leaf 0xade3329762752))
      (.fork (.leaf 0x4a062d710f) (.leaf 0x5ffede6c00))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1796bc9) (.leaf 0x9824bc25692507fd)) (.fork (.leaf 0x760d3a69c9)
      (.leaf 0x6476def6ebb745682b314c48bd45e228113889ab8d90f079d))) (.fork (.fork (.leaf 0x1e2276b)
      (.leaf 0x2012feb)) (.fork (.leaf 0x566de26efd) (.leaf 0x1b508324169e98e346f2252d04a72e))))
      (.fork (.fork (.fork (.leaf 0x271f38d) (.leaf 0x1a28d0f2f6512877c)) (.fork
      (.leaf 0x37dd9bec85) (.leaf 0x290ecc1))) (.fork (.fork (.leaf 0x26a685b)
      (.leaf 0x15946f1332930c984)) (.fork (.leaf 0x68ce50b26b) (.leaf 0x1901))))))

/-- A part of `db63c3`. -/
def db63c3_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf0a783) (.leaf 0x1e90f447a0))
      (.leaf 0x6036bbf59b)) (.fork (.leaf 0x2f3d33e927) (.leaf 0x26f2bd1))) (.fork (.fork
      (.leaf 0x324f925) (.leaf 0x6d2b20d6d6a5349da2bce16)) (.fork (.leaf 0x3c15bdada7)
      (.leaf 0x6869e54cfa)))) (.fork (.fork (.fork (.leaf 0x1deaef3)
      (.leaf 0x26dd3647ff373996c973)) (.fork (.leaf 0x4e2d596a85)
      (.leaf 0x5702b7cde567eb32d96878d))) (.fork (.fork (.leaf 0x577cf4e757)
      (.leaf 0xb6f3879a0c9bd)) (.fork (.leaf 0x64960cb033)
      (.leaf 0x16f3b60531298148ca3c4a4e4c1172888c439c6ee2a702b809bb097d))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1566aad) (.leaf 0x1153)) (.leaf 0x138a9393ca9c24785)) (.fork
      (.leaf 0x2d9a9af) (.leaf 0x274538e9b64d7a6b1354800b2ed968857))) (.fork (.fork
      (.leaf 0x3304e92703) (.leaf 0x28f2ddd)) (.fork (.leaf 0x4175e8aecd)
      (.leaf 0x2f555b49a045aa094f4e72b)))) (.fork (.fork (.fork (.leaf 0x250327d)
      (.leaf 0xf3479532316ee82c)) (.fork (.leaf 0x5f757aabcb) (.leaf 0x203abbd))) (.fork (.fork
      (.leaf 0x20ca8bf) (.leaf 0xb6d)) (.fork (.leaf 0x5b0e4cb249) (.leaf 0x347ad04)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1296945) (.leaf 0x367a78d)) (.leaf 0x6d47247901))
      (.fork (.leaf 0x457536a95b) (.leaf 0x128882c))) (.fork (.fork (.leaf 0x1287)
      (.leaf 0xcf05ec26a1120778)) (.fork (.leaf 0x5705c2ede5) (.leaf 0x93538357b477e)))) (.fork
      (.fork (.fork (.leaf 0x20b7057) (.leaf 0x1c14e006dd3699908a55)) (.fork (.leaf 0x3fcd726b7f)
      (.leaf 0x345f0467fb272528a929))) (.fork (.fork (.leaf 0x17ba897) (.leaf 0x19e6ce9)) (.fork
      (.leaf 0x5b462bb137) (.leaf 0x6cff21f906c8049fe4ed265))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1982cbf) (.leaf 0x2b3d48689f409978c883)) (.fork (.leaf 0x38655a2a59) (.leaf 0xb80)))
      (.fork (.fork (.leaf 0x4574f0a72b) (.leaf 0x2d83135)) (.fork (.leaf 0x6035e9ef11)
      (.leaf 0x5b7edad17e8bd45e22bcd054af22f10e875e)))) (.fork (.fork (.fork (.leaf 0x2b33595)
      (.leaf 0x2508caf)) (.fork (.leaf 0x49ad9e6cad) (.leaf 0x9d24df26a930496e))) (.fork (.fork
      (.leaf 0x2b2e879) (.leaf 0x400a000ffc)) (.fork (.leaf 0x603675b373)
      (.leaf 0x45fde98f0665b295533e772))))))

/-- A part of `db63c3`. -/
def db63c3_80 : Bank ℕ :=
  .fork db63c3_78 db63c3_79

/-- A part of `db63c3`. -/
def db63c3_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xec275d) (.leaf 0x71862e2889))
      (.leaf 0x649698f493)) (.fork (.leaf 0x6d4d17689d) (.leaf 0x14f6a3f))) (.fork (.fork
      (.leaf 0x301f80d) (.leaf 0xad05542a51500a58)) (.fork (.leaf 0x5fb59facdf)
      (.leaf 0x1c62e30646a74528a7a138a9c50bd44d222d115c89640d1e60ef0774)))) (.fork (.fork (.fork
      (.leaf 0x1c5ae2b) (.leaf 0x7883c19d94945)) (.fork (.leaf 0x495555aa7b)
      (.leaf 0x36919238ba45ca2bb06770bb7955b495b458a24904a7a63ce9d78eb4702))) (.fork (.fork
      (.leaf 0x52bcf1e749) (.leaf 0xa6145e98048bf)) (.fork (.leaf 0x53060c3007)
      (.leaf 0x8be36ed4aa7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x54029f94f8a7a)
      (.leaf 0xa58)) (.leaf 0x26d4769)) (.fork (.leaf 0x52d538e97d) (.leaf 0xcd5))) (.fork (.fork
      (.leaf 0x274cf466e5) (.leaf 0x1c02dbb)) (.fork (.leaf 0x6d25c52e15)
      (.leaf 0x68e3240e33700a6f52b67a7)))) (.fork (.fork (.fork (.leaf 0x123c91d48e246d234)
      (.leaf 0x1a38c9045e1e90ae9)) (.fork (.leaf 0x56bd7bebb3) (.leaf 0x52a294d4a4))) (.fork (.fork
      (.leaf 0x3cfd15e82d) (.leaf 0x68a24d4e19706a250efc77c)) (.fork (.leaf 0x4e8650b22d)
      (.leaf 0x7a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114e8a5)
      (.leaf 0x3d31e54f10)) (.leaf 0x6cf6feb7eb)) (.fork (.leaf 0x207a9af) (.leaf 0x3d39e8894a)))
      (.fork (.fork (.leaf 0xfff) (.leaf 0x6512e292b472a)) (.fork (.leaf 0x52a5c2eddb)
      (.leaf 0x1a387a438c935694545da2b911284d40da010f4e6e3)))) (.fork (.fork (.fork
      (.leaf 0x204d024) (.leaf 0x3bf1dd0e5c6ef)) (.fork (.leaf 0x760d5d6ae1)
      (.leaf 0x298d17b3d31e90e9874a))) (.fork (.fork (.leaf 0x271d15e7fb) (.leaf 0xe30341d5ac9be))
      (.fork (.leaf 0x4e962eb11b) (.leaf 0xd17e46535295a))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1908c82) (.leaf 0x124691e4441ff084b)) (.fork (.leaf 0x1962a7f)
      (.leaf 0x8bcc185780bbc))) (.fork (.fork (.leaf 0x410cf0671f) (.leaf 0x2feb04d)) (.fork
      (.leaf 0x5b85e76f07) (.leaf 0x5b79c3cd06)))) (.fork (.fork (.fork (.leaf 0x293b499)
      (.leaf 0x22f9168819)) (.fork (.leaf 0x44a5992ca1) (.leaf 0x459a2b872a))) (.fork (.fork
      (.leaf 0x4eb517e859) (.leaf 0x8b444612be72a)) (.fork (.leaf 0x718e517283)
      (.leaf 0x1c5e7a4bce95b69bc))))))

/-- A part of `db63c3`. -/
def db63c3_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x104a823) (.leaf 0xed4724))
      (.leaf 0x6426db36c5)) (.fork (.leaf 0x1c069a3) (.leaf 0x291acc1))) (.fork (.fork
      (.leaf 0x347fa39) (.leaf 0x30017b0bc45d82e716fcb74)) (.fork (.leaf 0x459dc3edbb)
      (.leaf 0x5bce2d3117887295517c8ae444a0b5036779)))) (.fork (.fork (.fork (.leaf 0x1e5ef2d)
      (.leaf 0x17dcb6240d1c089a1)) (.fork (.leaf 0x2b5ea9b) (.leaf 0x106770a25f504a72b))) (.fork
      (.fork (.leaf 0x63e4ef276f) (.leaf 0xd0d3ca99f4acd)) (.fork (.leaf 0x71be0cf053)
      (.leaf 0x105a71636ed3567a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1702b7f)
      (.leaf 0xef9)) (.leaf 0x27412887a038a17f079d)) (.fork (.leaf 0x640537299f)
      (.leaf 0x1b52da8603b01b806b7bd77e2ff118830bcf9c6c7a3))) (.fork (.fork (.leaf 0x1c06773)
      (.leaf 0x26d6f11)) (.fork (.leaf 0x4dade22ee5) (.leaf 0x29894baa4a2f697a299f4bd223104a75d))))
      (.fork (.fork (.fork (.leaf 0x9b44d9a6c9362) (.leaf 0x14aea52330174e748)) (.fork
      (.leaf 0x3446bdf) (.leaf 0x2b5ebd9))) (.fork (.fork (.leaf 0x246a84b) (.leaf 0x1974cb0))
      (.fork (.leaf 0x600650b255) (.leaf 0x38c2f0767dab2d14c78d)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1306981) (.leaf 0xc91af617aa8af)) (.leaf 0x85642620b90486d9)) (.fork
      (.leaf 0x49f537a963) (.leaf 0x1932c85))) (.fork (.fork (.leaf 0x16e7) (.leaf 0xeca71f))
      (.fork (.leaf 0x5ba5c52ded) (.leaf 0x68fdc64e0d5efa95535c7a7)))) (.fork (.fork (.fork
      (.leaf 0x224111e) (.leaf 0x26fca89)) (.fork (.leaf 0x48d5752b93)
      (.leaf 0x10645fc2b7951ca7a533a94917e7a3))) (.fork (.fork (.leaf 0x369d05e825) (.leaf 0x1915))
      (.fork (.leaf 0x5bde2fb137) (.leaf 0x16e0b6fdb42b2b4ad9404585c40d0543a1e9cef4766))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1b60dae) (.leaf 0x15c4a5645920988a7)) (.fork (.leaf 0x1e72adb)
      (.leaf 0xda86036def5d28b94169e98f1052c9d80e5e71e))) (.fork (.fork (.leaf 0x24da77f)
      (.leaf 0x9bb3c5979c76f)) (.fork (.leaf 0x7605e92f3f) (.leaf 0x683b00537e72e)))) (.fork (.fork
      (.fork (.leaf 0x16d8b6b5b52da56d0) (.leaf 0x2bacccd)) (.fork (.leaf 0x4dfd9e6cb5)
      (.leaf 0x56ee716cfb))) (.fork (.fork (.leaf 0x5bb516a879) (.leaf 0x4e6a731394)) (.fork
      (.leaf 0x68f675f385) (.leaf 0x3d25e0cbd1))))))

/-- A part of `db63c3`. -/
def db63c3_83 : Bank ℕ :=
  .fork db63c3_81 db63c3_82

/-- A part of `db63c3`. -/
def db63c3_84 : Bank ℕ :=
  .fork db63c3_80 db63c3_83

/-- A part of `db63c3`. -/
def db63c3_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a61d28e90746) (.leaf 0x1a31))
      (.leaf 0x603698b489)) (.fork (.leaf 0x68cd16a895) (.leaf 0xef6703))) (.fork (.fork
      (.leaf 0x30077ff) (.leaf 0x79c3ba1d80e9872e)) (.fork (.leaf 0x2bbeccd)
      (.leaf 0x1a389d738d9c64e036012f5517e8b44572258f4279d)))) (.fork (.fork (.fork
      (.leaf 0x1c42e1d) (.leaf 0xaae55229a14a891d)) (.fork (.leaf 0x2282ab3)
      (.leaf 0x2ba117082c38d9c688b53d11e64f2c76e3ad1d24e50702))) (.fork (.fork (.leaf 0x51e4ec2747)
      (.leaf 0x56ea08489b)) (.fork (.leaf 0x4e660a7001) (.leaf 0x45f22f6dbb52aa74d16a7a7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a3e) (.leaf 0xaa3)) (.leaf 0x26ac755)) (.fork
      (.leaf 0x291297b) (.leaf 0x6036bbb59a))) (.fork (.fork (.leaf 0x260cea66e5)
      (.leaf 0x1b9ada5)) (.fork (.leaf 0x68adc46e0f) (.leaf 0xd1fa95517e82d)))) (.fork (.fork
      (.fork (.leaf 0x8bf45f22f5178) (.leaf 0x3444ad9)) (.fork (.leaf 0x52657b2ba7)
      (.leaf 0x83040055b694a))) (.fork (.fork (.leaf 0x3c0d0e682d) (.leaf
      (words [0xb77565aa1928c854, 0xc18dce65b32d1738, 0xcede70f0c7793b29, 0x664dfa50b03c8003,
      0x68c2fe97f2b]))) (.fork (.leaf 0x71862e3167) (.leaf 0x16e28b3459227c9c04581e9cf3a747))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1116889) (.leaf 0x3b03a39))
      (.leaf 0x760ede76e9)) (.fork (.leaf 0x1fee967) (.leaf 0x94149e1960850))) (.fork (.fork
      (.leaf 0xe27) (.leaf 0x1030700)) (.fork (.leaf 0x51e5bdaddb)
      (.leaf 0xd1a68cb4372936562fe57b6aca53e2240f44778)))) (.fork (.fork (.fork (.leaf 0x1ff2ff7)
      (.leaf 0x180ab794189c649d1)) (.fork (.leaf 0x343ead1) (.leaf 0x301ce3670bb79504a725))) (.fork
      (.fork (.leaf 0x71a4f4278d) (.leaf 0x15d0664aec9534982)) (.fork (.leaf 0x4a5e2ff111)
      (.leaf 0x11187a63cc17bebd856fa95529679c))))) (.fork (.fork (.fork (.fork (.leaf 0x17bebd9)
      (.leaf 0x1bc4dd86dd36c16d8825)) (.fork (.leaf 0x2f1555aa3f)
      (.leaf 0x5bdedd76e88be450226e75e))) (.fork (.fork (.leaf 0x401ce8e71f) (.leaf 0x2b5f03d))
      (.fork (.leaf 0x5725e76efd) (.leaf 0x252728a575a74d2cc84c)))) (.fork (.fork (.fork
      (.leaf 0x275f3ad) (.leaf 0x1c60da42fe5160798)) (.fork (.leaf 0x3c859e2c8d)
      (.leaf 0x25b92c8928))) (.fork (.fork (.leaf 0x4e1d12e85b) (.leaf 0x3a91d20e54720)) (.fork
      (.leaf 0x6d2e517277) (.leaf 0x9b7))))))

/-- A part of `db63c3`. -/
def db63c3_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a1) (.leaf 0x2b695acad4))
      (.leaf 0x68aeb975b7)) (.fork (.leaf 0x1976971) (.leaf 0x2252cc9))) (.fork (.fork
      (.leaf 0xd1a68cb461a2e) (.leaf 0x11708a444821f10a882c)) (.fork (.leaf 0x445db9edbb)
      (.leaf 0x2a29500a58)))) (.fork (.fork (.fork (.leaf 0x1e22f0d) (.leaf 0x15a2acc379999c981))
      (.fork (.leaf 0x52bd5aea91) (.leaf 0x71b3855bb4a59))) (.fork (.fork (.leaf 0x5facf06765)
      (.leaf 0x9343b69954a7d)) (.fork (.leaf 0x68d60b703d) (.leaf 0xa6145f1c64ddd6ddafe516a7a7)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x15b6ad5) (.leaf 0xdda))
      (.leaf 0x273d28679f38997ec797)) (.fork (.leaf 0x2fbe9ab) (.leaf 0xd17e48e2f3061))) (.fork
      (.fork (.leaf 0x33f4f0a703) (.leaf 0x2dd2e29)) (.fork (.leaf 0x4955e1aedb)
      (.leaf 0x1a3f5eaa67d16a7a7)))) (.fork (.fork (.fork (.leaf 0x252b291)
      (.leaf 0x8b5458171272e)) (.fork (.leaf 0x5ffd7eebc5) (.leaf 0x291abd1))) (.fork (.fork
      (.leaf 0x2282881) (.leaf 0xb92)) (.fork (.leaf 0x5bae51b24f) (.leaf 0x6d45e56f06)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x4b925c12dc96c) (.leaf 0x1e90770))
      (.leaf 0x717f45fa25)) (.fork (.leaf 0x2492965) (.leaf 0x129494532c14fc966))) (.fork (.fork
      (.leaf 0x14a3) (.leaf 0xdec)) (.fork (.leaf 0x5775c6ede5)
      (.leaf 0xd1fb8c9c1abdf52aa6b93507a7)))) (.fork (.fork (.fork (.leaf 0x20cf065)
      (.leaf 0x24d125e8853b69954a7d)) (.fork (.leaf 0x44a5762b89)
      (.leaf 0x49fe2f906777e3b295a09c84a2a0cd05079c))) (.fork (.fork (.leaf 0x334d0e6819)
      (.leaf 0x6cf5a0aad7)) (.fork (.leaf 0x5b8e2d7139)
      (.leaf 0x16e28b5c50227ce2256da9b537a747))))) (.fork (.fork (.fork (.fork (.leaf 0x19bccdc)
      (.leaf 0x2b5c895)) (.fork (.leaf 0x1dfaa9d) (.leaf 0x1df8ee872e))) (.fork (.fork
      (.leaf 0x247674d) (.leaf 0x9213789764751)) (.fork (.leaf 0x6cf5e6af2b)
      (.leaf 0x68332c137e72e)))) (.fork (.fork (.fork (.leaf 0x15caae4571ab895c2)
      (.leaf 0x14c4a5d32fd52497a)) (.fork (.leaf 0x4d5598acbb) (.leaf 0x5de2a910e875c))) (.fork
      (.fork (.leaf 0x2bae8bf) (.leaf 0x91e48ea471234)) (.fork (.leaf 0x688671f385)
      (.leaf 0x103c7a4bc1933c700))))))

/-- A part of `db63c3`. -/
def db63c3_87 : Bank ℕ :=
  .fork db63c3_85 db63c3_86

/-- A part of `db63c3`. -/
def db63c3_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xee6771) (.leaf 0xc932f5134888c))
      (.leaf 0x717e96b4af)) (.fork (.leaf 0x2ba53a291d) (.leaf 0x2492bc1))) (.fork (.fork
      (.leaf 0x3237919) (.leaf 0x82d411a064ff6)) (.fork (.leaf 0x68759facf3)
      (.leaf 0x68fd4aa9ae4cfa56d11281a)))) (.fork (.fork (.fork (.leaf 0x7663b29d90ec6)
      (.leaf 0x12589273fd995c965)) (.fork (.leaf 0x49f55aaa7b)
      (.leaf 0x13a294b38d996aada4b422fd0f2825))) (.fork (.fork (.leaf 0x566ced6753)
      (.leaf 0xa42401997c97d)) (.fork (.leaf 0x57660c3011)
      (.leaf 0x2ba528c82d4161e90e2c706b6f94aa9aa))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x54f2a71534a98) (.leaf 0x9a4)) (.leaf 0x270526a79138297b4779)) (.fork
      (.leaf 0x56f536a983) (.leaf 0x36a36f7a604a51e5694b))) (.fork (.fork (.leaf 0x178275f)
      (.leaf 0x24eae15)) (.fork (.leaf 0x718dc56e21) (.leaf 0x32274aea4638d1c18e056eda6f52f095e))))
      (.fork (.fork (.fork (.leaf 0x93749b24d5268) (.leaf 0x9bc4d924a4ff46e2)) (.fork
      (.leaf 0x5b157aabc1) (.leaf 0x10e6819))) (.fork (.fork (.leaf 0x200285b) (.leaf
      (words [0xa4142a2128efc77c, 0x788b6c5582ab14a8, 0xf1e76f0c7062f69, 0x185fd2fe56cc9354,
      0xd]))) (.fork (.leaf 0x52f651723b) (.leaf 0x797)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x117a8b9) (.leaf 0x1dde977)) (.leaf 0x717efff7f5)) (.fork (.leaf 0x445d2de95b)
      (.leaf 0xc9364717a89a4))) (.fork (.fork (.leaf 0x1133) (.leaf 0xcc85d82a61300750)) (.fork
      (.leaf 0x530dc66dd9) (.leaf
      (words [0x79c3bf1df0e50702, 0x16a891444a014f4e, 0xf614aa9ab4a2a2ed, 0x1c3d21c64e0a5ed2,
      0xd]))))) (.fork (.fork (.fork (.leaf 0x2093043) (.leaf 0x9aa4d0256928c91d)) (.fork
      (.leaf 0x3b6d726b75) (.leaf 0x10678282b41050724))) (.fork (.fork (.leaf 0x2b7d15e805)
      (.leaf 0x6d415949b2)) (.fork (.leaf 0x52be2cf121)
      (.leaf 0x32331758b945a57f2ad853f29513807a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1962cab)
      (.leaf 0x1598a4044e1780875)) (.fork (.leaf 0x378d536a55)
      (.leaf 0x1b50c82603adef4c48bfc1851747a2))) (.fork (.fork (.leaf 0x4484e9272b)
      (.leaf 0x28f3137)) (.fork (.leaf 0x5f7de42f11) (.leaf 0x5b82dacbbd)))) (.fork (.fork (.fork
      (.leaf 0x14bca5d52e296d4b4) (.leaf 0x106082b32656fca66)) (.fork (.leaf 0x48d5982cb1)
      (.leaf 0x5bc1774aa2))) (.fork (.fork (.leaf 0x292688d) (.leaf 0x3811c04e00)) (.fork
      (.leaf 0x5bd675b369) (.leaf 0x8bd443938695f))))))

/-- A part of `db63c3`. -/
def db63c3_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x109a84b) (.leaf 0x9c249b1c18779))
      (.leaf 0x6486de76bd)) (.fork (.leaf 0x1c429c3) (.leaf 0xde26ec36e9b60825))) (.fork (.fork
      (.leaf 0x36abb53) (.leaf 0x8be45a2281118)) (.fork (.leaf 0x48bdb9edc5)
      (.leaf 0x68fdc04a55444a0b503677a)))) (.fork (.fork (.fork (.leaf 0x1e82f3f)
      (.leaf 0x2da09b7)) (.fork (.leaf 0x5b455a2aa3) (.leaf 0xae056f99faccb3c19d58ea8703))) (.fork
      (.fork (.leaf 0x6494f4a773) (.leaf 0x648a2f4ae9)) (.fork (.leaf 0x493e26f111)
      (.leaf 0x6d424e8e347152b692bc828))))) (.fork (.fork (.fork (.fork (.leaf 0x177abbb)
      (.leaf 0x27552927a538c98047a7)) (.fork (.leaf 0x687536a9ab)
      (.leaf 0x6d4320980ec035bde52b17f8a04185c287a2))) (.fork (.fork (.leaf 0x1d96725)
      (.leaf 0x2b5eefd)) (.fork (.leaf 0x5225e26ef3) (.leaf 0x26a934095a)))) (.fork (.fork (.fork
      (.leaf 0x26f7377) (.leaf 0x17f8bf72f15100768)) (.fork (.leaf 0x38cec03) (.leaf 0x2492cad)))
      (.fork (.fork (.leaf 0x49f514a84b) (.leaf 0x82c32594da71e)) (.fork (.leaf 0x6476517263)
      (.leaf 0x190d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x13569a9)
      (.leaf 0xbde)) (.leaf 0x4b925a12946e5)) (.fork (.leaf 0x26d6973) (.leaf 0x9bc445996ca88)))
      (.fork (.fork (.leaf 0x1b47) (.leaf 0x1352945)) (.fork (.leaf 0x644dc42e03)
      (.leaf 0xd1a68ca2e0bf95ef26b933e95b3ce1df8ef8771)))) (.fork (.fork (.fork (.leaf 0x2287141)
      (.leaf 0x16ceb6244e1e10aa3)) (.fork (.leaf 0x4d9577ab9f) (.leaf 0x128294049f9096825))) (.fork
      (.fork (.leaf 0x3805112825) (.leaf 0x2b5ea9c)) (.fork (.leaf 0x60162e7141)
      (.leaf 0x70f34194aa7a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1bbaddb)
      (.leaf 0x2ba14b88b841617f08b5)) (.fork (.leaf 0x2066a6d)
      (.leaf 0x301d809b7bc5f20ccf106de22e904a7a7))) (.fork (.fork (.leaf 0x26f6773)
      (.leaf 0x49f9c3c78f)) (.fork (.leaf 0x4a060a2ff7) (.leaf 0x341537e89d)))) (.fork (.fork
      (.fork (.leaf 0xb7b5bd2de56f0) (.leaf 0x1922c8c339d7a09a0)) (.fork (.leaf 0x51e59a6cc5)
      (.leaf 0x17b2a554d5a2bd12c890))) (.fork (.fork (.leaf 0x601516a883) (.leaf 0xae55722b895c2))
      (.fork (.leaf 0x56568fb473) (.leaf 0xaa7))))))

/-- A part of `db63c3`. -/
def db63c3_90 : Bank ℕ :=
  .fork db63c3_88 db63c3_89

/-- A part of `db63c3`. -/
def db63c3_91 : Bank ℕ :=
  .fork db63c3_87 db63c3_90

/-- A part of `db63c3`. -/
def db63c3_92 : Bank ℕ :=
  .fork db63c3_84 db63c3_91

/-- A part of `db63c3`. -/
def db63c3_93 : Bank ℕ :=
  .fork db63c3_77 db63c3_92

/-- A part of `db63c3`. -/
def db63c3_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe04700) (.leaf 0x82f))
      (.leaf 0x5b7e95f47d)) (.fork (.leaf 0x6465162889) (.leaf 0xbfd5fe2fe97f2))) (.fork (.fork
      (.leaf 0x2def6f5) (.leaf 0x1b50da333ed5949b2)) (.fork (.leaf 0x2976cc5)
      (.leaf 0x1a3f52aa6ad15e890)))) (.fork (.fork (.fork (.leaf 0x1c06e01)
      (.leaf 0x2bb54c28bd41898048bf)) (.fork (.leaf 0x415d5bea67) (.leaf 0xba9))) (.fork (.fork
      (.leaf 0x270a77f) (.leaf 0xac94069774873)) (.fork (.leaf 0x4a360baff9) (.leaf 0x1a0e9bf)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13729b3) (.leaf 0x1479)) (.leaf 0x32e9960703))
      (.fork (.leaf 0x4e1d35e973) (.leaf 0x13ac9d1400596ea6d))) (.fork (.fork (.leaf 0x21d4eba6db)
      (.leaf 0x155aa67)) (.fork (.leaf 0x646dc56e05) (.leaf 0x1a3fd19ce822f11707a038354aa7a7))))
      (.fork (.fork (.fork (.leaf 0x22c315f) (.leaf 0x34399048ae3cb19f8acb)) (.fork
      (.leaf 0x2726b9f) (.leaf 0xc0738d9c28825))) (.fork (.fork (.leaf 0x387d14e825)
      (.leaf 0x6cfd9fa89d)) (.fork (.leaf 0x63ee2a7149) (.leaf 0x7062954f4e78d)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x10b6857) (.leaf 0x367e89d)) (.leaf 0x6cfedbf6d5)) (.fork
      (.leaf 0x1e0e94b) (.leaf 0x92c4939fec965))) (.fork (.fork (.leaf 0x1c6ee3671ab8d1c66)
      (.leaf 0xda96cfb4397ecade4e32088f2c)) (.fork (.leaf 0x4985c02dc5)
      (.leaf 0x4a224d117588bb2b1954a81)))) (.fork (.fork (.fork (.leaf 0x7a73d31e94f48)
      (.leaf 0x17fab714149c449bf)) (.fork (.leaf 0x2fb6ab3) (.leaf 0x721))) (.fork (.fork
      (.leaf 0x68ccf3677d) (.leaf 0xa5632f974e746)) (.fork (.leaf 0x49fe2cf10d)
      (.leaf 0x256d04a7a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1796bc5)
      (.leaf 0x9824bc25692507fb)) (.fork (.leaf 0x71a53a29bd) (.leaf 0x43f21d104881a))) (.fork
      (.fork (.leaf 0x1e0e761) (.leaf 0x345ef3f)) (.fork (.leaf 0x5315e9eef3)
      (.leaf 0x7a63ce1df894b)))) (.fork (.fork (.fork (.leaf 0x271f38b)
      (.leaf 0x1910c832f45114772)) (.fork (.leaf 0x37b59aac85) (.leaf 0x28f2cc1))) (.fork (.fork
      (.leaf 0x4a4517284b) (.leaf 0x16eab724a2a4a2e29)) (.fork (.leaf 0x648e527261)
      (.leaf 0xcfc))))))

/-- A part of `db63c3`. -/
def db63c3_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xefe77b) (.leaf 0x22fc95e))
      (.leaf 0x5f9eb6f5a3)) (.fork (.leaf 0x2e9d2ee927) (.leaf 0x26d6bc5))) (.fork (.fork
      (.leaf 0x324b923) (.leaf 0x3235906b61524a4c4e02)) (.fork (.leaf 0x3b75b8ada7)
      (.leaf 0x110e70129553869ae4d026792b08ae44621c8ef2703)))) (.fork (.fork (.fork
      (.leaf 0x1de6eef) (.leaf 0x26dd3647ff373996c96f)) (.fork (.leaf 0x26fea8b)
      (.leaf 0x2b7d38d833b879bcaccf65a2b5d2ca879))) (.fork (.fork (.leaf 0x5744f32753)
      (.leaf 0xbf541099f49b7)) (.fork (.leaf 0x6426093035) (.leaf 0x1b76bf94d522d4f4e72b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5592ac155caac) (.leaf 0xbd1))
      (.leaf 0x138c93a3cb1c28783)) (.fork (.leaf 0x2d7a9a1) (.leaf 0x26cb24e7832ef9548857))) (.fork
      (.fork (.leaf 0x3284e52701) (.leaf 0x26cadcf)) (.fork (.leaf 0x414de76ecd)
      (.leaf 0x1912c8849fd366889)))) (.fork (.fork (.fork (.leaf 0x9414a024fd27c)
      (.leaf 0xe1e70a32116d6824)) (.fork (.leaf 0x5bc5802bbb) (.leaf 0x151ea3f))) (.fork (.fork
      (.leaf 0x20b68b5) (.leaf 0x4a156ee822)) (.fork (.leaf 0x56864b7245)
      (.leaf 0xda849fda088a7)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252928c944)
      (.leaf 0x38d94a8878)) (.leaf 0x6cff21f905)) (.fork (.leaf 0x452534295b)
      (.leaf 0xd0466e3321968c96))) (.fork (.fork (.leaf 0x125f) (.leaf 0xce85e82681110770)) (.fork
      (.leaf 0x56fdc2ede5) (.leaf 0x71638a9c04a55)))) (.fork (.fork (.fork (.leaf 0x82e416a0b1056)
      (.leaf 0x2f797a8a41)) (.fork (.leaf 0x3fa5712b7f) (.leaf 0x127f568272137e72e))) (.fork (.fork
      (.leaf 0x17a688d) (.leaf 0x71a36a5b50)) (.fork (.leaf 0x5b06293135)
      (.leaf 0x45d5c52e207011e9cf38775))))) (.fork (.fork (.fork (.fork (.leaf 0x1976cb9)
      (.leaf 0x15a0a44450179087f)) (.fork (.leaf 0x1c1aa59)
      (.leaf 0x6d42dd76e8acc45fa2f917a83338cd17e79d))) (.fork (.fork (.leaf 0x4524ee272b)
      (.leaf 0x298717b)) (.fork (.leaf 0x5ffde7ef0d) (.leaf 0x70f32c137e829)))) (.fork (.fork
      (.fork (.leaf 0x2b2b593) (.leaf 0x129494532ad4fc966)) (.fork (.leaf 0x49759cecad)
      (.leaf 0x33f1980cac))) (.fork (.fork (.leaf 0x298a8bd) (.leaf 0x3ce9e70f34)) (.fork
      (.leaf 0x603675b371) (.leaf 0x9bb2f64ee4770))))))

/-- A part of `db63c3`. -/
def db63c3_96 : Bank ℕ :=
  .fork db63c3_94 db63c3_95

/-- A part of `db63c3`. -/
def db63c3_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b01d78eb875a) (.leaf 0x45ede90bd5))
      (.leaf 0x648e98b48d)) (.fork (.leaf 0x6cfd14e89d) (.leaf 0x12de929))) (.fork (.fork
      (.leaf 0x301b809) (.leaf 0x15bcaca5512a394f4a52)) (.fork (.leaf 0x5b75a0acd3)
      (.leaf 0xd1c646a75ce28706380d15c8964149e98f44778)))) (.fork (.fork (.fork (.leaf 0x1c56e29)
      (.leaf 0x2f29780929)) (.fork (.leaf 0x48bd50ea7d) (.leaf 0xd1a64722e8f44))) (.fork (.fork
      (.leaf 0x526cef6749) (.leaf 0xa6145e98048b9)) (.fork (.leaf 0x51c6023007)
      (.leaf 0x117c6dda95516a7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x14daa67)
      (.leaf 0x829)) (.leaf 0x26dd25678737d978c767)) (.fork (.leaf 0x52b537a977) (.leaf 0xc98)))
      (.fork (.fork (.leaf 0x271cf2e6e3) (.leaf 0x1bb2dbb)) (.fork (.leaf 0x68fdc6ae0d)
      (.leaf 0x1c61c014e924ff1758b3c439c588b5)))) (.fork (.fork (.fork (.leaf 0x22ff17d)
      (.leaf 0x1a30c8c45c1e80ae1)) (.fork (.leaf 0x566d796bb3) (.leaf 0xe4871e))) (.fork (.fork
      (.leaf 0x3c8512282d) (.leaf 0x12857f9ae4d4f6a6c)) (.fork (.leaf 0x4de64c322f)
      (.leaf 0x49fda0ecc0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x113889a)
      (.leaf 0x1e2e99f)) (.leaf 0x68befff7e1)) (.fork (.leaf 0x20669a5) (.leaf 0x71938a1906a54)))
      (.fork (.fork (.leaf 0xf37) (.leaf 0x64b2df94cc71e)) (.fork (.leaf 0x529dc2eddb)
      (.leaf 0x4482219058818)))) (.fork (.fork (.fork (.leaf 0x2025010) (.leaf 0x3bf1dd0e5c6ed))
      (.fork (.leaf 0x71a55d2ad5) (.leaf 0xe366d46fd538b93fc19e0a0e14))) (.fork (.fork
      (.leaf 0x26f514a7fb) (.leaf 0xda833f55949b2)) (.fork (.leaf 0x4e6e2d3119)
      (.leaf 0x12b67a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1804c00)
      (.leaf 0x1df0eee7683b196e8833)) (.fork (.leaf 0x195ea7f) (.leaf 0x180d89b36f12b679d))) (.fork
      (.fork (.leaf 0x40e4ef271f) (.leaf 0x2d6b01b)) (.fork (.leaf 0x577de9eeff)
      (.leaf 0x16de714b4195ac9be)))) (.fork (.fork (.fork (.leaf 0x292b493) (.leaf 0x1e98f38703))
      (.fork (.leaf 0x40959bac97) (.leaf 0x3879c28824))) (.fork (.fork (.leaf 0x4ea5172855)
      (.leaf 0x26192f895e)) (.fork (.leaf 0x717e50b281) (.leaf 0x345f059))))))

/-- A part of `db63c3`. -/
def db63c3_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1036819) (.leaf 0x1e22881))
      (.leaf 0x6006dd36b7)) (.fork (.leaf 0x1bca985) (.leaf 0x26fecb5))) (.fork (.fork
      (.leaf 0x346ba33) (.leaf 0x15d0ad45562a61508a66)) (.fork (.leaf 0x457dc2edbf)
      (.leaf 0x111954422250a881b)))) (.fork (.fork (.fork (.leaf 0x1e5ef2b)
      (.leaf 0x17dcb6240d1c0899f)) (.fork (.leaf 0x2b56a9f)
      (.leaf 0x1c61d0f41720a103d56d2b592948af44a2094e5c725))) (.fork (.fork (.leaf 0x6034f4a76b)
      (.leaf 0xa4c3bb997ca91)) (.fork (.leaf 0x717e0af04d)
      (.leaf 0x22eb17288c4439da6dbb5ec2b68f4e72a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16ecb74) (.leaf 0x15df)) (.leaf 0x250879b)) (.fork (.leaf 0x63e535299f)
      (.leaf 0xda96d4301b7ef))) (.fork (.fork (.leaf 0x1bca755) (.leaf 0x24d2edb)) (.fork
      (.leaf 0x4a45e92edb) (.leaf 0x68e324b91da5d52d293949ba4aaf697b0a924bd25e112079c)))) (.fork
      (.fork (.fork (.leaf 0x26ab351) (.leaf 0x139a9c832e973e85a)) (.fork (.leaf 0x343ebdf)
      (.leaf 0x2b36bc5))) (.fork (.fork (.leaf 0x22fe8bd) (.leaf 0x2ffd056)) (.fork
      (.leaf 0x5bd652b251) (.leaf 0xf0767dab2d38278d)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x12fa979) (.leaf 0x9d2)) (.leaf 0x76078d3c5f)) (.fork (.leaf 0x49d536a965)
      (.leaf 0x13af9aa44ae23506182422fd0ae79d))) (.fork (.fork (.leaf 0x16bf) (.leaf 0x1148))
      (.fork (.leaf 0x5b55c2aded) (.leaf 0x24d705a81938c9804a7c4d522ed05a7a7)))) (.fork (.fork
      (.fork (.leaf 0x2237117) (.leaf 0x13869be4469974a85)) (.fork (.leaf 0x48b573ab93)
      (.leaf 0x603a4feef271b385128c825))) (.fork (.fork (.leaf 0x341514a819) (.leaf 0xce9)) (.fork
      (.leaf 0x5bce2f7135) (.leaf 0x714b808f4e74c))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a0ed05) (.leaf 0x15c6a57459a09c8a5)) (.fork (.leaf 0x1e5eacf)
      (.leaf 0x6d420c905a7a63c4138471e))) (.fork (.fork (.leaf 0x24ba775) (.leaf 0x92b37d978c769))
      (.fork (.leaf 0x718de8af39) (.leaf 0xd065fcaef137e72e)))) (.fork (.fork (.fork
      (.leaf 0x16c4b615b02d7d6bc) (.leaf 0x15dcae93325538984)) (.fork (.leaf 0x4dad9becbb)
      (.leaf 0x22fd16a829))) (.fork (.fork (.leaf 0x5ba5162875) (.leaf 0x9b94dc26d936a)) (.fork
      (.leaf 0x68ce74b385) (.leaf 0x3c197b2896))))))

/-- A part of `db63c3`. -/
def db63c3_99 : Bank ℕ :=
  .fork db63c3_97 db63c3_98

/-- A part of `db63c3`. -/
def db63c3_100 : Bank ℕ :=
  .fork db63c3_96 db63c3_99

/-- A part of `db63c3`. -/
def db63c3_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe5e729) (.leaf 0xf41))
      (.leaf 0x5f6e92b489)) (.fork (.leaf 0x68bd15e891) (.leaf 0xe52701))) (.fork (.fork
      (.leaf 0xc02600b0017fe) (.leaf 0xf2c7823b71d68e8c728)) (.fork (.leaf 0x2ba6ccf)
      (.leaf 0xe035eaa220f42770)))) (.fork (.fork (.fork (.leaf 0x7113881c3ce1c)
      (.leaf 0x44121e10507fd)) (.fork (.leaf 0x226eaa9)
      (.leaf 0x2ba55cea5d52d22f4dbc4ad2094f2c724))) (.fork (.fork (.leaf 0x275e7a5)
      (.leaf 0xa4d45497b4893)) (.fork (.leaf 0x4e3e08f001) (.leaf 0x93ec5f2230ad856b29f94f872b)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13929c7) (.leaf 0x273e855))
      (.leaf 0x26b524277d3789764751)) (.fork (.leaf 0x28f297d) (.leaf 0xbf541099f49b2))) (.fork
      (.fork (.leaf 0x247cdde6e5) (.leaf 0x19d2ca3)) (.fork (.leaf 0x688dc3ee0d)
      (.leaf 0x68fd4aa9ae)))) (.fork (.fork (.fork (.leaf 0x22eb171)
      (.leaf 0x344d90e8b33cd9a0cad7)) (.fork (.leaf 0x52357a2ba7) (.leaf 0x6039c6c825))) (.fork
      (.fork (.leaf 0x1de6833) (.leaf 0xe2fed2652928a942c91247510e82d3fe5958caa56da5a12c884c))
      (.fork (.leaf 0x6d362eb161) (.leaf 0x1e9cf1e774)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1112887) (.leaf 0x3c31d8cda4)) (.leaf 0x6d4ede76d5)) (.fork
      (.leaf 0x3cfd38e945) (.leaf 0x49f195484a))) (.fork (.fork (.leaf 0xdff) (.leaf 0x147c926))
      (.fork (.leaf 0x4dfdc1adcd) (.leaf 0x3451a1e5ef2f7112877c)))) (.fork (.fork (.fork
      (.leaf 0x1ff2ff3) (.leaf 0x1804b764171c589c9)) (.fork (.leaf 0x3222adb)
      (.leaf 0x718701ce3670bb79504a725))) (.fork (.fork (.leaf 0x717cf2e78d)
      (.leaf 0x82c3265700a68)) (.fork (.leaf 0x4a562ff10f) (.leaf 0x38a12b67a7))))) (.fork (.fork
      (.fork (.fork (.leaf 0x5ef2f717b4bd8) (.leaf 0x1bc4dd86dd36c16d8823)) (.fork
      (.leaf 0x2ecd536a41) (.leaf 0x1b45))) (.fork (.fork (.leaf 0x1fee725) (.leaf 0x2b2701b))
      (.fork (.leaf 0x5705e5eefd) (.leaf 0xdbd)))) (.fork (.fork (.fork (.leaf 0x274b3a3)
      (.leaf 0x1c60da42fdd160798)) (.fork (.leaf 0x3c5d9cec8d) (.leaf 0x2fdacfd))) (.fork (.fork
      (.leaf 0x4dad0fa85b) (.leaf 0x2259118832)) (.fork (.leaf 0x6d2650b271) (.leaf 0xacf))))))

/-- A part of `db63c3`. -/
def db63c3_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3d31e90f447a0) (.leaf 0x2f517a0bce))
      (.leaf 0x686eb775b1)) (.fork (.leaf 0x195e969) (.leaf 0x1e5acfd))) (.fork (.fork
      (.leaf 0x3453a25) (.leaf 0xf4478e3bd1d98ea4720)) (.fork (.leaf 0x4095beadaf)
      (.leaf 0x4e4271c8ae44321690b082d4112064ef2703)))) (.fork (.fork (.fork (.leaf 0x1e12f07)
      (.leaf 0x2b3d5948093789994981)) (.fork (.leaf 0x292aa93) (.leaf 0x49fdc28ad74dc26d92c884c)))
      (.fork (.fork (.leaf 0x5bccf4675d) (.leaf 0x5bc9c649d3)) (.fork (.leaf 0x68ce0b703d)
      (.leaf 0x1c58dbb45a9e9cf3a72e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x56d2b615acad4)
      (.leaf 0x139e)) (.leaf 0x139693f3cd9c3c78f)) (.fork (.leaf 0x2fb69a5) (.leaf 0x22f67a3)))
      (.fork (.fork (.leaf 0x33ccef6703) (.leaf 0x2daae15)) (.fork (.leaf 0x4575e5aed3)
      (.leaf 0x5eaa6811768b54129e9cefc72b)))) (.fork (.fork (.fork (.leaf 0x251b28b)
      (.leaf 0x8294121702724)) (.fork (.leaf 0x2fe6bcb) (.leaf 0x28f2bc1))) (.fork (.fork
      (.leaf 0x226e879) (.leaf 0xb76)) (.fork (.leaf 0x5ba651b249) (.leaf 0x1b51783b4119688a7))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4b425992c8962) (.leaf 0x717de90bd4))
      (.leaf 0x6d47473a1b)) (.fork (.leaf 0x48f52fa969) (.leaf 0x3d112948bf))) (.fork (.fork
      (.leaf 0x147b) (.leaf 0x117c7a6)) (.fork (.leaf 0x5755c5ade7)
      (.leaf 0x347ee32706af7d4aa9ab4d422d51107a7)))) (.fork (.fork (.fork (.leaf 0x20cb061)
      (.leaf 0x24d125e8853b69954a7b)) (.fork (.leaf 0x4185802b7f)
      (.leaf 0xc0749fdde4e3670a271928c825))) (.fork (.fork (.leaf 0x32d50aa819)
      (.leaf 0x6cfda0a9b3)) (.fork (.leaf 0x5b862d7137) (.leaf 0x6cf5a0a78d))))) (.fork (.fork
      (.fork (.fork (.leaf 0x199eccb) (.leaf 0x15b4a4e40f17b8891)) (.fork (.leaf 0x1de6a93)
      (.leaf 0x3ab1d30e5c724))) (.fork (.fork (.leaf 0x246a747) (.leaf 0x3233171)) (.fork
      (.leaf 0x68bde7ef21) (.leaf 0x32214a7a463815bbabcf)))) (.fork (.fork (.fork (.leaf 0x2b7f5bb)
      (.leaf 0x275139e65dae7150896c)) (.fork (.leaf 0x2516cb1) (.leaf 0x6602a412f0748))) (.fork
      (.fork (.leaf 0x2ba68b5) (.leaf 0x45822bd15c)) (.fork (.leaf 0x649675b37b)
      (.leaf 0x19237a4af613a4778))))))

/-- A part of `db63c3`. -/
def db63c3_103 : Bank ℕ :=
  .fork db63c3_101 db63c3_102

/-- A part of `db63c3`. -/
def db63c3_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ba1dc8ee076e) (.leaf 0x3d217aa770))
      (.leaf 0x6cfe95f4a5)) (.fork (.leaf 0x2b7d38e91d) (.leaf 0x246aba9))) (.fork (.fork
      (.leaf 0x322790f) (.leaf 0x7a13cb9e0cef2)) (.fork (.leaf 0x6435a0ace7)
      (.leaf 0x19208bc3d25c64e306de300551095b45f22e1112872)))) (.fork (.fork (.fork
      (.leaf 0x1c6ee33) (.leaf 0x24a924a7f93709954963)) (.fork (.leaf 0x49d559aa7d)
      (.leaf 0x5572a914d0a54))) (.fork (.fork (.leaf 0x531cf4e74d) (.leaf 0xa42401997c977)) (.fork
      (.leaf 0x573e0af011) (.leaf 0x6dda9553567a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x54a2a49520a8e) (.leaf 0x72e)) (.leaf 0x24b8773)) (.fork (.leaf 0x569d33e981)
      (.leaf 0x13849b8))) (.fork (.fork (.leaf 0x2b7cf2e6ed) (.leaf 0x24bae05)) (.fork
      (.leaf 0x6d5dc6ae17) (.leaf 0x32459059d645ca2d11405e826812e0770)))) (.fork (.fork (.fork
      (.leaf 0x24b3255) (.leaf 0x45222690306d8)) (.fork (.leaf 0x5af579ebc1) (.leaf 0xece703)))
      (.fork (.fork (.leaf 0x1ff284f) (.leaf 0x1393)) (.fork (.leaf 0x52564cb23d)
      (.leaf 0x117d)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x45f22f11748b8)
      (.leaf 0x20af039)) (.leaf 0x6d5701b7f1)) (.fork (.leaf 0x443d2ce95f) (.leaf 0x648179c99e)))
      (.fork (.fork (.leaf 0x110b) (.leaf 0xcc05d42a412f0748)) (.fork (.leaf 0x52f5c56ddb)
      (.leaf 0x68be2e4e3271638297b4bd852aa6ad34494545da224f4e79c3bf1df0e5c728)))) (.fork (.fork
      (.fork (.leaf 0x207f03d) (.leaf 0x44b2231064807)) (.fork (.leaf 0x37d578ab6b)
      (.leaf 0x49fde84ef270a26e528c944))) (.fork (.fork (.leaf 0x2b2d136805) (.leaf 0x68ff46a897))
      (.fork (.leaf 0x5246293121) (.leaf 0x646ab551757153815c04a594d5a68133c97045aa094f4e775)))))
      (.fork (.fork (.fork (.fork (.leaf 0x65832b9958caa) (.leaf 0x2b2547a8994069774873)) (.fork
      (.leaf 0x3765522a55) (.leaf 0xb8b))) (.fork (.fork (.leaf 0x221e72f) (.leaf 0x24bb111))
      (.fork (.leaf 0x5bdde9af07) (.leaf 0x93fafe537e95a)))) (.fork (.fork (.fork (.leaf 0x29634af)
      (.leaf 0x7a73d1191e94a)) (.fork (.leaf 0x48d598acad) (.leaf 0x45ea2e095a))) (.fork (.fork
      (.leaf 0x291a88d) (.leaf 0x36f9b78dba)) (.fork (.leaf 0x5bd675b367)
      (.leaf 0x196ca884b7a5790ae770))))))

/-- A part of `db63c3`. -/
def db63c3_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x106682f) (.leaf 0x26e13689b2))
      (.leaf 0x6476dd76c3)) (.fork (.leaf 0x1c2e9b9) (.leaf 0x343acfd))) (.fork (.fork
      (.leaf 0x36a7b51) (.leaf 0xf4c79c3c41df8eca)) (.fork (.leaf 0x45edc66dbb)
      (.leaf 0x931443a078f317193809524a5545f22290ac84d4169de4ee2701)))) (.fork (.fork (.fork
      (.leaf 0x1e76f39) (.leaf 0x2fd56d282138499f49b5)) (.fork (.leaf 0x5add55eaa5)
      (.leaf 0x4e2e4fecfc))) (.fork (.fork (.leaf 0x6484f4276f) (.leaf 0x68b9e7cadf)) (.fork
      (.leaf 0x493e27310f) (.leaf 0x1b767a7))))) (.fork (.fork (.fork (.fork (.leaf 0x1764bb0)
      (.leaf 0x13ae94b3d39c6c7a3)) (.fork (.leaf 0x648d3a69a1)
      (.leaf 0xc07601a2ff118830c0015a27a6))) (.fork (.fork (.leaf 0x1c6a7a5) (.leaf 0x274ef4d))
      (.fork (.leaf 0x4e9de9aee5) (.leaf 0x1a3fc93a67d16a7a7)))) (.fork (.fork (.fork
      (.leaf 0x9be4dea6f1376) (.leaf 0x16e0b6b2ef50ec75e)) (.fork (.leaf 0x368abf9)
      (.leaf 0x2012cc1))) (.fork (.fork (.leaf 0x49ad12684d) (.leaf 0x2f19778b80)) (.fork
      (.leaf 0x643e4fb25d) (.leaf 0x1a23)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x134a9a1) (.leaf 0x22f7167)) (.leaf 0x4b925a12946e3)) (.fork (.leaf 0x26ce973)
      (.leaf 0x4d91b9ccbb))) (.fork (.fork (.leaf 0x1a27) (.leaf 0x112282d)) (.fork
      (.leaf 0x643dc3ee01) (.leaf 0x3469910a4645d2078e37706af4179ca554452220f4e77e)))) (.fork
      (.fork (.fork (.leaf 0x228313f) (.leaf 0x15b4ad53bf1998a99)) (.fork (.leaf 0x24e2b93)
      (.leaf 0x3795304980))) (.fork (.fork (.leaf 0x37b50ea825) (.leaf 0x17bcbd4)) (.fork
      (.leaf 0x600e2e7141) (.leaf 0x49adc3ce02682af694aa9c34d71e34efc77c))))) (.fork (.fork (.fork
      (.fork (.leaf 0x6ee3769bb0dd6) (.leaf 0x29688b3)) (.fork (.leaf 0x406d546a67)
      (.leaf 0x1294832bfddc66825))) (.fork (.fork (.leaf 0x252a7a7) (.leaf 0x4e29e54785)) (.fork
      (.leaf 0x498e066ff9) (.leaf 0x17f09bf)))) (.fork (.fork (.fork (.leaf 0x2dd76e9)
      (.leaf 0x180ec02337d794ab2)) (.fork (.leaf 0x275acbb) (.leaf 0x9bba6a12da958))) (.fork (.fork
      (.leaf 0x5fd514a87d) (.leaf 0x568ab4159a)) (.fork (.leaf 0x6d4675338b) (.leaf 0x761))))))

/-- A part of `db63c3`. -/
def db63c3_106 : Bank ℕ :=
  .fork db63c3_104 db63c3_105

/-- A part of `db63c3`. -/
def db63c3_107 : Bank ℕ :=
  .fork db63c3_103 db63c3_106

/-- A part of `db63c3`. -/
def db63c3_108 : Bank ℕ :=
  .fork db63c3_100 db63c3_107

/-- A part of `db63c3`. -/
def db63c3_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4a71f) (.leaf 0x877))
      (.leaf 0x5bde98b479)) (.fork (.leaf 0x649517a88b) (.leaf 0xd1568a3449a22))) (.fork (.fork
      (.leaf 0x2fe37eb) (.leaf 0x1c68e2f34155a89bc)) (.fork (.leaf 0x566d9beccf)
      (.leaf 0xd1fc192064eca5ef2258f42779)))) (.fork (.fork (.fork (.leaf 0x70c3859c28e12)
      (.leaf 0x3b51d80e486e5)) (.fork (.leaf 0x2222a7f)
      (.leaf 0x3b0380e8bf45f626d06682c36f12bc798))) (.fork (.fork (.leaf 0x274e7a1)
      (.leaf 0xa4344f978c883)) (.fork (.leaf 0x4dae04b001) (.leaf 0x82bc10dff0ff6))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x13869bd) (.leaf 0xcb5)) (.leaf 0x88d4441b7c72b)) (.fork
      (.leaf 0x4e5537a96d) (.leaf 0xaddb3ed968c96))) (.fork (.fork (.leaf 0x2274f0a6db)
      (.leaf 0x1752b8b)) (.fork (.leaf 0x687dc2ee0d)
      (.leaf 0xd1c6482de7293710b0054aa8be458222109882d)))) (.fork (.fork (.fork (.leaf 0x22d7167)
      (.leaf 0x34359028ad3ca99f4acf)) (.fork (.leaf 0x51cd766ba9)
      (.leaf 0x5baa5150648283881c18a544a51d30e5c724))) (.fork (.fork (.leaf 0x38dd17e829)
      (.leaf 0x24fce1e)) (.fork (.leaf 0x64662e3149) (.leaf 0x14af6839e3cee8770)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x44122010fc87c) (.leaf 0x1e98f48)) (.leaf 0x6d36dd76d7))
      (.fork (.leaf 0x3cad366945) (.leaf 0x3889c30828))) (.fork (.fork (.leaf 0xdb9)
      (.leaf 0x7193469804aea4e920b8f44)) (.fork (.leaf 0x4a15c5adc5)
      (.leaf 0x1a3fd19687aba511782d3cd1c14adb52c225111282d40d9e9cef877b)))) (.fork (.fork (.fork
      (.leaf 0x1fd4fe8) (.leaf 0x1800b744161c509c7)) (.fork (.leaf 0x3202acb)
      (.leaf 0x301d5959c749d607af38765385dbcacfd4129e74f06753))) (.fork (.fork (.leaf 0x68fcf4e77f)
      (.leaf 0xe2f2fdd15c796)) (.fork (.leaf 0x4a2e2eb10f) (.leaf
      (words [0xa554b222f9178797, 0xc56cc26012f515b6, 0x1760b4f447a138b1, 0xcf4a5252717a8bac,
      0xc01574a9753a09])))))) (.fork (.fork (.fork (.fork (.leaf 0x17a2bcf)
      (.leaf 0x54f2a514d8805)) (.fork (.leaf 0x2e054d2a41) (.leaf 0x5bcadd117a8bc45c2281135)))
      (.fork (.fork (.leaf 0x1e8679d) (.leaf 0x227afe9)) (.fork (.leaf 0x568de26eff)
      (.leaf 0x701a68933c77e)))) (.fork (.fork (.fork (.leaf 0x9d24e8a74139e)
      (.leaf 0x1a28d0f2f6d12877c)) (.fork (.leaf 0x3875a0ac83) (.leaf 0x2b36cc9))) (.fork (.fork
      (.leaf 0x4d8d0e6855) (.leaf 0x38c5a32c00d74a744f42)) (.fork (.leaf 0x68c650b26d)
      (.leaf 0xf2d))))))

/-- A part of `db63c3`. -/
def db63c3_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ce1e68f30796) (.leaf 0x17b49aa))
      (.leaf 0x6036bbf5a1)) (.fork (.leaf 0x2fdd38e927) (.leaf 0x26febdf))) (.fork (.fork
      (.leaf 0x343fa1b) (.leaf 0x718b2216e0a584a022d0e20)) (.fork (.leaf 0x3fadb76db1)
      (.leaf 0x944c9fd5ac965)))) (.fork (.fork (.fork (.leaf 0x1dfeefd)
      (.leaf 0x290947a803375997c979)) (.fork (.leaf 0x4e6d5b6a8b)
      (.leaf 0x9c649fdc28cc06562b5d2f072b))) (.fork (.fork (.leaf 0x5b14eea761)
      (.leaf 0xb6f3879a0c9c3)) (.fork (.leaf 0x688609303f) (.leaf 0x22e4e3271636ed7eea54)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5682b39598aca) (.leaf 0xbce))
      (.leaf 0x139093c3cc1c30785)) (.fork (.leaf 0x2da29b9)
      (.leaf 0x568275f36c9b3cd7a6bb3548be418608500076538cd998cbb65a26110ae7a3))) (.fork (.fork
      (.leaf 0x332cea6703) (.leaf 0x2d7ae05)) (.fork (.leaf 0x4435dbaed3)
      (.leaf 0x5baa8fd4785e82aa154ca544ada2ed16a873)))) (.fork (.fork (.fork (.leaf 0x250327f)
      (.leaf 0x79d3cc16ee832)) (.fork (.leaf 0x5f7d7b2bcb) (.leaf 0x227abc5))) (.fork (.fork
      (.leaf 0x221e851) (.leaf 0x1285)) (.fork (.leaf 0x5b164cb251)
      (.leaf 0xda83d359f8cce5522514f0a766)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x25792b4958) (.leaf 0x1c5f81f38397a8adf)) (.leaf 0x6d5724f907)) (.fork
      (.leaf 0x459d37e95b) (.leaf 0x65629f12c884c))) (.fork (.fork (.leaf 0x136f)
      (.leaf 0x15a09b8)) (.fork (.leaf 0x5725c46de5)
      (.leaf 0xd1fb8c97beab052aa6e13508b5449222109a7a7)))) (.fork (.fork (.fork (.leaf 0x20b7059)
      (.leaf 0x7073811b7ca55)) (.fork (.leaf 0x4025752b81)
      (.leaf 0x24ff17c8b4419e098f3877938d9c2ce1470136f13929c24e026e528c725))) (.fork (.fork
      (.leaf 0x320d046819) (.leaf 0x760d802bf7)) (.fork (.leaf 0x5b662bf137)
      (.leaf 0x1c52e207011e9cf38775))))) (.fork (.fork (.fork (.fork (.leaf 0x198acc1)
      (.leaf 0x15aaa4940c97a4889)) (.fork (.leaf 0x388d5b6a59) (.leaf 0x41994d879d))) (.fork (.fork
      (.leaf 0x45c4f3272b) (.leaf 0x31f7153)) (.fork (.leaf 0x63e5e42f17) (.leaf 0x1c3c9bf))))
      (.fork (.fork (.fork (.leaf 0xad656aab515a6) (.leaf 0x275139e65bae7150896c)) (.fork
      (.leaf 0x49fda0ecad) (.leaf 0x3411990cb4))) (.fork (.fork (.leaf 0x2b42883)
      (.leaf 0x414a0a104c)) (.fork (.leaf 0x641671b379) (.leaf 0x1a3dc91a95533c890))))))

/-- A part of `db63c3`. -/
def db63c3_111 : Bank ℕ :=
  .fork db63c3_109 db63c3_110

/-- A part of `db63c3`. -/
def db63c3_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b51da0ecc764) (.leaf 0x6cfd14e78f))
      (.leaf 0x649e98f495)) (.fork (.leaf 0x71851628a7) (.leaf 0x1beabc5))) (.fork (.fork
      (.leaf 0x1908c836413205900) (.leaf 0x17a8bc0)) (.fork (.leaf 0x300ecdf)
      (.leaf 0x4d726912bc94a)))) (.fork (.fork (.fork (.leaf 0x1c66e31) (.leaf 0x8a044d9b78959))
      (.fork (.leaf 0x24baa7d) (.leaf 0x16e2b6f3879386873))) (.fork (.fork (.leaf 0x52e4f32749)
      (.leaf 0x92a3fc9954965)) (.fork (.leaf 0x567604b011)
      (.leaf 0x68e652717a6ddb0094aa9ab4ad22f91787a2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1502a7d) (.leaf 0xe03)) (.leaf 0x26dd25678737d978c76b)) (.fork (.leaf 0x530d3a6979)
      (.leaf 0xcde))) (.fork (.fork (.leaf 0x2a6cea66ef) (.leaf 0x246addb)) (.fork
      (.leaf 0x6d2dc5ae17) (.leaf 0x1a3f7022f55796adb4e1267d16a7a7)))) (.fork (.fork (.fork
      (.leaf 0x248f245) (.leaf 0x1a3ec9345f9e9cae9)) (.fork (.leaf 0x57457f2bb3)
      (.leaf 0x603b019808))) (.fork (.fork (.leaf 0x3d2517282d) (.leaf 0x942ae7d5a2965)) (.fork
      (.leaf 0x4e8e50b22f) (.leaf 0x79c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x11628af) (.leaf 0x274e855)) (.leaf 0x6d470137eb)) (.fork (.leaf 0x20a29c1)
      (.leaf 0x8bd45c171495a))) (.fork (.fork (.leaf 0x1027) (.leaf 0xcac5ca29f12c884c)) (.fork
      (.leaf 0x52c5c42ddb) (.leaf 0x6d4f43d924b7a4a522f917b79738d19849b24af9e58e026ed)))) (.fork
      (.fork (.fork (.leaf 0x206b02f) (.leaf 0x89244420b9034805)) (.fork (.leaf 0x369d6eeb6d)
      (.leaf 0x20cf0505682999050796))) (.fork (.fork (.leaf 0x29ed096805) (.leaf 0x2de4e32)) (.fork
      (.leaf 0x4ebe2ff11b) (.leaf 0x191c8baa67d2e094545aa094f4e775))))) (.fork (.fork (.fork (.fork
      (.leaf 0x191cc8c) (.leaf 0x246884f)) (.fork (.leaf 0x198aa93)
      (.leaf 0x180eb7bd77e2ff17c88c4185e84f0671b22bcf4c7a0))) (.fork (.fork (.leaf 0x415cf2e71f)
      (.leaf 0x247310d)) (.fork (.leaf 0x5bade8af07) (.leaf 0x2dbf27f719b4197f29bf4bd21e50507a6))))
      (.fork (.fork (.fork (.leaf 0x14a8a5352929454a0) (.leaf 0x22f916881b)) (.fork
      (.leaf 0x45459e2ca1) (.leaf 0xae5570199c756))) (.fork (.fork (.leaf 0x28f2875)
      (.leaf 0x9d64e8996a970)) (.fork (.leaf 0x565e6cf35d) (.leaf 0x1a388283b29c3e85b))))))

/-- A part of `db63c3`. -/
def db63c3_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1052825) (.leaf 0x68ab451a24))
      (.leaf 0x643edc76bd)) (.fork (.leaf 0x1c0a9a3) (.leaf 0x2936cc1))) (.fork (.fork
      (.leaf 0x367db3c) (.leaf 0x34119e0cdc66432d192cc8c)) (.fork (.leaf 0x45adc46dbf) (.leaf
      (words [0x7793b89db8eb4728, 0x17c8b8444a15d064, 0x439c68e02568a955, 0xd7ce1a2d111a88c4,
      0x16f39]))))) (.fork (.fork (.fork (.leaf 0x1e62f2f) (.leaf 0x17e4b6640f1c189ab)) (.fork
      (.leaf 0x56ed596a99) (.leaf 0x3cc1386832))) (.fork (.fork (.leaf 0x6434f1a76f)
      (.leaf 0xd0d3ca99f4ad1)) (.fork (.leaf 0x48be22f10d) (.leaf 0x416d4b27a7))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1716b89) (.leaf 0xec6)) (.leaf 0x13ae94b3d39c6c7a1)) (.fork
      (.leaf 0x643537a99f) (.leaf 0xc06dbdde9af3e))) (.fork (.fork (.leaf 0x1c0a773)
      (.leaf 0x1381)) (.fork (.leaf 0x4e05e42ee5)
      (.leaf 0x1926c9152ea928f4c7152f697a299f4bd223104a75d)))) (.fork (.fork (.fork
      (.leaf 0x26cf363) (.leaf 0x15c6ade3329762752)) (.fork (.leaf 0x68bd7eebd9)
      (.leaf 0x2ba2bf9))) (.fork (.fork (.leaf 0x248a851) (.leaf 0x6d2e517274)) (.fork
      (.leaf 0x601650b255) (.leaf 0x1a0878d)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x130e983) (.leaf 0x3246bd5)) (.leaf 0x85442520b10446db)) (.fork (.leaf 0x4a15392963)
      (.leaf 0x3bd1dc0e54702))) (.fork (.fork (.leaf 0x17f7) (.leaf 0xee272b)) (.fork
      (.leaf 0x5fcdc3edf5) (.leaf 0x22e8e37707380d4aa77e)))) (.fork (.fork (.fork
      (.leaf 0x89c44da269132) (.leaf 0x293148e88f3bb997ca8f)) (.fork (.leaf 0x4925782b93)
      (.leaf 0x10645fc299d4a4a3f4dca4a517e796))) (.fork (.fork (.leaf 0x371509a825)
      (.leaf 0x717915c796)) (.fork (.leaf 0x5fbe2c3141) (.leaf 0x52ca2d0f4e756))))) (.fork (.fork
      (.fork (.fork (.leaf 0x1b7edbb) (.leaf 0x15caa5945aa0a48a7)) (.fork (.leaf 0x3fdd4fea6d)
      (.leaf 0xf4c7953c41d94833))) (.fork (.fork (.leaf 0x250a799) (.leaf 0x9bb3c5979c775)) (.fork
      (.leaf 0x44a6022fe9) (.leaf 0x341937e72e)))) (.fork (.fork (.fork (.leaf 0xb715b82dbd6dc)
      (.leaf 0x16f2b74334d778aa4)) (.fork (.leaf 0x4e2d9f6cb5)
      (.leaf 0x367da1cbfc5fcafd95c8ae056fab7938c8223cb19f4aca4c3261113687e))) (.fork (.fork
      (.leaf 0x5bcd176875) (.leaf 0xa4051fa8f9478)) (.fork (.leaf 0x68f675b387) (.leaf 0xf06))))))

/-- A part of `db63c3`. -/
def db63c3_114 : Bank ℕ :=
  .fork db63c3_112 db63c3_113

/-- A part of `db63c3`. -/
def db63c3_115 : Bank ℕ :=
  .fork db63c3_111 db63c3_114

/-- A part of `db63c3`. -/
def db63c3_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe9a747) (.leaf 0x1e90bd9))
      (.leaf 0x641e94f495)) (.fork (.leaf 0x68e5172891) (.leaf 0x110e819))) (.fork (.fork
      (.leaf 0x3007801) (.leaf 0x116089c44421d1098824)) (.fork (.leaf 0x2bbaccf)
      (.leaf 0x68e275ce36719380d7aa8b44572258f4c7a2)))) (.fork (.fork (.fork (.leaf 0x1c42e1f)
      (.leaf 0xab255429b14b091f)) (.fork (.leaf 0x22bead1) (.leaf 0x603a2fae36))) (.fork (.fork
      (.leaf 0x522ced674d) (.leaf 0x52ba2cc8a5)) (.fork (.leaf 0x4e9e0c3001)
      (.leaf 0x14c68bdc5ca218e3260129f13a27a7))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x29614a8a52) (.leaf 0x16f0)) (.leaf 0x26c524a78137a977475d)) (.fork
      (.leaf 0x5265352977) (.leaf 0xc075bda0cce36))) (.fork (.fork (.leaf 0x26acef66e5)
      (.leaf 0x1feadb1)) (.fork (.leaf 0x68cdc5ae0d) (.leaf 0x32469d34cf9e8cee8772)))) (.fork
      (.fork (.fork (.leaf 0x22fb179) (.leaf 0x1a2ec8b45b9e7cadf)) (.fork (.leaf 0x52d57f2ba7)
      (.leaf 0x8be419e078f3e7153769b78aa44a522bcf3a72f))) (.fork (.fork (.leaf 0x3c250f2833)
      (.leaf 0x12855b5ab31594828)) (.fork (.leaf 0x71962e7169)
      (.leaf 0xb765ba25152887142fe0f38798)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x44b2251124890) (.leaf 0x688343da1a)) (.leaf 0x686efd77e1)) (.fork (.leaf 0x1ff2967)
      (.leaf 0x4e3196c856))) (.fork (.fork (.leaf 0xee7) (.leaf 0x6422db14a8824)) (.fork
      (.leaf 0x521dbeedd9) (.leaf 0x3469a20706af4512e77b)))) (.fork (.fork (.fork (.leaf 0x2002ffd)
      (.leaf 0x1808b784181c609d3)) (.fork (.leaf 0x3452adb)
      (.leaf 0x71a694b27f70a2b293869b54be25e92e4970))) (.fork (.fork (.leaf 0x258d0967fb)
      (.leaf 0xc00337d78caae)) (.fork (.leaf 0x4dae287117) (.leaf 0x1e84f4065626b92b67a7)))))
      (.fork (.fork (.fork (.fork (.leaf 0x17bebdb) (.leaf 0x6f33771b7c825)) (.fork
      (.leaf 0x2fdd5bea3f) (.leaf 0xf0670136f0f3a74d))) (.fork (.fork (.leaf 0x406ceb671f)
      (.leaf 0x2b8b04d)) (.fork (.leaf 0x5755e86efd) (.leaf 0x2bad3a67a3)))) (.fork (.fork (.fork
      (.leaf 0x1480a3f51f28f5478) (.leaf 0x1c6ada930051747a2)) (.fork (.leaf 0x3fa5942c97)
      (.leaf 0x1d98eb8702))) (.fork (.fork (.leaf 0x4e3513a857) (.leaf 0xca0)) (.fork
      (.leaf 0x6d2e517279) (.leaf 0x79532e95b6855))))))

/-- A part of `db63c3`. -/
def db63c3_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf4e7a5) (.leaf 0x4182002adb))
      (.leaf 0x6d4ebaf5c1)) (.fork (.leaf 0x199e985) (.leaf 0x24bacad))) (.fork (.fork
      (.leaf 0x3467a2f) (.leaf 0x8be44b22090b4832)) (.fork (.leaf 0x44d5bdadbb)
      (.leaf 0x9414a01c04ada56c2b594f6a554d722b8ef2703)))) (.fork (.fork (.fork (.leaf 0x1e30f16)
      (.leaf 0x15a0acb3791998983)) (.fork (.leaf 0x53055d2a8f) (.leaf 0x419dc56de5))) (.fork (.fork
      (.leaf 0x6004f32767) (.leaf 0x9bc445996ca85)) (.fork (.leaf 0x68fe0cf03f)
      (.leaf 0x36a9b50c8238d9c28e056f2a96537295f))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15b6ad7) (.leaf 0x986)) (.leaf 0x13a29453d09c54797)) (.fork (.leaf 0x2fde9b9)
      (.leaf 0x6d4701d80dc035bdebbf5a3ad041853088ba))) (.fork (.fork (.leaf 0x341cf1e703)
      (.leaf 0x1de2ed3)) (.fork (.leaf 0x4a15e82edb) (.leaf 0x68fd7a099f4ada2ed16a7a7)))) (.fork
      (.fork (.fork (.leaf 0x252b293) (.leaf 0x127e93a32b172684c)) (.fork (.leaf 0x320ebd5)
      (.leaf 0x2932bd9))) (.fork (.fork (.leaf 0x22e68b3) (.leaf 0x12566fb2f18ed4768)) (.fork
      (.leaf 0x5bb651b251) (.leaf 0x6d45e0cd04)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12e696d) (.leaf 0xf4d)) (.leaf 0x7607473a2f)) (.fork (.leaf 0x249e969)
      (.leaf 0x19bac99))) (.fork (.fork (.leaf 0x159f) (.leaf 0xf20)) (.fork (.leaf 0x5af5c0aded)
      (.leaf 0x15be9c5c119998cca6642f7d5b6acb54f295516a88d)))) (.fork (.fork (.fork
      (.leaf 0x221f10d) (.leaf 0x24b8a7f)) (.fork (.leaf 0x44d577ab8b)
      (.leaf 0x180ec0249fe2f8ff26552b413909bf4b42599096825))) (.fork (.fork (.leaf 0x339d10e819)
      (.leaf 0x31f2cf1)) (.fork (.leaf 0x5bae2e7137) (.leaf 0x190f82d411a066f386829e9cee874c)))))
      (.fork (.fork (.fork (.fork (.leaf 0x19e4cf0) (.leaf 0x15baa51456a08489b)) (.fork
      (.leaf 0x1e0eaa7) (.leaf 0x5761e20eca71b38d0f4e757))) (.fork (.fork (.leaf 0x249275d)
      (.leaf 0x9b13c0977475b)) (.fork (.leaf 0x6d45e92f2b) (.leaf 0x387da0acb75de2ee904a75c))))
      (.fork (.fork (.fork (.leaf 0x2ba75d1) (.leaf 0x14c4a5d330552497a)) (.fork
      (.leaf 0x4d5d99ecb7) (.leaf 0x5ba1e86f07))) (.fork (.fork (.leaf 0x2bbe8bd)
      (.leaf 0x932498a4c125c)) (.fork (.leaf 0x68a6737385) (.leaf 0xd1ebd25e0c773))))))

/-- A part of `db63c3`. -/
def db63c3_118 : Bank ℕ :=
  .fork db63c3_116 db63c3_117

/-- A part of `db63c3`. -/
def db63c3_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeea773) (.leaf 0x17eebd9))
      (.leaf 0x760e9874b9)) (.fork (.leaf 0x2ddd28e929) (.leaf 0x24babd1))) (.fork (.fork
      (.leaf 0xc936493245920) (.leaf 0x11728af44da21cdbc)) (.fork (.leaf 0x346ecf3)
      (.leaf 0x4439c6ead752aa1c8ef2703)))) (.fork (.fork (.fork (.leaf 0x1da4ed0)
      (.leaf 0x26d93627fe373196896d)) (.fork (.leaf 0x4a0d5b6a81) (.leaf 0x9c649d1e58e14))) (.fork
      (.fork (.leaf 0x56ecf06751) (.leaf 0xaca3789994983)) (.fork (.leaf 0x5fae087025)
      (.leaf 0x36ed4aa7a7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x5542a99548aa2)
      (.leaf 0x117b)) (.leaf 0x270526a79138297b477b)) (.fork (.leaf 0x571537a981)
      (.leaf 0xda8e036fd76f7aefd6eeb46f2b))) (.fork (.fork (.leaf 0x17a6775) (.leaf 0x250ae2b))
      (.fork (.leaf 0x71b5c6ae21) (.leaf 0x71a74719208bdbce138695b)))) (.fork (.fork (.fork
      (.leaf 0x24db26b) (.leaf 0x2b695a0a3f)) (.fork (.leaf 0x2da2bc1) (.leaf 0x12b2927))) (.fork
      (.fork (.leaf 0x206688d) (.leaf 0x250a965)) (.fork (.leaf 0x531652f235) (.leaf 0xf43))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x117e8bb) (.leaf 0x45222410f8854))
      (.leaf 0x71a70137f5)) (.fork (.leaf 0x44852f295b) (.leaf 0xd1f68d17bc9ae))) (.fork (.fork
      (.leaf 0x115b) (.leaf 0xcd45de2a910e875c)) (.fork (.leaf 0x5315c6eddb)
      (.leaf 0x3471a1e71a38c9c14bda5ec29553568b5457222505881b3d39e70efc77c)))) (.fork (.fork (.fork
      (.leaf 0x829414209d04c) (.leaf 0x9a84cf256128891f)) (.fork (.leaf 0x3b9573ab75)
      (.leaf 0xbb2))) (.fork (.fork (.leaf 0x2bad176807) (.leaf 0x71815ac9be)) (.fork
      (.leaf 0x530e2f7121) (.leaf 0x8babd0dc52e026f2a2d4f4e775))))) (.fork (.fork (.fork (.fork
      (.leaf 0x65d32e196ccb4) (.leaf 0x2b2547a8994069774879)) (.fork (.leaf 0x379d53ea59)
      (.leaf 0x6036def6e8aefc5fe0c8e36))) (.fork (.fork (.leaf 0x44d4eba72b) (.leaf 0x1491)) (.fork
      (.leaf 0x5fade56f0d) (.leaf 0x22f71688aeb87180295b)))) (.fork (.fork (.fork (.leaf 0x298b4c3)
      (.leaf 0x8334171932a6c)) (.fork (.leaf 0x491d99ecb1) (.leaf 0xb7b5bb1780aa8))) (.fork (.fork
      (.leaf 0x296a8af) (.leaf 0x38b1c54e28)) (.fork (.leaf 0x5f9670f371)
      (.leaf 0x1e0ccb6542a9552d895b))))))

/-- A part of `db63c3`. -/
def db63c3_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10a284d) (.leaf 0x3889c40e1e))
      (.leaf 0x648ede76c1)) (.fork (.leaf 0x3b952da945) (.leaf 0x124291c4431fe884b))) (.fork (.fork
      (.leaf 0x38c3c5f) (.leaf 0x25292809364962488ff6)) (.fork (.leaf 0x4935bdadc5)
      (.leaf 0x687a2f717588c4439c64e0a70132dd38489444821f90b68293d39e70ef877b)))) (.fork (.fork
      (.fork (.leaf 0x1e8af3f) (.leaf 0x2fd56d282138499f49b9)) (.fork (.leaf 0x5b7d5aeaa5)
      (.leaf 0x343d923bf756fa71d04379722e8f307833ae1d40e546d9))) (.fork (.fork (.leaf 0x649cf4e775)
      (.leaf 0x70e32096d6822)) (.fork (.leaf 0x497629310f)
      (.leaf 0x14c371a38a9802adb4bc257905079c))))) (.fork (.fork (.fork (.fork (.leaf 0x1782bbd)
      (.leaf 0x7523a41ca8e406d9)) (.fork (.leaf 0x68bd38e9a9) (.leaf 0xc8ddbaed816bc))) (.fork
      (.fork (.leaf 0x1de674d) (.leaf 0x2fbef13)) (.fork (.leaf 0x52ede8aef3)
      (.leaf 0xd1fa67d16a7a7)))) (.fork (.fork (.fork (.leaf 0x26fb37b) (.leaf 0x2fe4bc9)) (.fork
      (.leaf 0x760d806bf9) (.leaf 0x24aecad))) (.fork (.fork (.leaf 0x4a1516a84b)
      (.leaf 0x104c82132594cc71e)) (.fork (.leaf 0x647651b265) (.leaf 0x17f3)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x135a9ab) (.leaf 0xbd9)) (.leaf 0x5452a014b06ed)) (.fork
      (.leaf 0x4ddd33e96d) (.leaf 0x16de70f34193809be))) (.fork (.fork (.leaf 0x1fecdc66d9)
      (.leaf 0x134295b)) (.fork (.leaf 0x6465c52e01) (.leaf 0x4c125e12b4928)))) (.fork (.fork
      (.fork (.leaf 0x22a5150) (.leaf 0x17e6bee4509e24aad)) (.fork (.leaf 0x4dad796b9f)
      (.leaf 0x180e71b385137e825))) (.fork (.fork (.leaf 0x381511a829) (.leaf 0x105a8232b6d5a2a6d))
      (.fork (.leaf 0x60362fb141) (.leaf 0x1c62a5c38d9c44e0d7013775b7ea55))))) (.fork (.fork (.fork
      (.fork (.leaf 0x1bcede5) (.leaf 0x15dca6245f20c88b9)) (.fork (.leaf 0x410d596a67)
      (.leaf 0xc0745f20cce36))) (.fork (.fork (.leaf 0x26fa773) (.leaf 0x9cf3cf97ec79d)) (.fork
      (.leaf 0x4a160baff3) (.leaf 0x89bb41537e81a)))) (.fork (.fork (.fork (.leaf 0x2deb6f1)
      (.leaf 0x1a38d1733c57b09a8)) (.fork (.leaf 0x52359cecc1) (.leaf 0xd1864622e0f40))) (.fork
      (.fork (.leaf 0x603d17e883) (.leaf 0xb625b0ad816bc)) (.fork (.leaf 0x5b0e92b47f)
      (.leaf 0x832))))))

/-- A part of `db63c3`. -/
def db63c3_121 : Bank ℕ :=
  .fork db63c3_119 db63c3_120

/-- A part of `db63c3`. -/
def db63c3_122 : Bank ℕ :=
  .fork db63c3_118 db63c3_121

/-- A part of `db63c3`. -/
def db63c3_123 : Bank ℕ :=
  .fork db63c3_115 db63c3_122

/-- A part of `db63c3`. -/
def db63c3_124 : Bank ℕ :=
  .fork db63c3_108 db63c3_123

/-- A part of `db63c3`. -/
def db63c3_125 : Bank ℕ :=
  .fork db63c3_93 db63c3_124

/-- A part of `db63c3`. -/
def db63c3_126 : Bank ℕ :=
  .fork db63c3_62 db63c3_125

/-- The clauses of the refutation of the board 63c3. -/
def db63c3 : Bank ℕ :=
  db63c3_126

end RACatalog.S4N0.RA2997
