/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_81 of $2997_{3013}$

The board of the chart 81 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db8_81.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_81. -/
def board8_81 : Board :=
  ⟨30,
    (words [0x842108410842101, 0xc6318c6318c631a1, 0xad6110820a0c6318, 0x7bdef7bdeb5ad6b5,
        0x10448f7bdef7bdef, 0xef7ad6b5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdeb5, 0xb584111088f7bdef, 0xef7bdef7ad6b5ad6, 0x84123def7bdef7bd,
        0xbdeb5ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x420c6306d6b5ad0f, 0x6f7bc8b18d6420c6,
        0x26b5ad6b43def18c, 0x8d6420d6320c8318, 0x5ad0f78de31bde47, 0x35908418c131ad6b,
        0x631bde423de318d6, 0xc6098c6b5ad6b40c, 0xbdef7908b22c8418, 0x22d6b5ad031bdef7,
        0xb58c631906304c64, 0x6b40c6f7908f78c6, 0xc631826320c8b5ad, 0xbc8f78c6f1ac8458,
        0x18c841ad6b5ad0f7, 0x318de458c6458c13, 0x6b5ad6b43de47bde, 0xc6b1ac6098c8420c,
        0xbc6423de318c6f78, 0x4d631916b23def7, 0xf7bdef7bc631bc63, 0x6b18c8f7bdef1bde,
        0xdef18def7826b20c, 0xbdef7bc6f78def7b, 0x18c1f18c6b191645, 0xf1bdef7bdef78de3,
        0xeb1906b1906f7bde, 0xc6f7bde37bc609bd, 0x906b1bdef7bc6f7b, 0x7bde304c6f18d645,
        0xf7bdef1bdef1bdef, 0x6f18c6322d6418d6, 0xc6f78def7bdef782, 0xbde31bdef23def7b,
        0xfffffffe1f7bde31, 0xf791ef7bdef1bfff, 0xf0ffde31bdef1bc6, 0xdef7bc6fffffffff,
        0xbdef78c637bc8f7b, 0x1bfffffff307fff7, 0x318def23def7bdef, 0xfffc26fffdef7bde,
        0xde31bdef7bc6ffff, 0xffff7bdef78def23, 0x7bdef1bffffcc1ff, 0xf7bde37bc8f78c6f,
        0x6fffff09bfffffde, 0xde47bc6f1bdef7bc, 0x7ffffffff18def7b, 0x18def7bdef1bfff8,
        0xffcdef78def23def, 0xef7bc6ffc3ffffff, 0xdef791ef18c6f7bd, 0x8c1fffffffffff7b,
        0x7bc631bdef7bdef1, 0xffffffffdef7bde4, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x4330000000000, 0x0, 0x4000000000000000, 0x231, 0x0, 0x300e00000, 0x0, 0xd600000000000,
        0x0, 0x3000000000000000, 0xc008, 0x0, 0x4060140000, 0x0, 0x2022060000000000, 0x0, 0x0,
        0x300007])⟩

/-- A part of `db8_81`. -/
def db8_81_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12008e)
      (.leaf 0x2e21255894bff18f4c7851023d0f900c0)) (.leaf 0x27913789b7361d4087ac)) (.fork (.fork
      (.leaf 0x3b6d906c33) (.leaf 0x2c3f5e3a5144a6200ec76d731918a2c33))
      (.leaf 0xb8cdc3a4a9128809b6f9b78d886bfb5d18f07c8))) (.fork (.fork (.fork (.leaf 0x58842120b9)
      (.leaf
      (words [0x8b844320701820b6, 0x906c716372e616ac, 0xfc9fbef1a76f3b19, 0xbc44ca25311b88b3,
      0x8c9c54db254b25e8, 0xf574caf1d4029473, 0x61f30])))
      (.leaf 0x61e2e994f3a52c5c2202d7f623a860f807b53ae82dc15e091)) (.fork (.fork
      (.leaf 0x7e2e54f29d) (.leaf 0x2eab37692a31e14429f8)) (.leaf 0x93c476229510e751)))) (.fork
      (.fork (.fork (.fork (.leaf 0x221b10b)
      (.leaf 0x30f14b09e44e32495170899c47a2010087febfcd9829c647a830416e0ad))
      (.leaf 0x92fc4ce206daf)) (.fork (.fork (.leaf 0x310aee1)
      (.leaf 0xa79528a71d38c88035c988e0a2)) (.leaf 0x2218eb4750))) (.fork (.fork (.fork
      (.leaf 0x2be28f1) (.leaf 0xaf857b2bb14ae9c0cdde4a924a88f4401fb6c5b)) (.leaf
      (words [0xd505b829413608f, 0x4189f04e3a044222, 0x1c18dcc48533a8c1, 0x81bffdf98ea06ba3,
      0xaea52cf1a6dd1708, 0x1878b875886bc94]))) (.fork (.fork (.leaf 0x2e2125689536998f47cf)
      (.leaf 0xb89cdb015808e)) (.leaf 0x4e018f6c5a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x16ceb63) (.leaf 0x894c4041800b6)) (.leaf 0x1f8eba84a81e2e940)) (.fork (.fork
      (.leaf 0x44d5b62d75) (.leaf 0x88fc4058de098)) (.leaf 0x3366c8d629b0cd6549c9))) (.fork (.fork
      (.fork (.leaf 0x53cd01e7b5) (.leaf 0x4dde27b133894bacd8b60b6)) (.leaf
      (words [0xec9623283cf6a78f, 0x22d1147f9bf85f94, 0xdb64af23a894c47a, 0xf153ce94b3d69c04,
      0x5d32e315eca]))) (.fork (.fork (.leaf 0x6696c435ef) (.leaf 0xbaac95142c0b6))
      (.leaf 0x36b96b2901)))) (.fork (.fork (.fork (.fork (.leaf 0x2bcf5e5)
      (.leaf 0x15d9a56492a28513e899c4a623d1007ed3f55f94d69628a7e418008e))
      (.leaf 0x2bc75d9894bfcdfa8d68)) (.fork (.fork (.leaf 0x578e26711f) (.leaf
      (words [0xc4761928d94680b7, 0x2e111f885bb698ca, 0xf2278d24d92348f6, 0x8c5c3a9814b3a514,
      0x3089842b]))) (.leaf 0x88bc42814608e))) (.fork (.fork (.fork (.leaf 0x53f54e2a0d)
      (.leaf 0x9bbc4a58dec51)) (.leaf 0x33454f29e33c5997c93e)) (.fork (.fork
      (.leaf 0xa2250c28113e09bd) (.leaf 0x113f)) (.leaf 0x530146ea0c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x23c11d88ea) (.leaf 0x53c94187b4)) (.leaf 0x33398fcc35)) (.fork
      (.fork (.leaf 0x53f5992c65) (.leaf 0x117165f032c13208e))
      (.leaf 0x294724a921447a22cff37f7272416e0af))) (.fork (.fork (.fork (.leaf 0x2e55022767)
      (.leaf 0x19b2cd749ba4d4a35)) (.leaf 0xaecc4ae242fcd)) (.fork (.fork (.leaf 0x576695b4a3)
      (.leaf 0xaf74dddd90c70)) (.leaf 0x57624a924d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x254329f) (.leaf 0x15d892a44a62010087fe31194407c93df0328180099))
      (.leaf 0xaedc935442a19)) (.fork (.fork (.leaf 0x58ae09eff5)
      (.leaf 0x2bb34a29ca4db64a8c5a4e3830416c0a2)) (.leaf 0x4dd942ca05))) (.fork (.fork (.fork
      (.leaf 0x2016a31) (.leaf 0x4f4272b37792ac91a2feff366431c142ea044e3a3b0f927bf088830016e08f))
      (.leaf 0xa60ce5e6deeb5)) (.fork (.fork (.leaf 0x22791148853a7988c8c9)
      (.leaf 0xa57494249d24a880bfcdfaca2150ba03cf580b7)) (.leaf 0x61fd288905))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1bf6df7) (.leaf 0x14a2638a71c20e0b6)) (.leaf 0x103c7ce)) (.fork
      (.fork (.leaf 0x3fadd7ee97) (.leaf 0x1750aecd289fe6ec86322cf81800b7))
      (.leaf 0x576a71524791b44a62289c7464030c14608f))) (.fork (.fork (.fork (.leaf 0x35cd1868a5)
      (.leaf 0x5d3abc93d092ac5e225311a88c4459b4cc71623acfc1800b6))
      (.leaf 0x15d8a564f4247112988f4452206da4623a861418a043e404442120ad)) (.fork (.fork
      (.leaf 0x32813008e) (.leaf 0x138092ac405facc5a)) (.leaf 0x4a6e4dedbd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x443414a091) (.leaf 0x491a23300d)) (.leaf 0x5295d927c1)) (.fork (.fork
      (.leaf 0x4e564d3237) (.leaf 0x14a29b6c4f221408f)) (.leaf 0x2bf1148890))) (.fork (.fork (.fork
      (.leaf 0x20a2ba3) (.leaf 0x57624a917a894bac9d3ec46)) (.leaf
      (words [0x7bf06a8304146091, 0xb70dab6bfb1713e0, 0x481fc0ec875a36f1, 0xb7c9a2281135894c,
      0x4ab8c529272f3789, 0xc3c61db0857]))) (.fork (.leaf 0x174e9e545ca08cb93)
      (.leaf 0x4db1d64c5a))))))

/-- A part of `db8_81`. -/
def db8_81_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf627ab) (.leaf 0x1877516041c16c0ac))
      (.leaf 0x3340dbd)) (.fork (.fork (.leaf 0x495d8f6c53) (.leaf
      (words [0x80e3c6044020c0a2, 0x4049444752079038, 0x91a2f4f1a538a811, 0xf757b27a129c928c,
      0x2eab74ca]))) (.leaf 0x309526b8a14465b7cdbc))) (.fork (.fork (.fork (.leaf 0x2224eba753)
      (.leaf 0xaf1528e536cc04fa02d813208e)) (.leaf 0xaedd28e202c4750c9efc16e0a5)) (.fork (.fork
      (.leaf 0x5d5e7a7383) (.leaf 0x17559e94dddd98da5510a7e016c0ad))
      (.leaf 0x8083b91b70c8c5b028d0fb80d4)))) (.fork (.fork (.fork (.fork (.leaf 0x91e48ea471236)
      (.leaf 0x2bc54a2921c479fe6ec850ba3b020e0b7)) (.leaf 0x92ac404186099)) (.fork (.fork
      (.leaf 0x4a7e08efdb) (.leaf 0x22009f1)) (.leaf 0x7643acdd40e95))) (.fork (.fork (.fork
      (.leaf 0x2d6545a9bf) (.leaf 0x3f1562aa7f52b26ef2558b845ba252c7a538a99941a93e4649d681800ac))
      (.leaf
      (words [0x7c805b829413608f, 0x460a2a50c283d022, 0xffdb48c70637299d, 0xb6c95648d170899b,
      0x4eb10d2ce95d3c69, 0x30f17]))) (.fork (.fork (.leaf 0xa34506280938c887)
      (.leaf 0xb0f57626d8d68)) (.leaf 0x7e3e7aad8c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x198acc3) (.leaf 0x125f899bf69f94d7d)) (.leaf 0x3fb967c0af)) (.fork (.fork
      (.leaf 0x2c5adfb) (.leaf 0xa514e3220101376e323588c90448123b41a80b7)) (.leaf
      (words [0x7bf084830c16e08f, 0xb10c67595280938e, 0x4a623d1037f9bfb9, 0xbbcdb648f23889f4,
      0xba752f27913919])))) (.fork (.fork (.fork (.leaf 0x66c503a7e3)
      (.leaf 0x26ef133894b6b919a0b6)) (.leaf 0x2c515dba56c955ff8dba6dc36adb48c7e63c2880f6a0c3))
      (.fork (.fork (.leaf 0x61feeab715) (.leaf 0x1755b0f4db18b67be)) (.leaf 0x4e01ff8fde))))
      (.fork (.fork (.fork (.fork (.leaf 0x2e9f74d) (.leaf 0x30f9878af4579296edae))
      (.leaf 0x1f8acd64f424ab24e7fa33218e0a1850227ed3e08f7476207cf800b7)) (.fork (.fork
      (.leaf 0x66862df13f) (.leaf 0x15d9a514f226dafde74f316942e9ee4e382d814408f))
      (.leaf 0x4429fbcfca))) (.fork (.fork (.fork (.leaf 0x30a55faaf3) (.leaf 0x9bbc4a5b18d69))
      (.leaf 0x30894b69c64e29db4a2e516282538e905)) (.fork (.fork (.leaf 0x295d4a49b74459fd4b39)
      (.leaf 0x117d)) (.leaf 0xa51ce4226512988f9efc18208e)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1432a17) (.leaf 0x894c40418008f)) (.leaf 0x14fea574909d7ea0e)) (.fork (.fork
      (.leaf 0x7e1d99ecc1) (.leaf 0x4dde2020b7))
      (.leaf 0x2e215d89c14dde495238895447a200fff7ea31d1654a214f8272416e0a5))) (.fork (.fork (.fork
      (.leaf 0x411502278f) (.leaf 0x294536c923450227d129880bfc9fbed886b9311c1820b6))
      (.leaf 0x61e2bb74c1a51cdbe2e1118880bf7d906c67624acfd4cea0f4089efc15e0a3)) (.fork (.fork
      (.leaf 0x66be9ff4c3) (.leaf 0x142e7bf)) (.leaf 0x2d8cfbe764)))) (.fork (.fork (.fork (.fork
      (.leaf 0x294b4a3) (.leaf
      (words [0xa20506a7b91d80b7, 0xfe6fda6c6b1914e0, 0xa6a47b2388bd442d, 0xf579e7913c694e4,
      0xc4061faeab628b]))) (.leaf 0x4dbdd7ec67)) (.fork (.fork (.leaf 0x4a962f3101)
      (.leaf 0x53ca944c5b)) (.leaf 0x4f2501c7ad))) (.fork (.fork (.fork (.leaf 0x497d4569f9)
      (.leaf 0x29453959bbcdb646f1007ef28093f20a2)) (.leaf
      (words [0x9f43e79ea8182091, 0xae8d6a647b125852, 0x4d62531207523699, 0xcbce3271536f8bd4,
      0x18a60d2e696d4a39, 0x1876ba75d2ae357]))) (.fork (.fork (.leaf 0x308d4b89c63b71908905)
      (.leaf 0x124691e445a0a6fdb)) (.leaf 0x37dd996c28))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3fb9fd4fe8) (.leaf 0x6202e2126f92a44ce252fda6d3319167e94446684401820a3))
      (.leaf 0x2e61728b92)) (.fork (.fork (.leaf 0x4e5ddceeb5) (.leaf 0xaecb1bcf6a7ab))
      (.leaf 0x510a85d4089f0))) (.fork (.fork (.fork (.leaf 0x44851da8c5) (.leaf
      (words [0x8c245ca21cf540a2, 0x8b4b3f50127b9198, 0xb79d7adae64131b9, 0x99c4a623d0097ef3,
      0x8c9b6c97e48d1748, 0x99710b8752ce71d3, 0x1882c3c5d3ae]))) (.leaf 0x440d8929f1)) (.fork
      (.fork (.leaf 0x271523688536198b47ab) (.leaf 0x13819b64955fac0b6)) (.leaf 0x4e341940a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x4dbc15e0a5) (.leaf
      (words [0xc5b6239e3420e0ca, 0xfbeec67593a79b48, 0x42a20104c8093ff1, 0xbbcdb24ab24a899c,
      0x1aaf74f427153809, 0x17]))) (.leaf
      (words [0x7bf3db841c1960a3, 0xfbeda662430a54ce, 0x8da2e116e88a4429, 0x574e3270336d9264,
      0xc3c5886bb54f3a]))) (.fork (.fork (.leaf 0x58a654b24b)
      (.leaf 0x2c3d37692a48f24711717f9bf79fa8a21502a71c14408e)) (.leaf 0x3fa1d78c6459c2830f680ac)))
      (.fork (.fork (.fork (.leaf 0x620573ab57) (.leaf 0x2bb14a29b6c4a6200ee57643a958c8c5b))
      (.leaf 0xa60ce5e6daebd)) (.fork (.leaf 0x2e6167caff) (.leaf 0x1878a79c5c2202a67))))))

/-- A part of `db8_81`. -/
def db8_81_2 : Bank ℕ :=
  .fork db8_81_0 db8_81_1

/-- A part of `db8_81`. -/
def db8_81_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x210106) (.leaf 0xb98533a038ec875a))
      (.leaf 0xba852c9b4e7ce)) (.fork (.fork (.leaf 0x44858e2c49) (.leaf 0x2253101))
      (.leaf 0x588695d38288cbfd1fc0c5b5019eb016e0a3))) (.fork (.fork (.fork (.leaf 0x61e42120cd)
      (.leaf 0x528e7993779b64401b1aa16506030416c0ad)) (.leaf 0x61e29e717088135f1890a68)) (.fork
      (.fork (.leaf 0x576e707379) (.leaf
      (words [0x8cd461044016c08e, 0xae6a70510a7c11e8, 0x919d98dfa6fc35f1, 0x885c3a6ed25e926c,
      0x187eb]))) (.leaf 0x49ae27f100)))) (.fork (.fork (.fork (.fork (.leaf 0x228313d)
      (.leaf 0x88f31bd88c9f1)) (.leaf 0x47a23a91848b8)) (.fork (.fork (.leaf 0x44adffefcd)
      (.leaf 0x53ca94517888fc4011840ca)) (.leaf 0x493542c9f8))) (.fork (.fork (.fork
      (.leaf 0x61fd28e905) (.leaf 0xa60d2c2729377894bfbd3f00c0)) (.leaf
      (words [0x76505b829413608f, 0x64cb064089eb0f1e, 0x2f98dcc6759c2cad, 0x6e3af5d40e956c43,
      0x29881c021f98f1d7, 0xdd25092145c22671, 0xb297b3c69c74dde6, 0x61e2e9d74cb89d7]))) (.fork
      (.fork (.leaf 0x187694d45b997c811) (.leaf 0x53026d808e)) (.leaf 0x5c6e026ffc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31d18e0c6e)
      (.leaf 0x9c0495246d12988f4139ff8fcb63db16d8a29c7466a314180099))
      (.leaf 0x3f31d40d7462427c118808f)) (.fork (.fork (.leaf 0x4e0db4ed89)
      (.leaf 0x272adab637b19138e0a2)) (.leaf 0x14b09c54e064ab24789fc4a41800b7))) (.fork (.fork
      (.fork (.leaf 0x5d350227cb) (.leaf
      (words [0xc295ac030014608f, 0xb10d72646316d88e, 0x4a62291007f93acd, 0xf8d76695d13e89e4,
      0xa]))) (.leaf 0xaedd29626712162382b414a091)) (.fork (.fork (.leaf 0x6126e3b713)
      (.leaf 0xba5d87abb27c9)) (.leaf 0x58ad4e0a16)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb8a5c4ae2170e) (.leaf
      (words [0xd506502dc14408f, 0x454a0450122e0f7e, 0xfcdb5ed6862d28b1, 0xc84e326ef246829b,
      0x15e49]))) (.leaf 0x6c4b16d866c29)) (.fork (.fork (.leaf 0x610e27f133)
      (.leaf 0xba75d32e1d61f9c5493247116e8993f2dd40da465f31d13e07cf)) (.leaf 0x1710af24e32267008)))
      (.fork (.fork (.fork (.leaf 0x5d354d2a23)
      (.leaf 0x5c42e1d61fa59d2b29453c89bbcdb253924b91c48d9fb6d8d))
      (.leaf 0x2e214c1a57529272f36f8b744f226b1297633120fc07ad06002e414608f)) (.fork (.fork
      (.leaf 0x36a9b18aff) (.leaf 0x1fb4b2b)) (.leaf 0xa79528816e0ac)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x137e9bd) (.leaf 0x88f27b820e0ad))
      (.leaf 0x22f11288803a853dc8c2)) (.fork (.fork (.leaf 0x5d35982c7b)
      (.leaf 0x15d9926c4058de9ee)) (.leaf
      (words [0xa0d5012718186099, 0x22cfd463731918b8, 0xdda54124791b44a6, 0x1452ba71d38a9c0c,
      0x162cb])))) (.fork (.fork (.fork (.leaf 0x3b24f82785) (.leaf 0x665a7e538e8cd))
      (.leaf 0x61e2bb54f38b84409892a67)) (.fork (.fork (.leaf 0x5d369eb4af) (.leaf 0x1ff8fca))
      (.leaf 0x52bdff8feb)))) (.fork (.fork (.fork (.fork (.leaf 0x272d394)
      (.leaf 0x161eaecd3fa95d140894c459fe6c6f51028593f29c647a9efc14608e))
      (.leaf 0x112b7ffbf2d1ee8c8)) (.fork (.fork (.leaf 0x7e1e0a7043)
      (.leaf 0x29e54a27e5baf538e80e)) (.leaf 0x52e5904c64))) (.fork (.fork (.fork
      (.leaf 0x44d545a9f1) (.leaf 0x9c0c5ee215100632b16d8a0a71)) (.leaf 0x308926889e36e19187e0))
      (.fork (.fork (.leaf 0xaf93b318e88f1) (.leaf 0x5c42e1d4b3a57493e48cfdb))
      (.leaf 0x5d36e32dbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1dc2edd)
      (.leaf 0xc40c9522651297ed2cac1820a3)) (.leaf 0xa5952c1b4a7ce)) (.fork (.fork
      (.leaf 0x44f5dcae9f) (.leaf 0x161ea5131bd8c8c5b))
      (.leaf 0x52967013779b7c95249924791b448222d1037f52ca9392099))) (.fork (.fork (.fork
      (.leaf 0x3f5519a8b9) (.leaf 0x9bbc4a54400b6)) (.leaf 0xc3c576e9e7170881a99c15a0a5)) (.fork
      (.fork (.leaf 0x2d71654765)
      (.leaf 0x5d3abb125e92ac4ca23eff27ebbb19d2ad6962db14142c9f84e3830416c098))
      (.leaf 0x3f29ae4d68)))) (.fork (.fork (.fork (.fork (.leaf 0x48e414a09b)
      (.leaf 0xc405d52e235e49c04401fb4fcb4f8231018008f)) (.leaf 0x2946ff57e582bc14a091)) (.fork
      (.fork (.leaf 0x530e4d7243) (.leaf 0x5d52945254)) (.leaf 0x8033b69b5cc825ab28a91fc0ca)))
      (.fork (.fork (.fork (.leaf 0x27aaba3) (.leaf
      (words [0x8ea3d802b0146099, 0x8c8b5951527e11fc, 0x47e22d00c7efbb79, 0xbb4a964bd24c9254,
      0xd8a7ed2ba9473909, 0x2c3d5]))) (.leaf 0xa614dbe2520d5)) (.fork (.leaf 0x162e9eb45fa0a4b9f)
      (.leaf 0xd8c5caa03ceca751))))))

/-- A part of `db8_81`. -/
def db8_81_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x103e819) (.leaf 0x1129880b621ae6d69))
      (.leaf 0x81a3e51e0ceb8752)) (.fork (.fork (.leaf 0x4e3590ac5d)
      (.leaf 0x2be35eea5ccdda4dd26a928c4ca200ee577083541940b7)) (.leaf 0xc3e4a822e8cc4))) (.fork
      (.fork (.fork (.leaf 0x2834f6a75b) (.leaf 0x2947377894830416c099))
      (.leaf 0x30f14f38b84409890a68)) (.fork (.fork (.leaf 0x61fe7a338d) (.leaf 0x2bb34ad))
      (.leaf 0x2814f5a75a)))) (.fork (.fork (.fork (.fork (.leaf 0x24ad254)
      (.leaf 0x5c3abc537792a45ea25311e880c019f94d73623288542e0b7)) (.leaf 0xa5952c1b4e7ce)) (.fork
      (.fork (.leaf 0x5295feafeb) (.leaf 0x92abff5fae8f5)) (.leaf 0x5d510367cb))) (.fork (.fork
      (.fork (.leaf 0x31c54329c9) (.leaf 0x13d39ca4dde4ab129764333d0340c0))
      (.leaf 0x5ac2c995fcaf4)) (.fork (.fork (.leaf 0xdba6c435818548a7)
      (.leaf 0x1503a584f2278d2a191c48da2311164fa23d117008e)) (.leaf 0x404cfbe78c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1b1ad87) (.leaf
      (words [0x8a40658304146098, 0x4089c748023d519a, 0xb19b10d72641acfd, 0x94c405fb4ee17643,
      0x4691d45f62811338, 0x593d692f49524a32, 0xba7dc42c]))) (.leaf 0x2090f1c6622e61280107)) (.fork
      (.fork (.leaf 0x61fdbf6db1) (.leaf 0x117d5ce2071030764))
      (.leaf 0xa5852ba71524789f44a6202fda4e382dc146099))) (.fork (.fork (.fork (.leaf 0x29a527a889)
      (.leaf 0x9bbc95226712962da88542c0b6)) (.leaf 0xa7ea88503c81c3da9d741860ad)) (.fork (.fork
      (.leaf 0x668f0ef845) (.leaf 0x2eab4ae)) (.leaf 0x66031c18ca9c7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x310b881) (.leaf
      (words [0x8c53df9ea816e0a2, 0x8e0c64623a8d142e, 0x50a214ff37723af5, 0xe8ce2a70336d91b4,
      0x308d4a29]))) (.leaf 0x187ac3a587e79b38e9c64dde48d23d88f31b82120b7)) (.fork (.fork
      (.leaf 0x7e262f316f) (.leaf 0x161faec53f29594a294e49564989f9)) (.leaf 0x44a18f6c46))) (.fork
      (.fork (.fork (.leaf 0x3585612aff) (.leaf 0xaec528a2f51297643a7d88ca20))
      (.leaf 0x17119b7c4f226b129759b5ad8c8c5c08383541720af)) (.fork (.fork
      (.leaf 0x2e1d5e29c544ca00cb5d) (.leaf 0x9c7))
      (.leaf 0x4dda6d911f88b44018b6c514e39ea814608e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14e6a71) (.leaf 0x5d2a94738a9c0493a481129880c019fe4d7259f271c1820b6))
      (.leaf 0x1886b8a3b6d460904)) (.fork (.fork (.leaf 0x3f7db0ed69)
      (.leaf 0x30f1876a7f52b270137692ac40597cc6462da99d4187b408383501960a3)) (.leaf 0x4e5e6de0d5)))
      (.fork (.fork (.fork (.leaf 0x4e04f927ab) (.leaf
      (words [0xc51595841c16c099, 0x90fd678d37e1b5c, 0x8e246d17488fc402, 0xc04a86539254925c,
      0xaea56528a7913c69, 0x1d5e2aec52f696d4, 0x66bae]))) (.leaf 0x1878aedd3ce2e1101624a99c15e0a3))
      (.fork (.fork (.leaf 0x6126be35e9) (.leaf 0x15d99bbcdb2216ff250b27b91d40b6))
      (.leaf 0x3fc9d92e94)))) (.fork (.fork (.fork (.fork (.leaf 0x29874c1)
      (.leaf 0x620aeab62a9c04dde46d13288f4401fb4fcb623a7e52888cc)) (.leaf 0x894830c136091)) (.fork
      (.fork (.leaf 0x528e23f115) (.leaf 0x5766496a17)) (.leaf 0x9c0447c1820b7))) (.fork (.fork
      (.fork (.leaf 0x4e45462a09) (.leaf 0x1377894c401afa0d5)) (.leaf 0x1268921c8d941e9c7)) (.fork
      (.fork (.leaf 0x19aca7e4f41990947) (.leaf 0x44054400a3)) (.leaf 0x4a7527a8cc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x202f015) (.leaf 0x162a92a48da2f51297ed23341820a3))
      (.leaf 0x4025b62901)) (.fork (.fork (.leaf 0x5885e32ec9)
      (.leaf 0x5d3abd92a494f36b9af8c6f4dea330fb80b7)) (.leaf 0x579545aa16))) (.fork (.fork (.fork
      (.leaf 0x4a6d2768cd) (.leaf
      (words [0x8b9443044420c0c0, 0x998cc84fc27b91d8, 0x956265129829ba81, 0xe8cdde6db2a492fc,
      0x2c5b4b39]))) (.leaf 0x5c6e4d12558a144f2256fff7e5a8d01aa0c3)) (.fork (.fork
      (.leaf 0xa5e491a2347b7) (.leaf 0x578a72138a9bb4db1fbec83632a8dd4589c7))
      (.leaf 0x1f96ea06b9b11d3e08c4)))) (.fork (.fork (.fork (.fork (.leaf 0x52bc1860af)
      (.leaf 0x15f2a51ce2a6ef26892a44ca2530066d7b195442a173d5030416c098))
      (.leaf 0x1713b144f527a12558bc35f18a09f93e41d6c22209b)) (.fork (.fork (.leaf 0x61fe54f25f)
      (.leaf 0x5d566ed25462328853e2098)) (.leaf 0x61fd99ec82))) (.fork (.fork (.fork
      (.leaf 0x361d8b6c29) (.leaf 0x2945246894b1b988e106)) (.leaf 0x3b9db76c8f)) (.fork
      (.leaf 0x10427f93fa1ad678c) (.leaf 0xaf157629453778993a55ae4c4750b9efc14408e))))))

/-- A part of `db8_81`. -/
def db8_81_5 : Bank ℕ :=
  .fork db8_81_3 db8_81_4

/-- A part of `db8_81`. -/
def db8_81_6 : Bank ℕ :=
  .fork db8_81_2 db8_81_5

/-- A part of `db8_81`. -/
def db8_81_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x11287fe3f2d1e88c8))
      (.leaf 0x9e636354107b0)) (.fork (.fork (.leaf 0x20a6ccd) (.leaf 0x13949b6bfadfbec65))
      (.leaf 0x27229f4))) (.fork (.fork (.fork (.leaf 0x5d342120c3)
      (.leaf 0x19b38bd45e22870526fd3338fc6110)) (.leaf 0xaedbfd414a091)) (.fork (.fork
      (.leaf 0x52e671b36f) (.leaf 0x335d62e9b6c94248d1188293f6d994b3f4a2844014608e))
      (.leaf 0x76e3a81abec33)))) (.fork (.fork (.fork (.fork (.leaf 0x224111e)
      (.leaf 0xa51cddc16e0a2)) (.leaf 0x47b23b11888ba)) (.fork (.fork (.leaf 0x440dfaefcd)
      (.leaf 0x29e54a29c74e32200c47)) (.leaf 0x7fe3f5d1ea8b8))) (.fork (.fork (.fork
      (.leaf 0x5d5d28e8f7) (.leaf 0x29833cc9ca4dde2529f83e484441960c0)) (.leaf
      (words [0xb2b50c2044f800b7, 0xfe8fcb6d3b2f98e0, 0x93a47b170881bffd, 0x3c58a2bb73c69284,
      0xc]))) (.fork (.fork (.leaf 0x184a9374509b7c7df) (.leaf 0x4db1ae608e))
      (.leaf 0x4e35904c5a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1890c46)
      (.leaf 0xa58ce2a49d24292044ce253101806acf815a0a3)) (.leaf 0x4e326f110c75a)) (.fork (.fork
      (.leaf 0x495db4ed7f) (.leaf 0x223c08e))
      (.leaf 0xb8858b2c515db92b48e22f112a7fe3691b18c783e41ec01860a5))) (.fork (.fork (.fork
      (.leaf 0x58850227c1) (.leaf 0x57c5b74db8))
      (.leaf 0x61e2bb73ca9b6c92a2e1102624a99d41e8113e0042416e0ad)) (.fork (.fork
      (.leaf 0x66cec5f5f3) (.leaf 0x2e955d8a5636914407c8)) (.leaf 0x14a39bb3b1dd640ad)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2c4361f) (.leaf 0x894bff1faefca)) (.leaf 0xaedcdddffe0a3))
      (.fork (.fork (.leaf 0x5c3e267129) (.leaf
      (words [0xc5a6281f28f1a0a2, 0xfd0ee576435c997c, 0x5ba26511f8854405, 0x79d30295d36d91b4,
      0x2e9970fa]))) (.leaf 0x490c158098))) (.fork (.fork (.fork (.leaf 0x58854d2a19)
      (.leaf 0x1377894ba558a20ad)) (.leaf
      (words [0xc5150483341720a3, 0x235118886c401d7a, 0xe5e6df261899c4a6, 0x215c42bb54c1a524,
      0xc]))) (.fork (.fork (.leaf 0xc78637316988caf5) (.leaf 0x116f)) (.leaf 0x5301dc8ebc))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x120a901)
      (.leaf 0x52c271938a923c4fa25310a7f7a80938e0c1)) (.leaf 0x104e7ff3f59d2a8ba)) (.fork (.fork
      (.leaf 0x58a5992c6f) (.leaf 0x92aa8813f28cd)) (.leaf 0x19a5aecce3a71524288f319814808f)))
      (.fork (.fork (.fork (.leaf 0x1bf681d) (.leaf 0x14a39bbc4a41820b6))
      (.leaf 0x2e1d25489436918f07c8)) (.fork (.fork (.leaf 0x58a69fb4a3)
      (.leaf 0x2e954f29e345b9fe4a17)) (.leaf 0x610ddc8ee1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2707381) (.leaf 0x5d3abb31298803ff1fb4cca6232880f92110)) (.leaf 0x49554428f5))
      (.fork (.fork (.leaf 0x5d5e09efff) (.leaf 0x2c5d5d9a795289f969c6)) (.leaf 0x4e01b4ed89)))
      (.fork (.fork (.fork (.leaf 0x443540a9f1) (.leaf 0x295b2468bfc4a6231116))
      (.leaf 0x30fb712a7acdbe48d17088f3af9d4ad89660283901e7b13c2035416e0af)) (.fork (.fork
      (.leaf 0x2bd94a29bb3b198dc8eb) (.leaf 0x57669714ae9c0c9464992388bc44ca2171007eda85c1aa0ac))
      (.leaf 0x3b91b76d5e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d6aeb3)
      (.leaf 0x15edaf1cdde6d926888fb1c58507e0)) (.leaf 0x1474a08)) (.fork (.fork
      (.leaf 0x4115e32e97) (.leaf 0xc3bd87e94538c9bb4db626711e7f9ae616b09bd))
      (.leaf 0x2c554ac9e8ce2a701377894c4522151027e6aca8146091))) (.fork (.fork (.fork
      (.leaf 0x37d528a8a5) (.leaf 0x528e6ef12988a316d1d40b6))
      (.leaf 0x1878aedd3ce4ad170881a99c15a0a5)) (.fork (.fork (.leaf 0xa2a4fc27b938c75b)
      (.leaf 0x920b1958a0a0d)) (.leaf 0x53c9e32ebc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44d419a091) (.leaf 0x497dafac51))
      (.leaf 0xc3b529272138a8b84482202fea7e6b1c1890c293df9d6c15e091)) (.fork (.fork
      (.leaf 0x4f4e54f239) (.leaf 0x528a6d808f)) (.leaf 0x3b24f7c782))) (.fork (.fork (.fork
      (.leaf 0x491d67eb2b) (.leaf 0x15d8a7f491a2f5140894c405d4ac8363227e13e00cb))
      (.leaf 0x5c62c5962aa60ce026ef36f7f03620f580d5)) (.fork (.leaf 0x2e996209e445c2088b99)
      (.leaf 0xaec528a26711e62382b414408e))))))

/-- A part of `db8_81`. -/
def db8_81_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf9e7cb) (.leaf
      (words [0xc474811ef8f5a0b6, 0xfe4ec66d731b98c8, 0x93a46f16e899c479, 0xf252ba9594a39bbc,
      0x2e2b710a]))) (.leaf 0x3f1562aa7f37dd4e481a)) (.fork (.fork (.leaf 0x4a9d996c53) (.leaf
      (words [0xc285d127d01aa0ad, 0xdcadbc6d2b16988e, 0x94648d116885c401, 0xe84e5270326e9354,
      0x58bebdd5ec9]))) (.leaf 0xb8c57669794baa564e0249524288f445a228fe8501a72416e0af))) (.fork
      (.fork (.fork (.leaf 0x23dcf96753) (.leaf
      (words [0xa044811f80f9e0a3, 0x906c5b62830a5648, 0xb91db8dbc6c43339, 0x9f44a623700a7efb,
      0x5191d45ea2f11408, 0x834b89e8cdb24d12, 0x4ac5f5f3af7579a9, 0x335d9a4c225c])))
      (.leaf 0x2bb74a29bb442dfe8ec8623a860f800b7)) (.fork (.fork (.leaf 0x61e679338d)
      (.leaf 0x2200ea54f723082220c0)) (.leaf 0x19a8cd36693344dbc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x248f243) (.leaf 0x27a525492345ea2531007ed03281820a2)) (.leaf 0x576dffe7cb)) (.fork
      (.fork (.leaf 0x4e36012fe1) (.leaf 0x14f2a514956214ff26d7b16d88e08f))
      (.leaf 0x8273ff5fac8b9))) (.fork (.fork (.fork (.leaf 0x31253e29c9) (.leaf
      (words [0x7ac3ad028813208f, 0x41a9f94a223a8fc0, 0xf6d8b4b2b510285d, 0x1d48e22f11708803,
      0xae9ca4e066ef23c9, 0x15eeaf653ce9814]))) (.leaf 0x4e06242ff5)) (.fork (.fork
      (.leaf 0x2d9967c891) (.leaf 0x92a3ff5fe47be)) (.leaf 0x1b1893f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1ac2d5f) (.leaf 0x52c648d053)) (.leaf 0x2018ee05ae28c12080cb)) (.fork
      (.fork (.leaf 0x610db7edaf) (.leaf 0x5d518dec64510281110e0d5))
      (.leaf 0xa574de64ab24a92044fa25312188b440dd409c73e51f20186099))) (.fork (.fork (.fork
      (.leaf 0x27e519a887) (.leaf 0x5c7a95d38a92ac4ce252ff276331b98b6c50510a8581800b6))
      (.leaf 0x94e49324849fa)) (.fork (.fork (.leaf 0x66a6ea371f) (.leaf 0x5d56c3e0ad))
      (.leaf 0x4e364bd239)))) (.fork (.fork (.fork (.fork (.leaf 0x30f3877)
      (.leaf 0x1710b174956253008764ba818dc9f047aa2e41800a2)) (.leaf 0x576e70325589ac4a623eff3))
      (.fork (.fork (.leaf 0x66a62eb143) (.leaf 0x2c3f3c888f44522030447feb1e988ea664e3203818208f))
      (.leaf 0x4479fe4fca))) (.fork (.fork (.fork (.leaf 0x32156b2af5) (.leaf 0x9bbc4a5ad0a20))
      (.leaf 0x113c894c47e202eb36b582e415e0a3)) (.fork (.fork (.leaf 0x2e215e49c644d2010b57)
      (.leaf 0xc46)) (.leaf 0xba74939fe6daa638285cf7e0b7)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x51d28e146ca34) (.leaf 0x19ab)) (.leaf 0x58b249cec9)) (.fork (.fork
      (.leaf 0x3b6db5ed5f) (.leaf 0x4dde23ec6f))
      (.leaf 0x15dba584e2a49524791c44fe253103502a718186099))) (.fork (.fork (.fork
      (.leaf 0x22fe81d) (.leaf 0x26ef129880b1181820b6))
      (.leaf 0x1878ba6576e9834a39b7c5c2202fdf641b1254cea0f4089efc15e0a3)) (.fork (.fork
      (.leaf 0x5d36c435db) (.leaf 0xbaace024a8a21)) (.leaf 0x4e3a6f510e75b)))) (.fork (.fork (.fork
      (.fork (.leaf 0xa5e52ea9714b6) (.leaf 0x11297fe3f6988c110)) (.leaf 0x285d41aa03)) (.fork
      (.fork (.leaf 0x4e2e26710b) (.leaf 0x14a29cacdb62e111f646b19138e08f))
      (.leaf 0x129c9264909afa9f9))) (.fork (.fork (.fork (.leaf 0x4db541aa03)
      (.leaf 0x110062d3119442a17)) (.leaf 0xba55c6294736f89e44ce252fe075a31958b87bf06082e4146091))
      (.fork (.fork (.leaf 0x19a89e63c7198893d)
      (.leaf 0x2e954c1a57ce022e8f1a770bb19984c7f6322e89656a0d4e3a33016c0a3))
      (.leaf 0x4a7e476d8c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x201b007)
      (.leaf 0x66bb35971bb17d7babd92688bec50227912880b37ecfc40d5)) (.leaf 0x5ce2c91378890)) (.fork
      (.fork (.leaf 0x53cde2eebd) (.leaf 0x587e264c6f)) (.leaf 0x2018ee05ae28c12080ca))) (.fork
      (.fork (.fork (.leaf 0x45e528a8c3) (.leaf
      (words [0x8c24431efc14408f, 0x4e2a024f82335188, 0x7e1b5cccc6643209, 0x803f79f96ebd7503,
      0x6d952497e2f110a8, 0x5d4a29e8ce066ef3, 0x2c5b62aaf852c29]))) (.leaf 0x9b7b19d41ea03)) (.fork
      (.fork (.leaf 0x271523688536198b47b1) (.leaf 0x136c92abf5c16c08f)) (.leaf 0x61e62e3132))))
      (.fork (.fork (.fork (.fork (.leaf 0x4e5c1ae0a5) (.leaf 0x29473809bb830414408e))
      (.leaf 0x125692648e2204fd6)) (.fork (.fork (.leaf 0x5d5654b255)
      (.leaf 0x2eab37692a447d4420b7)) (.leaf 0x6fb3699afa8a5))) (.fork (.fork (.fork
      (.leaf 0x7e2d73eb95) (.leaf 0xaec4db6252eb2)) (.leaf 0x9b6bfadfbe7ab)) (.fork
      (.leaf 0xf187643af9abe784) (.leaf 0x528942c7be))))))

/-- A part of `db8_81`. -/
def db8_81_9 : Bank ℕ :=
  .fork db8_81_7 db8_81_8

/-- A part of `db8_81`. -/
def db8_81_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xecc764) (.leaf 0x9bb44a5fbc0b7))
      (.leaf 0x1878af252e1b62a2c)) (.fork (.fork (.leaf 0x45e5992c47) (.leaf
      (words [0xc51623a8d93e80d5, 0xd3cdfb6de35f18b4, 0x50222d10b8803b95, 0xe9ce5270326e8bec,
      0xacb8c58bebdd5ec9, 0x19]))) (.leaf 0xa814e2a6f12388b7c4a6232c484e3030c16e0ad))) (.fork
      (.fork (.fork (.leaf 0x66942120d7) (.leaf
      (words [0xa2147a84401960c1, 0xbf0da66beb16d850, 0xf51f94edc74ab7e9, 0xb649524811147feb,
      0x66bae313809]))) (.leaf 0x30f161e930c5c2202ff56bab1214cea1950620441720af)) (.fork (.fork
      (.leaf 0x58ae7a7379) (.leaf 0x61dabc54b688f3fc9d8cdaf50b233416c0ad)) (.leaf 0x323146e9c6))))
      (.fork (.fork (.fork (.fork (.leaf 0x22eb16f)
      (.leaf 0x4f4a701254921c5e9fb4c78632316938c8f5065830414408e)) (.leaf 0x92ac4a623e09b)) (.fork
      (.fork (.leaf 0x48e5fc2fd7) (.leaf 0x4ddc1800a2)) (.leaf 0x49792028cc))) (.fork (.fork (.fork
      (.leaf 0x7e2d28e93d) (.leaf 0x15f0af653ce9813949bbc8f62e910a78c28e14689413ee1eb014408f))
      (.leaf 0xba75c42c515dba56495a254ff476431c14307ce3e49f001860b7)) (.fork (.fork
      (.leaf 0x18848be37e199881b) (.leaf 0x13c89e34db248c08e)) (.leaf 0x92fb5f58a2c28))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1908c82) (.leaf 0x5c464a91298803f69b4c0a3))
      (.leaf 0x3f59afcc5259327e919c09b)) (.fork (.fork (.leaf 0x2962dab)
      (.leaf 0xc6f632271c16e0ad))
      (.leaf 0x5d3296138c9c54dde541257926491e46f12988f31e18a6c4859f272014a08f))) (.fork (.fork
      (.fork (.leaf 0x30ea811) (.leaf 0x3ff11e87cb)) (.leaf
      (words [0x7cf3e0030c16e08f, 0x8f4c70623286128a, 0x4aa228ff47e5b5a1, 0x574f427052568bc4,
      0xb8858a2bb74b0a]))) (.fork (.fork (.leaf 0x61f6e9f713)
      (.leaf 0x2eab4fc9e6c919facd7c62d31414680b7)) (.leaf 0x58ad0367be)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2e3b719) (.leaf 0x162eb1457627032558bc4479ff8ec6750b6918f00c0))
      (.leaf 0xcd95c7a4dca3a)) (.fork (.fork (.leaf 0x61e62e3135)
      (.leaf 0x621b10587cc23610ae3162daf9d792bc54bca5d4e3a4beee551da5152008f1))
      (.leaf 0x3f29d42e94))) (.fork (.fork (.fork (.leaf 0x61fd4e2a31)
      (.leaf 0xba8d78abb14a29e449522e111e7f9b1698a0c46)) (.leaf
      (words [0x7aa06a830c1720af, 0x890c354a024f91d4, 0x4a5d28d74633b171, 0x26491a48516e89e4,
      0x109e34dbe4bf2559, 0x17]))) (.fork (.fork (.leaf 0x24ad24c91c4409facb25) (.leaf 0x22649ee))
      (.leaf 0x2bd94a29bb3b194189c7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x13f69f9) (.leaf 0x123788031e98e0c5b)) (.leaf 0x9eb48f1d66a08)) (.fork (.fork
      (.leaf 0x61fd99ec83) (.leaf 0x294537692849298de0b7))
      (.leaf 0x296138a9c0c91e252fee59527181860a3))) (.fork (.fork (.fork (.leaf 0x3facf6e78f)
      (.leaf 0x2961247894c405f94d724f702b414608e))
      (.leaf 0x126188a442a202fca74f3619abcc8362327b9184091)) (.fork (.fork (.leaf 0x62069fb4b7)
      (.leaf 0x7fe3f2d1e88c8)) (.leaf 0x44791da8c5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9eb4f527a53d0) (.leaf 0x295d4a39c048da281116885bfcd8b4c463df84401580a3))
      (.leaf 0x113c88a4429d3cc46)) (.fork (.fork (.leaf 0x4956253101) (.leaf 0x53ca944fcb))
      (.leaf 0x8213c5997cb9253324e901c106))) (.fork (.fork (.fork (.leaf 0x48dd4069f9)
      (.leaf 0x30f126a92f48ea4711007eb35f58e8c4751627e519a099)) (.leaf 0x227913388a4429f96d73))
      (.fork (.fork (.leaf 0x308d4b89c63b719088ff) (.leaf 0xfde)) (.leaf 0x4e51dc8eb2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1f98fca)
      (.leaf 0x31013909c54a964df254899c4a5fb4da66322cfd3f09f44a204401820a3)) (.leaf 0x2794d8c))
      (.fork (.fork (.leaf 0x2542f1b) (.leaf 0xb0f44c98de7ab))
      (.leaf 0xb8752f27913c69c549ba4d5242894c462204b2a3f1830415a0a3))) (.fork (.fork (.fork
      (.leaf 0x410d2768b9) (.leaf 0x2ea93d19bbc9562529f84f723d020e0c0))
      (.leaf 0x125492548da200fd4)) (.fork (.fork (.leaf 0xedc7503581868785) (.leaf
      (words [0x9f847a23a8f18098, 0x918c50623ac9142c, 0xf2dd7aea06c335c9, 0xbc447e236fd67ea3,
      0xeea60ce064ab2468, 0x5c6abe55]))) (.leaf 0x92ac404180099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x498419a09b) (.leaf 0x171aa7e53029713d088b32318f6a20)) (.leaf 0x30416e08f)) (.fork
      (.fork (.leaf 0x57b64d324b) (.leaf
      (words [0x9f1476233416e0a2, 0x21704f7f7acfd670, 0x93249523c91cc45a, 0x7f4f4a7a137692a4,
      0x2eab718a]))) (.leaf 0x10447f9bfa9ad278d))) (.fork (.fork (.fork (.leaf 0x2e3ab67)
      (.leaf 0x5762252c46)) (.leaf
      (words [0x8cf06a830413608e, 0x86ffd614a8d9392, 0xde66df261890440a, 0x215d46c434c19c54,
      0x30e9848c]))) (.fork (.leaf 0x93c4762295110752) (.leaf 0x1f8ab1553f94e281f))))))

/-- A part of `db8_81`. -/
def db8_81_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11748b8)
      (.leaf 0x1750ba64a6a2531016b9b2f820e08e)) (.leaf 0xb9c5922c25378890)) (.fork (.fork
      (.leaf 0x52958e2c67) (.leaf 0x2bd28c8)) (.leaf 0xcd257ba9853977f03ad1b7cdbc62e28d94080a3)))
      (.fork (.fork (.fork (.leaf 0x29c503275b) (.leaf
      (words [0xaf24f8a3b114a7ad, 0x202d73641b119852, 0x90a25311688a442a, 0xf8ce026d926c9354,
      0x335d71ea]))) (.leaf 0x66031c18cc9c8)) (.fork (.fork (.leaf 0x6696793397) (.leaf 0x2c3e7bf))
      (.leaf 0x493623d100)))) (.fork (.fork (.fork (.fork (.leaf 0x24db26b) (.leaf
      (words [0x7c9088032816e099, 0x38e8b9443a060f94, 0x1ed88ea17502a7c1, 0x803fcdfb4fcb7643,
      0x8c9bbca9246d11e8, 0x2162baec52c27a13, 0x2e]))) (.leaf 0x7ffbf5d1ea8bb)) (.fork (.fork
      (.leaf 0x5765ffaff3)
      (.leaf 0x5c3abb34a29ca4db64bd25491b3ff5b5eda66b4319588c9c6065830416c0a2))
      (.leaf 0x7e1eea974b))) (.fork (.fork (.fork (.leaf 0x33054d29c9) (.leaf
      (words [0x81a3e51ed4f540a2, 0x40aa024e3a33510e, 0xb7999eb5c538a999, 0x5245e22151007ef3,
      0xfe9eb4f4a7a13959, 0x5c42c594]))) (.leaf 0x138c91c4431b10c5c)) (.fork (.fork
      (.leaf 0x22791148853a7988c8c3) (.leaf 0x14af880bfcdfac0a2))
      (.leaf 0x308d4b89c63b71906901))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x6df36f1b74db8)
      (.leaf
      (words [0x8c40658304146099, 0x850b9859fa71d19a, 0x7edafacc563c3141, 0xa044ca253101829b,
      0xb884f5a4a92468]))) (.leaf 0x1e38ecc)) (.fork (.fork (.leaf 0x66cdbf6dbf)
      (.leaf 0x272936d63231696ccaf3)) (.leaf 0x296124791bc4a58b89c706182e415a09b))) (.fork (.fork
      (.fork (.leaf 0x2e4d276891) (.leaf 0xaecce026ef25592648d9ff8da463c285c1800a3))
      (.leaf 0x30f15dba79d2b22e11036b9a99c15a0a5)) (.fork (.fork (.leaf 0x66cf10f84b)
      (.leaf 0x270336c759b1694400c0)) (.leaf 0x7e1ec5b61e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x33679ad) (.leaf
      (words [0x11106502dc14408f, 0x88eb3850127b8f54, 0x691ae4cc86413191, 0x853f79fb4ebd6d73,
      0xd0928491a28111e8, 0xba75c4ebe13]))) (.leaf 0x1713881b5f5ad6c6e62482dc14a08f)) (.fork (.fork
      (.leaf 0x4db6483237) (.leaf 0xba8d87e9453c89c64e2a7033769b6c92a23cff3623a88138c0c0))
      (.leaf 0x52e41940ac))) (.fork (.fork (.fork (.leaf 0x3b756b2b09)
      (.leaf 0x57622f5129880bac9d3ec6462327c0f7c7b4)) (.leaf 0x1129880b621ae8d6a)) (.fork (.fork
      (.leaf 0x171caf84502028b63) (.leaf 0x123a)) (.leaf 0x15d8894c401ff8d6863da3b0f9208e))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1656b25)
      (.leaf 0x15d892149022531007f53f69d90daa47603001580a3)) (.leaf 0x19acb8c49a1dcaa34)) (.fork
      (.fork (.leaf 0x413dbeed6b) (.leaf 0x2d81580a2))
      (.leaf 0x14b09c54de248f2388b7c4a5890b3e4e3030c16e0ad))) (.fork (.fork (.fork
      (.leaf 0x4f4d0367ad) (.leaf 0x528a6ef254899c4a588c0b6)) (.leaf 0x2bc73909c74ddc16e0a5))
      (.fork (.fork (.leaf 0x61fec5f5e7) (.leaf
      (words [0xede76d3af1b189f0, 0x6d9246899447de3a, 0x2da96738e9c54dda, 0xa75d2ae2170ea5e5,
      0x1876b]))) (.leaf 0x61e54cca2d)))) (.fork (.fork (.fork (.fork (.leaf 0x2a074ff)
      (.leaf 0x44a5fb4110)) (.leaf 0x57666eeff3)) (.fork (.fork (.leaf 0x53ce2df115)
      (.leaf 0x2945170632316988e9c7)) (.leaf 0x3ff1b48c7851023d0f900c0))) (.fork (.fork (.fork
      (.leaf 0x52b5442a0d) (.leaf 0x5c6696737792344ca252eda750b6998dec51)) (.leaf
      (words [0xb3f47b841c1720af, 0x2dccbe632316d8a2, 0xe026ef29a92bc8da, 0x8c58b2c555e8af14,
      0xb]))) (.fork (.fork (.leaf 0x1f38f60767) (.leaf 0x8e)) (.leaf 0x669420c0d4))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x20a304d)
      (.leaf 0x5c6272338c934495249513388f440201ac7e50ba7181580a2)) (.leaf 0xbabca9e4aa887)) (.fork
      (.fork (.leaf 0x610ddceedb) (.leaf 0x29e6c6f)) (.leaf 0x57969734a2))) (.fork (.fork (.fork
      (.leaf 0x2796941) (.leaf 0x14a29bbc4ce2151007ef36198dea05501230814408f))
      (.leaf 0xc3c58869733c68b8440dff8a6750620441aa0b7057829413008f)) (.fork (.fork
      (.leaf 0x2e2125689536998f47c9) (.leaf 0x26d911476db1914069f9)) (.leaf 0x3f78f5a78c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x53fc2260af) (.leaf
      (words [0x7ca3ad832c1820b6, 0x4429c74a223f9188, 0x6358f4c7862d2d99, 0x8dc40608cfdf6d7b,
      0x6a92345ca27d1298, 0x18809e84e3e6d92]))) (.leaf 0x13c89bc4db94087ac)) (.fork (.fork
      (.leaf 0x66a653f26d) (.leaf 0xa603b91918c65)) (.leaf 0x57bc1a80b6))) (.fork (.fork (.fork
      (.leaf 0x37dd996c2b) (.leaf 0x161f894c405d3cc46)) (.leaf 0x14a35079efc1720ad)) (.fork
      (.leaf 0x8ba4469aea9f4) (.leaf 0x53c9982a66))))))

/-- A part of `db8_81`. -/
def db8_81_12 : Bank ℕ :=
  .fork db8_81_10 db8_81_11

/-- A part of `db8_81`. -/
def db8_81_13 : Bank ℕ :=
  .fork db8_81_9 db8_81_12

/-- A part of `db8_81`. -/
def db8_81_14 : Bank ℕ :=
  .fork db8_81_6 db8_81_13

/-- A part of `db8_81`. -/
def db8_81_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1480a2) (.leaf 0x3ff1b4e8f4))
      (.leaf 0x27913789b736254087ac)) (.fork (.fork (.leaf 0x3c65982c35) (.leaf 0xb0fd28a6db129))
      (.leaf 0x44a62028c3))) (.fork (.fork (.fork (.leaf 0x5c4419a0c3)
      (.leaf 0x1754a51cdb2265129885440600cff26d7b6358dcc50510a3101820b6))
      (.leaf 0x48da218ee56df36f1b5ec5062430cd852b66)) (.fork (.fork (.leaf 0x52966f336f)
      (.leaf 0x5d5672b37692a31e188ca21)) (.leaf 0x9e64f2278cd8d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2237115) (.leaf 0x13d292a490e2f51298803f69faa8f545c03281820a2))
      (.leaf 0x92fc4ce206c83)) (.fork (.fork (.leaf 0x6695e32ee7) (.leaf 0x1179899442a2000a2))
      (.leaf 0x28591da886))) (.fork (.fork (.fork (.leaf 0x5c452028f7)
      (.leaf 0x2bdf4c19ca4dde2520c0)) (.leaf
      (words [0xd505b829413608f, 0x4cea0c4e3a044222, 0x4d6206fff63831b9, 0x57529678d36e8b84,
      0x61e2c434b8a]))) (.fork (.fork (.leaf 0x184a9374509b7c7dd) (.leaf 0x19a4af7530546c7de))
      (.leaf 0x5d3ee32dbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1854c28)
      (.leaf 0xa56490a4811298803f69d90daa59f030015a0a3)) (.leaf 0x1f8eba84a81e32940)) (.fork (.fork
      (.leaf 0x45edbeed75) (.leaf 0xa51495223f10163a285814408e))
      (.leaf 0xa584e2a4d524b923c50a279129881acf938c0c3))) (.fork (.fork (.fork (.leaf 0x5764f927bf)
      (.leaf 0x57b26ef26a92ac5f2267129759b6e9ad2c8c62d31415e40b6)) (.leaf 0x1756b154f4a2f504e))
      (.fork (.fork (.leaf 0x66c6c5b5f1) (.leaf 0x17559ca495016c0a3)) (.leaf 0x4db0f687ad))))
      (.fork (.fork (.fork (.fork (.leaf 0x2be75ed) (.leaf 0x1133894c479fb4fd54fc830016e0a3))
      (.leaf 0x9c1c4a621a0a5)) (.fork (.fork (.leaf 0x587e2df11f)
      (.leaf 0xb8ad2ba7913949b6c91a47b2388b8447e214ee562d28d938e0a2)) (.leaf 0x442814408e))) (.fork
      (.fork (.fork (.leaf 0x578d456a17) (.leaf 0x5c42e1d4b3a56528a6d92508993f6dd42c46))
      (.leaf 0xaed4e026ef24c91b285d1d80a3)) (.fork (.fork (.leaf 0x28213e89bf) (.leaf 0x14af))
      (.leaf 0x66be54926b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11ee8f5)
      (.leaf 0xb8cdc3a4a9128809b6f9b78d886be35cd8f07c8)) (.leaf 0xdf46d235f1ac28a4)) (.fork (.fork
      (.leaf 0x579590ac71) (.leaf 0xaec49358de9f1)) (.leaf 0xaecce2a70712988531756540a3))) (.fork
      (.fork (.fork (.leaf 0x199e81d)
      (.leaf 0x3f15f88c4162030f1876baa528e7a53d09c544ca25310a3e71f201820b6))
      (.leaf 0xaecd28e202d7362482bc14608f)) (.fork (.fork (.leaf 0x57b69834a3)
      (.leaf 0x124a921447a22cff37f7271816e0ac)) (.leaf 0x4025b5cd68)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26df36d) (.leaf 0x22531007fe3f69b56c465102334f92110)) (.leaf 0xb15d76d442a19))
      (.fork (.fork (.leaf 0x5c6e026fff) (.leaf 0x2c5d5d9a795289f96c5a)) (.leaf 0xb8d52ba702c7a)))
      (.fork (.fork (.fork (.leaf 0x202ea39)
      (.leaf 0x4e326ef25588f4401ff8fcb50ba7e538e8cc4611f24f7e0b7))
      (.leaf 0xc3edd46e255d992544781860b7)) (.fork (.fork (.leaf 0x937491a4788cd) (.leaf
      (words [0xc50538a831198111, 0x23d1018273f51af8, 0x93648d24091b45e2, 0x8758a297b4ac9e44,
      0x1710b]))) (.leaf 0x497a200d7c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d42e9f)
      (.leaf
      (words [0x8c9462032c1820a3, 0x8dcc5061423d519a, 0xf69d8cdfb6beb1e1, 0x2a491a265129880b,
      0x7eba7dc427ad25e9, 0x18]))) (.leaf 0x4f5a478a08)) (.fork (.fork (.leaf 0x4025dbae97)
      (.leaf 0x587a72138e9c635cd8dec64533288137a80f))
      (.leaf 0x58aa9613d292bc91e2f51297ff3f59f9ab2b))) (.fork (.fork (.fork (.leaf 0x36951ea8a5)
      (.leaf 0x2a0738a9c045e226512988dc42a2010527e5b619440a1647a84441800a3))
      (.leaf 0x30f1876c3a5d3ee955d8a564955ffeda4)) (.fork (.fork (.leaf 0x2411190751)
      (.leaf 0x2e355eea584e5670317888b4452200ea064631191ea8c4)) (.leaf 0x53c9982c64)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4484172091) (.leaf
      (words [0x9f9443830016e0a2, 0xae6c7e63c311d42e, 0x402098ffc7e5b691, 0x1457624ab1788854,
      0xb]))) (.leaf 0x44ce202c47)) (.fork (.fork (.leaf 0x4f3653f23b) (.leaf 0x4e55d66c5b))
      (.leaf 0x26f0ec875a))) (.fork (.fork (.fork (.leaf 0x22faba3)
      (.leaf 0x2c3d5d89e349562dd129759316d440887))
      (.leaf 0x61dae954a49e34e5e6df13d89ac4a622d1147f93f81d68d7462e03541720a3)) (.fork
      (.leaf 0x174e9e545ca08cb95) (.leaf 0x4db1d78c64))))))

/-- A part of `db8_81`. -/
def db8_81_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf807be)
      (.leaf 0xa5c4e31db8dbb641b0a5208902)) (.leaf 0x3f11628a7e37d54e0818)) (.fork (.fork
      (.leaf 0x49ad91ec53) (.leaf 0x9c0cdb5fbcf1a78c3b95b4ad8663d31694047cf08303501800a2))
      (.leaf 0x2bb54bc9c5490a27d12988f446621b04e80436ad38c0c3))) (.fork (.fork (.fork
      (.leaf 0x22ecf1e753) (.leaf 0x187daf8d2e26d923a7efbb91db8dbc6dc3621906c5b614a8112040a3))
      (.leaf 0xaedd2962e11016241d7416e0a3)) (.fork (.fork (.leaf 0x611e72f38d)
      (.leaf 0x11788803a7d3dc8c2)) (.leaf 0x33495eea60b6ed46c7de)))) (.fork (.fork (.fork (.fork
      (.leaf 0x247b239) (.leaf 0x2e1d5e2aec52da94536c92a490e25311e8033f298dca2150ba7c414408e))
      (.leaf 0x540a965246)) (.fork (.fork (.leaf 0x4dddfe6fdf) (.leaf 0x1f9608e))
      (.leaf 0x31193e29c6))) (.fork (.fork (.fork (.leaf 0x2e554d29bf)
      (.leaf 0x528a6db2549254401fa8c5b)) (.leaf 0x1878a7a45c2206fff53382dc13008f)) (.fork (.fork
      (.leaf 0xa365072811390889) (.leaf 0x1377)) (.leaf 0x1b18941))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x199ecc9) (.leaf
      (words [0xcb060828c13208e, 0x8e8c5b51528113f0, 0xa7db1ad886beb20d, 0x99c461fbefda78d3,
      0x4a91ec8ea2f11408, 0x13d69e8ca964bd2, 0x1715b885762a]))) (.leaf 0x76631d11e00b9)) (.fork
      (.fork (.leaf 0x5c6db76da7) (.leaf 0x15f0a514e558dec64))
      (.leaf 0x174ba79d2f297124c92144a6206cbe533a3d5190811))) (.fork (.fork (.fork
      (.leaf 0x7e1d03e811) (.leaf 0x5c42bb34a29b6495625311b88a4401fe4d8d628285cf7c0b6))
      (.leaf 0x15dba514f222291036b9b1ed8f0c4850c28113e07c03da830c16e0a5)) (.fork (.fork
      (.leaf 0x6686ea371b) (.leaf 0x5d56202a16)) (.leaf 0x4f4e549239)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2eaf755) (.leaf 0x1754b8944a5fb4c474fc23141800b7)) (.leaf 0xb89b21586ac2b))
      (.fork (.fork (.leaf 0x66a62e7141) (.leaf 0x294536d62d311d38e0a2)) (.leaf 0x40d1f28eb6751)))
      (.fork (.fork (.fork (.leaf 0x314564aaf3) (.leaf
      (words [0xc29510832c1820a2, 0x228d8d641b1b98b6, 0xe026db25091b447a, 0x3bd3ce9614a29e34,
      0xc]))) (.leaf
      (words [0x90240e1f3cf6a0b9, 0x8dcc6461aacad45c, 0x409fe4eda74fb5a5, 0x9f44f22651298904,
      0x8c9c54e022fd17a8, 0x1d4c1a57528e78d3, 0xdb08974ab8d5c62e, 0xcd161]))) (.fork (.fork
      (.leaf 0x52c2230b3b) (.leaf 0xcb)) (.leaf 0x13c89bbcdb54087ac)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x145aa2b) (.leaf 0x58aa9613d292a491e2f51297febf59f94b2b))
      (.leaf 0x58b249cec7)) (.fork (.fork (.leaf 0x3a7dae6d5f) (.leaf 0x49562651016beb1bd42e9f9))
      (.leaf 0x24a924a8803f518e0c5c))) (.fork (.fork (.fork (.leaf 0x22827e3)
      (.leaf 0x14b3a514dde48d132894c47e202dab6d3314588cb3a47a830415a0a3))
      (.leaf 0x61e2bb74c1a51cdbe2e1118880bf7d906c65624a99d4088113df9d6c15e0a3)) (.fork (.fork
      (.leaf 0x5c46bcb5db) (.leaf 0xbaac951d98a21)) (.leaf 0x2e554cc9bc)))) (.fork (.fork (.fork
      (.fork (.leaf 0x29674ad) (.leaf 0x2e9d61eaecc4ca2531017ed3f29906c51538288110e110))
      (.leaf 0x8b7447a2289ee)) (.fork (.fork (.leaf 0x4dde23f10b)
      (.leaf 0x294536d920c5c223eee462d311d46808e)) (.leaf 0x411501c78c))) (.fork (.fork (.fork
      (.leaf 0x4a6d4ce9f9) (.leaf 0x3f29d42d72)) (.leaf
      (words [0xc6e4fa27b81720a3, 0xfc0ee576336fdb10, 0x11a0110067f93fbd, 0xb7c9ba26b11688a4,
      0xc69cbce327153809, 0xdd5e3a6152ca9473, 0xdb0e9844c215c62b, 0x61]))) (.fork (.fork
      (.leaf 0x19a69e53c6998493b)
      (.leaf 0x61da70126a926492a47923a91b442dfb6ebc74ab16d19881c3e4030414608e))
      (.leaf 0x4429d64ea1))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1feaff3)
      (.leaf 0xc3e61eb0f1876)) (.leaf 0x511a224f927bf)) (.fork (.fork (.leaf 0x52dddb6ebd)
      (.leaf 0x137689931bd3f27bf)) (.leaf 0x45c54cc9f1))) (.fork (.fork (.fork (.leaf 0x22828c9)
      (.leaf 0x6202c553d19bbcdb64bf255894c139b4c9f04f725151988b9443844420c0c0))
      (.leaf 0x52b26df2558a144a62171037fe3125440a0f3e4030c146099)) (.fork (.fork
      (.leaf 0x271523688536198b47ad) (.leaf 0x9cace02200c5b)) (.leaf 0x611c1a80ca)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e0c1860a5) (.leaf 0x894bf6820c0c0)) (.leaf 0x1754b144f422f104c))
      (.fork (.fork (.leaf 0x5c664d3255) (.leaf 0x5d566ed25488fc13d4420b7)) (.leaf 0x3af18c8c32)))
      (.fork (.fork (.fork (.leaf 0x66b573ab61) (.leaf 0xb16576294736d92ac932252c7b))
      (.leaf 0x5d56e212568953ffd8f47ca)) (.fork (.leaf 0xcbe63731918569c6)
      (.leaf 0x30f14f38b844014ce0ad))))))

/-- A part of `db8_81`. -/
def db8_81_17 : Bank ℕ :=
  .fork db8_81_15 db8_81_16

/-- A part of `db8_81`. -/
def db8_81_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea4750)
      (.leaf 0xa81528e6db2509234459fb6b3f)) (.leaf 0x1876af152d9b5ea2a)) (.fork (.fork
      (.leaf 0x44d590ac49) (.leaf 0x1129)) (.leaf 0x4e2a6f136e8b7c4a6232c4750227181860a5))) (.fork
      (.fork (.fork (.leaf 0x620c2260cd) (.leaf 0x2947377894b11c1820b6))
      (.leaf 0x61e2c3d36d930c5c2202ff56bab1214cea1950620441720af)) (.fork (.fork
      (.leaf 0x57be72f379) (.leaf
      (words [0x8c208802d813208e, 0x4429f04e323d119a, 0x31d98d7c6b9b5a1, 0xc64dda48d2388994,
      0x57a29614ae9]))) (.leaf 0x611e27f132)))) (.fork (.fork (.fork (.fork (.leaf 0x2287141)
      (.leaf 0x92a44018a00cb)) (.leaf 0x5d5e4ae887)) (.fork (.fork (.leaf 0x44fe026fcd)
      (.leaf 0x14f2a514e3e6ef17d8803f79f96c47)) (.leaf 0x4a924a89f8))) (.fork (.fork (.fork
      (.leaf 0x334e941) (.leaf 0x1718af64e52279010)) (.leaf
      (words [0x9fb4e3830c14a08f, 0xff8e9e6d22cad418, 0x5e2279133894c479, 0xc74db64ab25091ec,
      0x28af4578a9673c69, 0xe974eba65c4ae1d6, 0x61e30]))) (.fork (.fork
      (.leaf 0x31052a68bd37d9994819) (.leaf 0x2c3d3c89e34db248c08e)) (.leaf 0x5d3ee36dbd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31f98f4c78) (.leaf 0x171092ac4a5b4cc7a))
      (.leaf 0x75227d1190091)) (.fork (.fork (.leaf 0x2796d8d) (.leaf 0x6d5b1bd8c89c7))
      (.leaf 0xa584e2a48f23689fc4a41800b7))) (.fork (.fork (.fork (.leaf 0x30867df)
      (.leaf 0x4dde267129759b6b8f5a0b6)) (.leaf 0x13d0920c8e2206c52511a83c2220ad)) (.fork (.fork
      (.leaf 0x61dee9770f) (.leaf 0xb1558a29654aea564941994c75632b141674a0c))
      (.leaf 0x4a914e09f8)))) (.fork (.fork (.fork (.fork (.leaf 0x2e27711)
      (.leaf 0x24a91297ed3f541800b7)) (.leaf 0xaf1492a23cc6e)) (.fork (.fork (.leaf 0x610e27b135)
      (.leaf 0xb8f57ca285016)) (.leaf 0x22f5129880ba953e08c4))) (.fork (.fork (.fork
      (.leaf 0x612d476a31) (.leaf 0x1377894b631ae4c46)) (.leaf
      (words [0x8ec3e01eb014608f, 0xd28da66b4317188e, 0x91a46d16e89e44a5, 0x885c3abb54b39264,
      0x1712b]))) (.fork (.fork (.leaf 0xec67593a79d28b09) (.leaf 0x14bd88bba518b4c47))
      (.leaf 0x587a944a16)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x13e29ef)
      (.leaf 0x19a588f27b815a0a3)) (.leaf 0x22f512a8813a953e08c4)) (.fork (.fork
      (.leaf 0x611591ac83) (.leaf 0x4956202099))
      (.leaf 0x52ba715381925491e2e310a7efb17588eb2a51a828c132091))) (.fork (.fork (.fork
      (.leaf 0x3c65022785) (.leaf 0xa584dde2531016b9a3d01820b6)) (.leaf
      (words [0x7ac3ad82e415e0a3, 0x42ca095012720f7e, 0xb69d6ac8f624acfd, 0xb8446222d101773b,
      0xecaf3576e94738a8, 0x15]))) (.fork (.fork (.leaf 0x610e9834b9) (.leaf 0x2700c7b))
      (.leaf 0x75227d119008e)))) (.fork (.fork (.fork (.fork (.leaf 0x279b3c7) (.leaf
      (words [0x8ec3e41eb016e0a3, 0x8e0c5b50227e538c, 0x47a010ffc7efb6b9, 0x5852ba495246899c,
      0x10b87587abc75d9a, 0x17]))) (.leaf 0x63d31c18b8c48)) (.fork (.fork (.leaf 0x490622b101)
      (.leaf 0x24a92388854405ffac5a4e31f281820a2)) (.leaf 0x5d524a88f4))) (.fork (.fork (.fork
      (.leaf 0x45bd4ce9ef) (.leaf 0xa514e566ef36d7ef28114040a2)) (.leaf 0x11e08c8)) (.fork (.fork
      (.leaf 0x1718a564e018f08f7) (.leaf 0x1fe60a2)) (.leaf 0x610e72938f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e32f17)
      (.leaf 0xba75761fe4fdf7633af5b74c7163731918b6c295061ec01820b6)) (.leaf 0x1b7cd8c)) (.fork
      (.fork (.leaf 0x45d5e3aea5) (.leaf 0x44cd8dec64))
      (.leaf 0xb1552b27153809bbc8da2f512988c44522151027e6aca8146091))) (.fork (.fork (.fork
      (.leaf 0x3ff51ea8b9) (.leaf 0xba6d7601800b7)) (.leaf 0x30f14f38b8440d4ce0ad)) (.fork (.fork
      (.leaf 0xeda74f3579864783) (.leaf 0x4dda6d924c91b3acdae408f)) (.leaf 0x44c9b5cd72)))) (.fork
      (.fork (.fork (.fork (.leaf 0x493417209b) (.leaf 0x49562651297ed31e98ca0c0))
      (.leaf 0x5292242c473df8304158091)) (.fork (.fork (.leaf 0x53fe54f243) (.leaf 0x2ea94a2))
      (.leaf 0x3b75b5cd5e))) (.fork (.fork (.fork (.leaf 0x2bceb5d) (.leaf 0x15d88bd44a5d64c46))
      (.leaf 0x1714b874e0e4d526192bc909852af3)) (.fork (.leaf 0x162e9eb45fa0a4ba3)
      (.leaf 0x49562f0cc85abac915fa9bc47a233512081f))))))

/-- A part of `db8_81`. -/
def db8_81_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1124890) (.leaf 0xa60ce526daebd))
      (.leaf 0x2078f9c785)) (.fork (.fork (.leaf 0x4f25982c5d)
      (.leaf 0x29453c89bb494249d23888f4452202fde7edbf51d8ed8d6be3141198098))
      (.leaf 0x88f27b82100ad))) (.fork (.fork (.fork (.leaf 0x2884f9275b)
      (.leaf 0x2bb14a392a490dffadab6d331e94187ca3e4030416c098))
      (.leaf 0x2e9f74caed44098dec494f71f0016e091)) (.fork (.fork (.leaf 0x62167ab391)
      (.leaf 0x1d8eebd)) (.leaf 0x316940a9c6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x93749b24d5268) (.leaf 0x1254894bf682200c1)) (.leaf 0x5d3a960daa)) (.fork (.fork
      (.leaf 0x5306022fe9) (.leaf 0x92a31e58a09f8)) (.leaf 0x5d52c575d8))) (.fork (.fork (.fork
      (.leaf 0x321545a9c9) (.leaf 0x1255894b699b48c7a63c288119a0c0)) (.leaf 0x40c1f20eb4750))
      (.fork (.fork (.leaf 0x4059fdc8b9)
      (.leaf 0x2a074b092348e246d11888b442e202cc950ba8113f09f447a22e016e08e))
      (.leaf 0x3b90fbe782))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b56da5)
      (.leaf 0x92a44a5fb4dae6d3acac1820a3)) (.leaf 0x20a4dfa6672e8903c111)) (.fork (.fork
      (.leaf 0x3342dbf) (.leaf 0xa514e558dec64)) (.leaf 0x138a91b4429b0cc5a))) (.fork (.fork (.fork
      (.leaf 0x2bfd14e893) (.leaf 0xb8844a58f4c7851023d0f900c0))
      (.leaf 0x61e2bb74f3a5649062e11036b9a99c15a0a5)) (.fork (.fork (.leaf 0x66b7103845)
      (.leaf 0x117b)) (.leaf 0x52e671b36c)))) (.fork (.fork (.fork (.fork (.leaf 0x334f9a3) (.leaf
      (words [0x7aa088832816e0a2, 0x88eb9859c2821404, 0x6b9b48d726643209, 0xe84502214fde75eb,
      0x5c4ebe14a29]))) (.leaf 0x4e062520c1)) (.fork (.fork (.leaf 0x7e362fb173)
      (.leaf 0x294537762d311c14408f)) (.leaf 0x445c15808e))) (.fork (.fork (.fork
      (.leaf 0x36ed6c6aff) (.leaf 0x576294517a894bb21d3ec46))
      (.leaf 0x1711a51c4d6252ff56b4b1c01aa0b9)) (.fork (.fork (.leaf 0x171caf84502028b61)
      (.leaf 0x1877)) (.leaf 0x576270325589944a623eff3)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x15feafd) (.leaf 0x894830016c08e)) (.leaf 0x1886b8a3b75460904)) (.fork (.fork
      (.leaf 0x401db5ed69) (.leaf 0x125588fc4058de08e))
      (.leaf 0x14b09c54e026ef247894c4598a6c484e4830c15e08f))) (.fork (.fork (.fork
      (.leaf 0x4e5cfbe7ad) (.leaf 0x9bbc4a41820b6)) (.leaf 0xaeda8854328ed)) (.fork (.fork
      (.leaf 0x61fec575e3) (.leaf 0x48023351888a5)) (.leaf 0x4115e32e94)))) (.fork (.fork (.fork
      (.fork (.leaf 0x29ff4fd) (.leaf 0x5c4226712988f4402010a20088030016e08f))
      (.leaf 0x53066dac65)) (.fork (.fork (.leaf 0x52de267115)
      (.leaf 0x29814a292ac5c223d1147f9bc59d2ac7062d311d42e9ee)) (.leaf 0x447c1800a2))) (.fork
      (.fork (.fork (.leaf 0x4f454e2a03) (.leaf 0x8083fa1fbce94))
      (.leaf 0x61dee3138094e49a24af24c91b44ce206dbc646b1b98c8c5251d041c1720af)) (.fork (.fork
      (.leaf 0x7ca3e01eb0f1c765) (.leaf 0xad)) (.leaf 0x5d3420c0c0))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2093045) (.leaf 0x2e955d8a7952e296d4b39e345ba01aff27efb5a11707cb))
      (.leaf 0x5d5e4aea23)) (.fork (.fork (.leaf 0x2e2aedf)
      (.leaf 0x308d5e5a5c4e31dcadba6d73579918c335b324112048ed)) (.leaf 0x528942ca0c))) (.fork
      (.fork (.fork (.leaf 0x271e903) (.leaf 0x26ef25f92ac4a54420c0))
      (.leaf 0x30f117088b31bd42ea0f40882bc13608f)) (.fork (.fork (.leaf 0x15e292544798dc7c1)
      (.leaf 0x7ebb5f1ad28cc)) (.leaf 0xbaa4a924aa887)))) (.fork (.fork (.fork (.fork
      (.leaf 0x530c1ae0af) (.leaf 0x620a54b17a6fb332903881a))
      (.leaf 0x30f14f3a51c5c2204d7c623a99d42c9c73e41d6c16e08f)) (.fork (.fork (.leaf 0x668e537269)
      (.leaf 0x124691c45fe230fdf628acfd38c110056028c13008e)) (.leaf 0x53001a80ac))) (.fork (.fork
      (.fork (.leaf 0x36c590ac2b) (.leaf 0x19aca8053fa9f93d08be45ea236c47))
      (.leaf 0xaf857ba984db951c28d8fc07de)) (.fork (.leaf 0x11708904459ae69f0)
      (.leaf 0x9ca4db015a0a2))))))

/-- A part of `db8_81`. -/
def db8_81_20 : Bank ℕ :=
  .fork db8_81_18 db8_81_19

/-- A part of `db8_81`. -/
def db8_81_21 : Bank ℕ :=
  .fork db8_81_17 db8_81_20

/-- A part of `db8_81`. -/
def db8_81_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1980ca) (.leaf 0x24991017eb030014408f))
      (.leaf 0xba852c9b4a7ce)) (.fork (.fork (.leaf 0x44358bac49) (.leaf 0x44a6202d72))
      (.leaf 0x89fc434146091))) (.fork (.fork (.fork (.leaf 0x61141aa0cb)
      (.leaf 0x528e6ef129880b11c1820b6)) (.leaf 0x52966f2ec9)) (.fork (.fork (.leaf 0x53d679336f)
      (.leaf 0x26ed2549233b31b56d7263ca9c14428f4088032c16c099)) (.leaf 0x44fd918c46)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2269132) (.leaf 0x4f4a4a917a894bf69faa8f545c03281820a2))
      (.leaf 0x15e588f82e414a09a)) (.fork (.fork (.leaf 0x445dfd6fcd)
      (.leaf 0xa79528a71f11e88035cd88e7bf)) (.leaf 0x900466a31114a751))) (.fork (.fork (.fork
      (.leaf 0x61f5282905) (.leaf 0x14c1a584e526ef1297f7a7e0180098)) (.leaf 0x6dd3621ac0c2a))
      (.fork (.fork (.leaf 0x184a9374509b7c7e3) (.leaf 0x2e2726a89f3b91b5ec8d61930a56cc7dd))
      (.leaf 0x5c6d46ea20))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x18b8c5a)
      (.leaf 0x2717129880c0201820a3)) (.leaf 0xe946af30c960c782)) (.fork (.fork
      (.leaf 0x49adb76d7f) (.leaf 0x4405b54c6f)) (.leaf 0x52c271538192ac91e27f1296c3030016e09b)))
      (.fork (.fork (.fork (.leaf 0x5c64fba7c9) (.leaf 0x937493a46efdb)) (.leaf 0x45d22349f4))
      (.fork (.fork (.leaf 0x7e2ec57621) (.leaf 0x5d566db13288bb1e18ca9ef))
      (.leaf 0x2eab6299eb4f50144099)))) (.fork (.fork (.fork (.fork (.leaf 0x2c5f629)
      (.leaf 0x11297ed030016e0a3)) (.leaf 0x9e3cdb415e0a3)) (.fork (.fork (.leaf 0x5d2e2df129)
      (.leaf 0x66929e73c878c330127c93c)) (.leaf 0x61fc2200cb))) (.fork (.fork (.fork
      (.leaf 0x5c4545aa23) (.leaf 0x9bbc4a5d2ac51))
      (.leaf 0x1710b8752e295d4ac9c04dbe48516e89f44f226711e75ea814f540af)) (.fork (.fork
      (.leaf 0xda66c435d1ad4afd) (.leaf 0x248eb2b)) (.leaf 0x4e0623cff2)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x128293d) (.leaf 0x9c6c42814408f)) (.leaf 0x4149fb4e97)) (.fork
      (.fork (.leaf 0x5c4590ac7b) (.leaf
      (words [0xc6f088832c1800b7, 0x26511e88a4405d90, 0x97a4ab24d91c45c2, 0xe44f1a70329c94d4,
      0xba657669594a29]))) (.leaf 0x94d492a4809f8))) (.fork (.fork (.fork (.leaf 0x3ad4f5a785)
      (.leaf 0x246ec5b4e323342200a3)) (.leaf 0xc3c5886bb54a48b844d6204c49533a8310220af)) (.fork
      (.fork (.leaf 0x5c4e9774b3) (.leaf 0x14409f1)) (.leaf 0x52bcf967b4)))) (.fork (.fork (.fork
      (.fork (.leaf 0x272338b) (.leaf 0xbaace024712368bd447a216fdf7ed316d4089c64a223b51840a3))
      (.leaf 0x4e0e256c7b)) (.fork (.fork (.leaf 0x621e0a700d) (.leaf 0x29e54a29b63f2d38e7b5))
      (.leaf 0x2090f1c6622e61280106))) (.fork (.fork (.fork (.leaf 0x44854329f1)
      (.leaf 0x137792ac4a58f60c0)) (.leaf 0x3f7dd667ab)) (.fork (.fork
      (.leaf 0x2bdd4a49bc3b218e08ed) (.leaf 0x296124e91c4401fd0dae6b4b2098b4c5050ba7b8144098))
      (.leaf 0x36f598ac8d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d9aec7)
      (.leaf 0x92f36bdaf8c50)) (.leaf 0x5c92ce1378764)) (.fork (.fork (.leaf 0x445dd7eea1)
      (.leaf 0x9ca4e3a71936d885b620f687ab)) (.leaf 0x2715242894c409ae6b5d462030415a0a3))) (.fork
      (.fork (.fork (.leaf 0x1e36941) (.leaf 0x1377894c46dfd00b6))
      (.leaf 0x9eb4f4a7a12549254401fa8a08)) (.fork (.fork (.leaf 0xa2c4fd27c139075d)
      (.leaf 0x270336c92ac47dff8fda759285938e08f)) (.leaf 0x490e22f100)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45c4212091) (.leaf 0x2252fda63db1953f00c0))
      (.leaf 0x30f1876a5245c22dd1017f9b1c1890c295079efc15e091)) (.fork (.fork (.leaf 0x52be4af243)
      (.leaf 0x528a6ec08f)) (.leaf 0x37dd73eafc))) (.fork (.fork (.fork (.leaf 0x4a7572ab27) (.leaf
      (words [0x94447f20702200a3, 0xdbccc85aca9c1454, 0x47e22d00c7f9bfbd, 0x52c97a49917c8bd4,
      0xaea51cf427213769, 0x595d8a80d3fa9f94, 0x620ac])))
      (.leaf 0x30ef718aedd3066df1428a044ce254ff27e69ef81aa08e)) (.fork (.leaf 0x162e9eb45fa0a4b9d)
      (.leaf 0xb15d4029f94a28be45e223d11b))))))

/-- A part of `db8_81`. -/
def db8_81_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x102080e) (.leaf
      (words [0xc6e632316d67e0b6, 0x200ffc7f93b198e8, 0x90a2f116e88f446a, 0xc04db24ab24e9264,
      0x4eb88d7929473d09, 0x30ed7]))) (.leaf 0x3f1562aa7f37ed4e481a)) (.fork (.fork
      (.leaf 0x4de58e2c5d) (.leaf
      (words [0xc5a61428092040a2, 0xdb4daf6c332098ca, 0x9be4bf25191d3f79, 0xf757b296d3959b6c,
      0xa]))) (.leaf 0x576648511563302bc14608f))) (.fork (.fork (.fork (.leaf 0x251d036753) (.leaf
      (words [0xa044811f80f9e0a3, 0xb10c8362db141852, 0x4a5fbeedc6de36e1, 0xe8cdb24d125191d4,
      0x2faf9d7ba9834b89, 0xcd766930896]))) (.leaf 0xaf1576e94b3778993a59aeac4850b9efc14a091))
      (.fork (.fork (.leaf 0x61d6797391) (.leaf 0x15ee9bbbb218e08eb)) (.leaf 0x28811e87cb))))
      (.fork (.fork (.fork (.fork (.leaf 0x24a324b) (.leaf 0x24a91298803f682200c1))
      (.leaf 0x51028594049ee)) (.fork (.fork (.leaf 0x4f2608afe1)
      (.leaf 0x29e54a29b6c956214ff26d7b62188e08f)) (.leaf 0x37dd2888a4))) (.fork (.fork (.fork
      (.leaf 0x317540a9c9) (.leaf 0x66ce2f51788a1a0690307e3)) (.leaf 0x24991027eb030c14a08f))
      (.fork (.fork (.leaf 0xdb86c335798508a5) (.leaf 0x14ae880bfccf7e0a2))
      (.leaf 0x45ce286dbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1aead73)
      (.leaf 0x162caf9cf5a7a5395928c91a2fb140894c4060a6a0450103041580a3))
      (.leaf 0x202cdbe5b328e8fc40d5)) (.fork (.fork (.leaf 0x30eadaf) (.leaf 0x11007fe3f2db54da4))
      (.leaf 0x88f446a2289f1))) (.fork (.fork (.fork (.leaf 0x28851ea887)
      (.leaf 0x26ef255899c4a5b5c0b6))
      (.leaf 0x29e74ac9e34a7a53923d881b321982a71533a8d9468a02466844415a0a5)) (.fork (.fork
      (.leaf 0x7e1eeab74f) (.leaf 0x2eaaea1)) (.leaf 0x13d09c048d9d64a02)))) (.fork (.fork (.fork
      (.fork (.leaf 0x30fb879) (.leaf 0x27a338b95245e1fbcebd664320d40aa024e3a07cf540a2))
      (.leaf 0xa5c490a22cc66)) (.fork (.fork (.leaf 0x66c62ff141) (.leaf 0x14a29b6316988e0a2))
      (.leaf 0x5289fe4feb))) (.fork (.fork (.fork (.leaf 0x330572aaf5) (.leaf 0x4dde252c47)) (.leaf
      (words [0xc6e632316d67e0b9, 0x206fff7f93b198e8, 0x90a2f116e890c46a, 0xc04dbe4ab24e9264,
      0x4eb88d7929473d09, 0x30ed7]))) (.fork (.fork (.leaf 0x2e215e49c644d2010b59) (.leaf 0x8c3))
      (.leaf 0x14ac9c04db597cc6e62da8841820a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1476a39) (.leaf 0x174aaec52b248511f88b4401ffafda7e5369db48d86475230818208e))
      (.leaf 0xb174941d9a8f0)) (.fork (.fork (.leaf 0x3f2dae6d69)
      (.leaf 0x492a23ea1650202dc13008e)) (.leaf 0x14b09c5492a48f13f894a81538c0c3))) (.fork (.fork
      (.fork (.leaf 0x4db4f6a7ab) (.leaf 0x2961377923c4a41820b6))
      (.leaf 0x2bb7379930c405fbed7262328593f69ee3df9d6c146091)) (.fork (.fork (.leaf 0x611ebdf5e5)
      (.leaf 0x5d564a8a21)) (.leaf 0x35c918a8a4)))) (.fork (.fork (.fork (.fork (.leaf 0x29774b9)
      (.leaf 0x894bf2818008f)) (.leaf 0x2e3ed8c)) (.fork (.fork (.leaf 0x4f1e2df10b) (.leaf
      (words [0x8c44071e34eb60b7, 0x460a204e3a4f91d8, 0x5a5990b945ac2c91, 0xf7bf69fa8d8c6be3,
      0xba8c9562f111e7]))) (.leaf 0x44011988c5))) (.fork (.fork (.fork (.leaf 0x4e05442a03)
      (.leaf 0x1377894c452200d8d)) (.leaf 0x1877516041c1720af)) (.fork (.fork
      (.leaf 0x19a89e63c71988941) (.leaf 0x880bfad6540a3)) (.leaf 0x357960cafc))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x80b4052025010) (.leaf 0x125491bc4a5fb494446684401820a3))
      (.leaf 0x497e202c51)) (.fork (.fork (.leaf 0x57a5dc2ecd) (.leaf 0xb0f4e518de0b7))
      (.leaf 0x5288f7c7b4))) (.fork (.fork (.fork (.leaf 0x49551ea8cd) (.leaf
      (words [0x8c545c844420c0c0, 0x41a9f84f726f51d8, 0x4ca253053824a85d, 0xe8cdde6db25f92ac,
      0x2c5b4b39]))) (.leaf 0x9bcbfd416e0a5)) (.fork (.fork (.leaf 0x14b892144598cc7b5)
      (.leaf 0x576695d36c8b8a80814608e)) (.leaf 0x4a922f7100)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4f4c2260a5) (.leaf 0x1133894bf6988c0b7))
      (.leaf 0x1878b0f52922e116e880b5fd890a67507a724f7e0b7)) (.fork (.fork (.leaf 0x610e4df261)
      (.leaf 0x174fb0f53c9d787b4)) (.leaf 0x1facd7d628ac993f28cd))) (.fork (.fork (.fork
      (.leaf 0x35cd88ec29) (.leaf 0x587a9453767f9b1c18dc0b7)) (.leaf 0xb8dce066de0a3)) (.fork
      (.leaf 0x3c71d98d61) (.leaf 0x2bb14a29bb442dfe6ec8623a85cf7e0b7))))))

/-- A part of `db8_81`. -/
def db8_81_24 : Bank ℕ :=
  .fork db8_81_22 db8_81_23

/-- A part of `db8_81`. -/
def db8_81_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1c78c) (.leaf 0xb0fd28c16e0ac))
      (.leaf 0x19a6af836e54707e0)) (.fork (.fork (.leaf 0x49058cac51) (.leaf
      (words [0x7ac08884181aa0b7, 0x3e89c64a223f910e, 0x1698a2c4761428e9, 0xd2b619af8c82637b,
      0xde75e3a79bf6daf6, 0x171007ef3f6ddcae, 0xb64a317d8a0445a2, 0xd52da7a73d09c0cd,
      0xc3ed8bebdd4fca5]))) (.leaf
      (words [0xc474e323b018608f, 0x22d114881bfa1fbe, 0x5be28113e894c46a, 0xc74e2a6ef24c9214,
      0x4eaf4576a9793ca9, 0x17])))) (.fork (.fork (.fork (.leaf 0x7e24222107)
      (.leaf 0x528e6ef129595030416c099)) (.leaf 0x30f14f3930c5c2202d75624299d4320b9)) (.fork (.fork
      (.leaf 0x5c6e72f383) (.leaf 0x2e1d5e39bbc979ffaff27eb3b79d2adfa6fc36bdad0c7051523d11d67ac))
      (.leaf 0x36f598ac8c)))) (.fork (.fork (.fork (.fork (.leaf 0x22fb179)
      (.leaf 0x92344a5fb4d6863c31694088f5088030415a0a2)) (.leaf 0x175792aa3dd19a887)) (.fork (.fork
      (.leaf 0x4935feafd7) (.leaf 0xa79528a71f3778803f79f96c47)) (.leaf 0x49351da8cc))) (.fork
      (.fork (.fork (.leaf 0x2bd53929bf) (.leaf 0x587a72937792ac4a51e80c0))
      (.leaf 0x5d3ebb14ac92abffdb487c8)) (.fork (.fork (.leaf 0x3501580a2) (.leaf 0x8043f59f96d69))
      (.leaf 0x2511036750))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x6623309980cbe)
      (.leaf 0x952a7e52888cd)) (.leaf 0x6c62820f600a5)) (.fork (.fork (.leaf 0x2be2dbd)
      (.leaf 0x31bd8c80b6)) (.leaf 0x14b09c5491e25310359f030016e0a5))) (.fork (.fork (.fork
      (.leaf 0x668d01e7dd) (.leaf 0x137792a4401fa8c6562db14188ea16466830016c0ad))
      (.leaf 0x440daeac49)) (.fork (.fork (.leaf 0x61feeab711) (.leaf 0x5d558f00b7))
      (.leaf 0x58ae7a7376)))) (.fork (.fork (.fork (.fork (.leaf 0xba85d3ae9974a)
      (.leaf 0x310d754b88d7627192558804021f969f0088830016e08f)) (.leaf 0x576e706fff)) (.fork (.fork
      (.leaf 0x61fe2ff135) (.leaf 0x22151006b9b11d3dc0a2)) (.leaf 0x3fc9d8cc6e50b23a8f7c0b6)))
      (.fork (.fork (.fork (.leaf 0x7e1d4e6a67) (.leaf 0x1377894b6318b4c46)) (.leaf
      (words [0x9044812070f7c0b9, 0x97cc6e629a83d27c, 0xfc9d8cdf86d7b691, 0x20c5fa2f516e880b,
      0xc69c5495e4992429, 0xed844ba5578e9473, 0x668b0]))) (.fork (.fork (.leaf 0x493a474b27)
      (.leaf 0xb2b)) (.leaf 0xaec4dda25311e)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1412a05) (.leaf 0x925c47818008e)) (.leaf 0x14fca564901d7aa0c)) (.fork (.fork
      (.leaf 0x668d97ec8d) (.leaf 0x26ed25588fc4058dec5a51028111980b7))
      (.leaf 0xaedce0a48513e894c42a08901766131e1654a204faa7241800a5))) (.fork (.fork (.fork
      (.leaf 0x3ffcf9678f) (.leaf 0x52c26ef129880a3d01820b6)) (.leaf 0xaedc485fbe0a3)) (.fork
      (.fork (.leaf 0x668e9e74c1) (.leaf 0x14ae9b6c459fe67bf)) (.leaf 0x2bdd4a39bbbb218e08ed))))
      (.fork (.fork (.fork (.fork (.leaf 0x27ab3d3) (.leaf 0x92a3ff1faa8f4))
      (.leaf 0x78c3b21d7c784)) (.fork (.fork (.leaf 0x49a627b101) (.leaf 0x14f2a5149518b49c6))
      (.leaf 0x53c94cca0c))) (.fork (.fork (.fork (.leaf 0x492d42e9f9)
      (.leaf 0x5d326d925492548f225311e88a4401b1aa05)) (.leaf 0x576694713562482bc14608f)) (.fork
      (.fork (.leaf 0x1848a5d4e39dbc901) (.leaf 0x11017ed3f29ae60a3))
      (.leaf 0xdf46d235f1abc8a4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fb6fd5)
      (.leaf 0x22f5133894c405f949f0)) (.leaf 0x92fb5f58a2c2b)) (.fork (.fork (.leaf 0x4de5d92eb5)
      (.leaf 0x15d9637a334f7c7b0)) (.leaf 0x296138a923c4a415a0a3))) (.fork (.fork (.fork
      (.leaf 0x440519a8c3) (.leaf 0xb89c031460904)) (.leaf 0x2e994f48b84486206c6f53382dc15e0a3))
      (.fork (.fork (.leaf 0x4031fb478d) (.leaf 0x2bdd4b29c0cdb24aafea6b9acfc15a0a3))
      (.leaf 0x4dd816c0a2)))) (.fork (.fork (.fork (.fork (.leaf 0x4a7421209b)
      (.leaf 0x22671297ed311c1800ad)) (.leaf 0x2e995daa5736994447ca)) (.fork (.fork
      (.leaf 0x57c64db251) (.leaf 0x5c3e6db238880bf79442a175029e3014408e)) (.leaf 0x1b7893f)))
      (.fork (.fork (.fork (.leaf 0x612d6ceb5d)
      (.leaf 0x66b6e3f712b885c3abd95d89ca49ba252dbe6d228811d87df))
      (.leaf 0x611ee35718930c8e1afec8351b28d01aa0af)) (.fork (.leaf 0xb9259c2bf5378764)
      (.leaf 0x14a29b6c50a27910a7f9b1c167ca173df9ea816e0a2))))))

/-- A part of `db8_81`. -/
def db8_81_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11928c3) (.leaf 0x3b91b76c8c))
      (.leaf 0xcca63d31498669c8)) (.fork (.fork (.leaf 0x530591ac65)
      (.leaf 0x497e49b11e880b1bd3dc098)) (.leaf
      (words [0x7ca3d684241860b9, 0xfe4fd476331b9392, 0x8da2551008223ffd, 0x88576695d24c9214,
      0x1755b])))) (.fork (.fork (.fork (.leaf 0x2ce4f6a765)
      (.leaf 0x52e26d923a7efbb71b7cdbc6c43235906c5b614a8112040a3)) (.leaf 0x117a89544093e08c4))
      (.fork (.fork (.leaf 0x7e367ab3cb) (.leaf 0x2214fca)) (.leaf 0x447816c08e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x253f29b) (.leaf 0x4956252ffc628a7e51e80c0)) (.leaf 0x52966f20b9))
      (.fork (.fork (.leaf 0x57b6022ff3) (.leaf 0xba6cf1a70129e94d495247ad8d))
      (.leaf 0x7e1d4e2a66))) (.fork (.fork (.fork (.leaf 0x1b7ea39) (.leaf
      (words [0x944476030016e08f, 0x4e2a0d502a7e138e, 0x329990c7863831b9, 0x803fcdf96ec96d5b,
      0xa492348da2ff10a8, 0x2761e9e84e566ef2, 0x2e]))) (.leaf 0x530672a0d5)) (.fork (.fork
      (.leaf 0x22791148853a7988c8c5) (.leaf 0x170e9cac405fbcfda63c280814408e))
      (.leaf 0x4a91996c50))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b7edbd)
      (.leaf 0x310170e92f3b794548fe)) (.leaf 0x3581854b6057fa3c11d88a5)) (.fork (.fork
      (.leaf 0x3f35d42e97) (.leaf 0x52de2e0c6f4fca03c20c098))
      (.leaf 0x14b09e8c91e2529c706182d815e099))) (.fork (.fork (.fork (.leaf 0x1986941)
      (.leaf 0xc4162027a53d09c64e2a2fb132829363599cba251628a9412111)) (.leaf
      (words [0xa043ae83341860ad, 0xb0ed7d63c2861418, 0x4a9ff8db86d7b699, 0xedd3f271d38c92b4,
      0x1628a]))) (.fork (.fork (.leaf 0x7e3710b87d) (.leaf 0x9b63acd8b6a20))
      (.leaf 0x5879982c71)))) (.fork (.fork (.fork (.fork (.leaf 0x3f1ff8d)
      (.leaf 0x5c4ebd15e49bbc97e49723d8993fcdfb4dae6c4320d8c8a2a482a3b016e0a2))
      (.leaf 0x19ad665035415e0a5)) (.fork (.fork (.leaf 0x4e064ab237) (.leaf 0x29440a3))
      (.leaf 0x138c91c442db10c5b))) (.fork (.fork (.fork (.leaf 0x3c6572ab09)
      (.leaf 0xaec528e6d92548bd44a5d64e9f63228091d87be)) (.leaf 0x14c29b7c4f22520d5)) (.fork (.fork
      (.leaf 0x2e355ee9cb44fa024b67) (.leaf 0xc5b)) (.leaf 0x335acca4a203541580a2)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x167eb3b)
      (.leaf 0xa56490a4811298803f69d90daa59f03001580a3)) (.leaf 0x19aeb8d49a9dcea36)) (.fork (.fork
      (.leaf 0x4435b12d75) (.leaf 0x4956202c6f))
      (.leaf 0xa584f4e7153819b7c91e25311e881b14d38c0c3))) (.fork (.fork (.fork (.leaf 0x52b4f927b5)
      (.leaf 0xa56ce026d8a05)) (.leaf 0x272323888636218dcc465112860f6275d)) (.fork (.fork
      (.leaf 0x61fec5b5e9) (.leaf 0x4405ae68c3)) (.leaf 0x22e0f18750)))) (.fork (.fork (.fork
      (.fork (.leaf 0xaf4579abc95e2) (.leaf 0x2549246894c47a0a6da66b9b1454068cc462030016e0a3))
      (.leaf 0x576694b36c92ac92a253121881bfd5fa8c5350ba71d1d80b9)) (.fork (.fork
      (.leaf 0x54062fb11b) (.leaf 0xa51495647511f7ef3f2dd40c6462d311d4049f0)) (.leaf 0x30016c0a2)))
      (.fork (.fork (.fork (.leaf 0x530546aa0d) (.leaf 0x4f22729377894ba558dec51)) (.leaf
      (words [0x7aa08382e415e099, 0xd7ac8d632316d3ea, 0x4f2267129890440d, 0xb7c9a249d17189f4,
      0xb8c58b2c554fe9]))) (.fork (.fork (.leaf 0x8f44752309170893) (.leaf 0xb7))
      (.leaf 0x6696793394))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a7051)
      (.leaf 0x61e2e314b89e44e327013779b6c952487170899c47a200ff37ed3f55f948f5))
      (.leaf 0x2eab2a74fca21cf9675b)) (.fork (.fork (.leaf 0x610ddceee1)
      (.leaf 0x29e54a29cace3a71937788035c988e0a2)) (.leaf 0x2e995d9a5736ad4427ca))) (.fork (.fork
      (.fork (.leaf 0x576d1ee8ed)
      (.leaf 0x15f0af657629453949b6c9324952378853f6dd8cc5a504028813208f))
      (.leaf 0x61e278d38e9bbc91a2e91706372e6565681105b829413608f)) (.fork (.fork
      (.leaf 0x2e2125689536998f47cb) (.leaf 0x880b14188cc28)) (.leaf 0x4f2608afde)))) (.fork (.fork
      (.fork (.fork (.leaf 0x579419a0b9) (.leaf 0x2ea174eaec528dfe4ec66d531b81820b6))
      (.leaf 0x9b6baf58cac5d)) (.fork (.fork (.leaf 0x66ae54b26b)
      (.leaf 0x9ca4dda6d8fdf6c4316d4080a3)) (.leaf 0x2bdd4a39bbbb218e08eb))) (.fork (.fork (.fork
      (.leaf 0x3ad58bac35) (.leaf 0x5c7abe326a9344946284fdb)) (.leaf 0x202cfee)) (.fork
      (.leaf 0x129a9254901afe9f8) (.leaf 0x440188c9f1))))))

/-- A part of `db8_81`. -/
def db8_81_27 : Bank ℕ :=
  .fork db8_81_25 db8_81_26

/-- A part of `db8_81`. -/
def db8_81_28 : Bank ℕ :=
  .fork db8_81_24 db8_81_27

/-- A part of `db8_81`. -/
def db8_81_29 : Bank ℕ :=
  .fork db8_81_21 db8_81_28

/-- A part of `db8_81`. -/
def db8_81_30 : Bank ℕ :=
  .fork db8_81_14 db8_81_29

/-- A part of `db8_81`. -/
def db8_81_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x134098) (.leaf 0x3f29ae48c5))
      (.leaf 0x9e6361d4107b0)) (.fork (.fork (.leaf 0x3b9591ac33) (.leaf 0x161fa514db6253100))
      (.leaf 0x9c1c8e41820a5))) (.fork (.fork (.fork (.leaf 0x58ac2260b9) (.leaf
      (words [0x8c43df032c16c08e, 0x906c7163728853e0, 0x4a6202ff276f3b19, 0x87578e94736c92f4,
      0xb]))) (.leaf 0x530e6daebd6df36f18bac29)) (.fork (.fork (.leaf 0x7e1e54f2a1)
      (.leaf 0xbaace566ed254662b1e188ca21)) (.leaf 0x33494f39e43c61980941)))) (.fork (.fork (.fork
      (.fork (.leaf 0x222f115) (.leaf 0x2e994a29e445c1fe6a16)) (.leaf 0x52f248d11a)) (.fork (.fork
      (.leaf 0x668de2eee5) (.leaf 0x53ca94511f8803a798e28c2)) (.leaf 0x28811e8886))) (.fork (.fork
      (.fork (.leaf 0x58a528a8eb) (.leaf 0x9bbc4a54420c0))
      (.leaf 0x4e06242fff7e6b1c18dca6750ba83cf800b7)) (.fork (.fork (.leaf 0x308d26a89f36e991c7dd)
      (.leaf 0x9b635cd8a008e)) (.leaf 0x5d51996c7b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x5d12e8173cb9c) (.leaf 0x92ac4a62000c1)) (.leaf 0x3f1574c94e3c654d093c)) (.fork
      (.fork (.leaf 0x44fdb76d75) (.leaf 0x111f880b1bd42e0a2)) (.leaf 0x925c484186091))) (.fork
      (.fork (.fork (.leaf 0x53f50327b5)
      (.leaf 0x58aabdd5ecaeccf4a7a13779264929d9adba6b4ad89656af250ba8111988c2))
      (.leaf 0x61e29e717088131254ce0af)) (.fork (.fork (.leaf 0x66b6c535ed)
      (.leaf 0x92a3fcc16c0a3)) (.leaf 0x620dbeedae)))) (.fork (.fork (.fork (.fork
      (.leaf 0xaf957c2bdd5ec) (.leaf 0x1750aecd28a7a52a492a45ea09cffc7f9bf55d90da4638285c1800b7))
      (.leaf 0x162b9c1c4a6242fff7e5b1ed8a29c7)) (.fork (.fork (.leaf 0x57b627b11f)
      (.leaf 0xa514db623f10b62d311d38e0a2)) (.leaf 0x45ec22008e))) (.fork (.fork (.fork
      (.leaf 0x5765442a17) (.leaf 0x528a79137792848e1fb6eb374ab6198a2c4661402b0144098))
      (.leaf 0xa5c4e31db8dbb64230a5208902)) (.fork (.fork (.leaf 0xa2050b28093dc9bf) (.leaf 0x106))
      (.leaf 0x53024d7243)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11e28ed)
      (.leaf 0x4e526d8eb2)) (.leaf 0xdf66d335f9abe8a6)) (.fork (.fork (.leaf 0x57658f2c6f)
      (.leaf 0x2bd2ea4)) (.leaf 0xcd2576670124289f44a5fdcc5c595280938c0c0))) (.fork (.fork (.fork
      (.leaf 0x2e7d036767) (.leaf
      (words [0xd8862da810f9e0a3, 0x28113e88dc405fbe, 0xdb24dd26a8bd45e2, 0xd966ba9fd3d19c04,
      0xc]))) (.leaf 0x44d5aeac49)) (.fork (.fork (.leaf 0x578e96f4a3) (.leaf 0x587c16e0ac))
      (.leaf 0xaec4935442a16)))) (.fork (.fork (.fork (.fork (.leaf 0x254f2a5)
      (.leaf 0xb88576626711e8043f7db5cc5b5022718f7c7ac3ad82dc146099)) (.leaf 0xa5952c1b547ce))
      (.fork (.fork (.leaf 0x5c46012fff) (.leaf 0x15d9a79528a6dafcb)) (.leaf 0x171aa574e058f48f5)))
      (.fork (.fork (.fork (.leaf 0x202aa39) (.leaf 0x51627e53e09c7)) (.leaf 0x9bcc4a5fc20b7))
      (.fork (.fork (.leaf 0x126892048d98a08cd) (.leaf 0xa5c52da95d250921445a228fdb))
      (.leaf 0x61fc2220ca))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d2ee95) (.leaf
      (words [0x8c440e032c1820a3, 0x3f09c747aa335192, 0xb19afac7863728a9, 0x2344ca2531017ed3,
      0x2ca804f5a4bd2549, 0x19f86c3f5d3ee216, 0x3f]))) (.leaf 0x495d4468f7)) (.fork (.fork
      (.leaf 0x3fd5d92e97) (.leaf 0x587a945391899bac98dec64)) (.leaf 0x14b09c5491e2520c0))) (.fork
      (.fork (.fork (.leaf 0x35f519a8a5) (.leaf 0xaf957babb34ac9c04db2228ff27f431e142e8ea))
      (.leaf 0x29e6f1c78d3af50227b5)) (.fork (.fork (.leaf 0x8fe4662309148751)
      (.leaf 0x4db1d66a20)) (.leaf 0x61e69e54b9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x445c15e091) (.leaf
      (words [0x11106002dc14408f, 0x3dc944476233518a, 0x321906c6e63227e1, 0x1ec5ea214fda6beb,
      0x6d92fc9564952469, 0xab74eb89d7a2bc93, 0x2e]))) (.leaf 0x89ac40dafad75)) (.fork (.fork
      (.leaf 0x4f1e537237) (.leaf 0xa514db58b608f)) (.leaf 0x4482218eb6750))) (.fork (.fork (.fork
      (.leaf 0x2282b67) (.leaf 0xaec4956252ec874f319188ca21)) (.leaf
      (words [0xa094751ef8f540b9, 0x240ff276331b9454, 0xf1a71938a9b7c932, 0xa75d2ae1d5dba51c,
      0x1876b]))) (.fork (.leaf 0x2e9561e9e345ba084b95) (.leaf 0x4e51d64c5a))))))

/-- A part of `db8_81`. -/
def db8_81_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf6c7b4)
      (.leaf 0xa51c9a24a9236899c401f94c50)) (.leaf 0x33455eca6036fd4687dc)) (.fork (.fork
      (.leaf 0x498590ac53) (.leaf
      (words [0x93a475221d01c78c, 0x850a71506a7d138c, 0x5a18dec5a628b11d, 0x4f37edb5eda56c33,
      0xde78d3c61dbcebc7, 0x81116885c401ff8f, 0x653925f928c5f62, 0x757669814baa5b4e,
      0x6c235d56e2b61faf, 0x30f187]))) (.leaf
      (words [0x10906182e415a090, 0x10dab637312538c, 0x90a2e113e894c466, 0x5e4f1a71938a9b7c,
      0x171aa])))) (.fork (.fork (.fork (.leaf 0x224cece753) (.leaf
      (words [0x10606082d813208e, 0x97cc7862db0a538e, 0xa6a4bd24a88b3301, 0xec528e7213809b64,
      0x2c515e8a]))) (.leaf 0xaedd2966f3170880b120eba0a3)) (.fork (.fork (.leaf 0x611672b38b)
      (.leaf 0x2c3f4f3)) (.leaf 0x33495eea60b6f546c7de)))) (.fork (.fork (.fork (.fork
      (.leaf 0x247b237) (.leaf 0x170eaf14dde4a917a894c47a00cfca510a85d40a0b7))
      (.leaf 0x895c47dffa0c3)) (.fork (.fork (.leaf 0x4db5fd2fdf)
      (.leaf 0x92ac4ce2170086b4316c14408f)) (.leaf 0x10127f53f7dd2a8b8))) (.fork (.fork (.fork
      (.leaf 0x2d8d46e9bf) (.leaf 0x1f8afc47e1b3679a98bd45e22e7143))
      (.leaf 0x22e91708244111f96b99)) (.fork (.fork (.leaf 0x28e9410887) (.leaf 0x2bb136c))
      (.leaf 0x6695e32ee4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1996cc9) (.leaf
      (words [0x11006582d8146099, 0x8e8c5b51528113f0, 0xa7db1ad886beb20d, 0x8c4459fbefda78d3,
      0x3a8bc450227d1338, 0xd92a592f492a47b2, 0x92bc55009eb4f466, 0xb8857])))
      (.leaf 0x76631d11e00b7)) (.fork (.fork (.leaf 0x5c45b62da7) (.leaf 0x29453956c6b1bd8c80d4))
      (.leaf 0xba6529679136d88f3fb9fc2fcb7632ca93dc7be))) (.fork (.fork (.fork (.leaf 0x7e1d03e80f)
      (.leaf 0xaf757b2bd15d9a51cdde46effc7edba55ad27be)) (.leaf 0x9cbcdbc15a0a5)) (.fork (.fork
      (.leaf 0x6686e9f719) (.leaf 0xbaad87e2020ad)) (.leaf 0x4f4e09efde)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2ea374f) (.leaf
      (words [0x93e4431d6815a0a2, 0x92d73595abc93f0, 0xf222e91728b84402, 0x3c5d3ae995d8a514,
      0x187cc]))) (.leaf 0x772baf58cec33)) (.fork (.fork (.leaf 0x669e2e7141)
      (.leaf 0x528a72936d62d311d38e0a2)) (.leaf 0x4f262e310a))) (.fork (.fork (.fork
      (.leaf 0x30cd60eaf3)
      (.leaf 0x5c3abc54b09c04dde6d925491b44c9fb6da66c6b14188ca2a06082dc13008e)) (.leaf
      (words [0xa094812070f6a0b9, 0x8dcc64629a8b9458, 0xfc9db4ebd74fb5a5, 0xbd44d6253120880b,
      0x8c9c54e0248d17e8, 0x315e3a57528e78d3, 0x3345876c225d2ae]))) (.fork (.fork
      (.leaf 0x29594a29b64451fd0b3b) (.leaf 0xea1)) (.leaf 0x9cacdb41580a3)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1446a21) (.leaf 0xbaad8aa7a504c7fe23211848b8))
      (.leaf 0x2c515d89253b1d42c8ea)) (.fork (.fork (.leaf 0x3a55ad2d5f)
      (.leaf 0x44058de9c606502d815a098)) (.leaf 0x1237881b1e98e0c5c))) (.fork (.fork (.fork
      (.leaf 0x413d03678f) (.leaf 0xb154dde25310a880bf29af8d7262327b91ea0c1)) (.leaf
      (words [0x8113df9d6c15e0a3, 0x91ec83624a99d408, 0xdbe2e1118880bf7d, 0x3c576e9834a39bcc,
      0xc]))) (.fork (.fork (.leaf 0x7e2e9ff4f5) (.leaf 0x2c3d4ae9b6c459fe6a0d))
      (.leaf 0x2d8d46e9bc)))) (.fork (.fork (.fork (.fork (.leaf 0x295f4ad) (.leaf
      (words [0xa204e323b110e110, 0x202ff37ed320d4e0, 0x2f247112988f442e, 0x14587abd15e7af15,
      0x62030fd74eb]))) (.leaf 0x647b0d56ccaf5)) (.fork (.fork (.leaf 0x4db622b10b)
      (.leaf 0x29e54a2)) (.leaf 0x53c901c7b4))) (.fork (.fork (.fork (.leaf 0x49a546a9f9)
      (.leaf 0x1878a6049aa27d13c88f44522151007e5bb91af8d5f6192d9938c7e3)) (.leaf
      (words [0x8c406583041720af, 0x8ccc5b629a8b927c, 0x6bdb48cbe64131b9, 0xb7c95e2551027633,
      0xb6a56cf2a78d38c9, 0x89750ba5576e9834, 0xcd161db0]))) (.fork (.fork
      (.leaf 0x33454f29e33c5997c93b) (.leaf 0x29f94ac923c8e9fb6e95)) (.leaf 0x66bd996c8c)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fdefeb)
      (.leaf 0x27a138a9c04dde6d925491b45ea2671297ed233416c08e)) (.leaf 0x2bcb25f92ac4ae23e099))
      (.fork (.fork (.leaf 0x528dd8eebd) (.leaf 0x2c3f37689931bd3f27bf))
      (.leaf 0x2c555d99263b3542e8ec))) (.fork (.fork (.fork (.leaf 0x44ad1ee8c5) (.leaf
      (words [0x9454a024f91988c2, 0x904c335cc29c145a, 0x2cdfdeebd6fbb6b9, 0x1457a2bc54fca5c5,
      0x5d46e2170eb]))) (.leaf 0xaecc9322191037fa31c188ea0f3e002dc15e0a3)) (.fork (.fork
      (.leaf 0x4e3a4747ab) (.leaf 0x442a200d7d6b9b11d3f00a2)) (.leaf 0x620c2200ca)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4de41720a5) (.leaf 0x899c4a5fb40c0))
      (.leaf 0x66bb3593d092b493a4991027eb3f51af8c504fc271d28a09b)) (.fork (.fork
      (.leaf 0x5c3e4bf255) (.leaf 0x26db24a8bd447e2370507f9acfd42c0b7)) (.leaf 0x4db1d78eb2)))
      (.fork (.fork (.fork (.leaf 0x668d726b61) (.leaf 0xaec528a6db129772bb218c8c5b))
      (.leaf 0x4435fc2d89)) (.fork (.leaf 0xcc063831998529c8)
      (.leaf 0x30f14a3880299d4187bf06a82dc1580a2))))))

/-- A part of `db8_81`. -/
def db8_81_33 : Bank ℕ :=
  .fork db8_81_31 db8_81_32

/-- A part of `db8_81`. -/
def db8_81_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x224110) (.leaf 0xb0f53ca94680e))
      (.leaf 0x2e995daa5736ad4447ca)) (.fork (.fork (.leaf 0x44ad8f6c49) (.leaf 0x2eab129))
      (.leaf 0x9c544a623f1197ed36913920c3))) (.fork (.fork (.fork (.leaf 0x62042220cb)
      (.leaf 0x57629473809bbc95227d13388fc401fbefdb7e5369188e9f906082d8146099))
      (.leaf 0x1878b0f576a6db2618b84405fbed7563831214cea1950620441720af)) (.fork (.fork
      (.leaf 0x579671b379) (.leaf 0xa574db653cfdf7eda7c138c11005b028c13208e))
      (.leaf 0x57be27f11e)))) (.fork (.fork (.fork (.fork (.leaf 0x228313f)
      (.leaf 0x125492144a5fb4fd547aa2e02200c1)) (.leaf 0x9c0c435f9a0c1)) (.fork (.fork
      (.leaf 0x44d6012fcd) (.leaf 0x587ebb3500a5149322fd1787f9285d03c81c3c6830416c0ad))
      (.leaf 0x44013f09f1))) (.fork (.fork (.fork (.leaf 0x334293d)
      (.leaf 0x53069613949bbc4a5fde0c0)) (.leaf
      (words [0x10a74f271c14a08f, 0x47b13c899c4a623d, 0xf1a71d36d928491a, 0xa65c56bd15e2a5e4,
      0x61e30e974eb]))) (.fork (.fork (.leaf 0x187c95045d1988811)
      (.leaf 0xaf2cdb137a8914079efc20e08e)) (.leaf 0x5c6e4d7254))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x18eac6f)
      (.leaf 0x5c6abdd5d99bbc95246d13e894c452098ffc764311d67ca164e323211700a3))
      (.leaf 0x3f29d3cd7262327b9184091)) (.fork (.fork (.leaf 0x4e35b62d89) (.leaf 0x18de0a3))
      (.leaf 0xa584e2a4ab24789fc4a41800b7))) (.fork (.fork (.fork (.leaf 0x5d5d0367cb)
      (.leaf 0x4dde26712988a31918a0a174f71ed4f1a0b6)) (.leaf 0x14fd9c0314588ca2250c283d4049f0))
      (.fork (.fork (.leaf 0x6126e3b715) (.leaf 0x5d5420e0b7)) (.leaf 0x45ed4e09f1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2e2770f) (.leaf 0x136c7ef31958b4b3a5069ed41aa0ad))
      (.leaf 0x92ab1ed8a29f9)) (.fork (.fork (.leaf 0x610e287133)
      (.leaf 0x528a6ef36d923c8e2214fef7ef283015a0a2)) (.leaf 0x31052a58bd37d9994819))) (.fork
      (.fork (.fork (.leaf 0x5d5d4e6a23) (.leaf 0x4dde252c51))
      (.leaf 0x1713b8857664ad23c894bf31b4cd7462423a8f7e7b1)) (.fork (.fork
      (.leaf 0xec875a3a81d2cb07) (.leaf 0x171b7f731e96560d5)) (.leaf 0xb0f53ce9440b6)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13929c7)
      (.leaf 0x294724a921447a22cff37f7271816e0ac)) (.leaf 0x22f8ea1)) (.fork (.fork
      (.leaf 0x5d5d996c7b) (.leaf 0x49358de9ee))
      (.leaf 0x58b271d38a9c0ca8248f1297ea31b98b8a0e50127181860a3))) (.fork (.fork (.fork
      (.leaf 0x3b9cfbe785)
      (.leaf 0x66bae2570eaec52ce9594a29e94db249924688fc459fe4a704e3a334f6a0b6)) (.leaf 0x1744b2a))
      (.fork (.fork (.leaf 0x5d5e9ff4af) (.leaf 0x2e3713f)) (.leaf 0x52be4a9243)))) (.fork (.fork
      (.fork (.fork (.leaf 0x9e64f2a7913c6)
      (.leaf 0xba75766499140899c4a5fbefda6d731c18dec5b51027182200b7)) (.leaf 0x4dbdd6ac5d)) (.fork
      (.fork (.leaf 0x48de217101) (.leaf 0xa795289f969c7)) (.leaf 0x49514408f4))) (.fork (.fork
      (.fork (.leaf 0x44fd46e9f1) (.leaf
      (words [0xec6750b6918f00c0, 0x27913288f4429ff8, 0xe567032558bc4502, 0xf757b2bc95e2aec4,
      0x82c40611b089628a, 0x66bb3598])))
      (.leaf 0xa7e491a2f517889ec4aa237118772ba81ae6c6550627c0132091)) (.fork (.fork
      (.leaf 0x171aa574e098f48f5) (.leaf 0x3fcdfb60a2)) (.leaf 0x4e50fbe7ad))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1dceee5) (.leaf
      (words [0xa0c4a224112048ec, 0x28113e894bf698f0, 0xe024d52468bd45e2, 0xf1d3ca9734a39c84,
      0x7ac3b5d56be55eea, 0xcd762030fd8]))) (.leaf 0x5ab2c915f8af2)) (.fork (.fork
      (.leaf 0x45bde2ee9f) (.leaf 0x52898dec64)) (.leaf 0xa584e2a48f129881acad3920a3))) (.fork
      (.fork (.fork (.leaf 0x3fcd1d68b9)
      (.leaf 0x5d369473c89bbc95247116e8803ff1fb6c6e510a8581800b6))
      (.leaf 0x61e29e7170881a99c15a0a5)) (.fork (.fork (.leaf 0xb585932bf95e8767)
      (.leaf 0x9c0cdb24ab1017ebbac942c08f)) (.leaf 0x35c988cc28)))) (.fork (.fork (.fork (.fork
      (.leaf 0x490c15e09b) (.leaf 0x2719133804030016c08f)) (.leaf 0x30416e0a3)) (.fork (.fork
      (.leaf 0x53d653b243) (.leaf 0x49558f2a21)) (.leaf 0x4025dbae94))) (.fork (.fork (.fork
      (.leaf 0x52f56bab3f) (.leaf 0x2be15eeaf452ce72126f928c91a23f10a7edba7988cb59))
      (.leaf 0x44ae206091)) (.fork (.leaf 0x2ea96289e845e2098ba3) (.leaf 0x772baf58c8c33))))))

/-- A part of `db8_81`. -/
def db8_81_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1110886) (.leaf 0x44a220008e))
      (.leaf 0x8183e41e14eb4750)) (.fork (.fork (.leaf 0x4e5d91ec5d) (.leaf 0x15d9928bb1d42e8ec))
      (.leaf 0x334b5d992144a5fdca034e484241860a4))) (.fork (.fork (.fork (.leaf 0x285cf7e75b)
      (.leaf 0x2bdd4b6a51cdde26711f880bf2988ca2a4f7230813008e)) (.leaf 0x174caed52b94447ca)) (.fork
      (.fork (.leaf 0x62167ab38f) (.leaf 0x295f117)) (.leaf 0x4e01440a05)))) (.fork (.fork (.fork
      (.fork (.leaf 0x24c125e) (.leaf 0x2bb13d292a45ea25311e880c139ffaa16))
      (.leaf 0x13d29e848f5408a02)) (.fork (.fork (.leaf 0x52bdffefeb) (.leaf 0x14f2a514955f96c47))
      (.leaf 0x61feea9713))) (.fork (.fork (.fork (.leaf 0x31ed4469c9)
      (.leaf 0x2bb125491b4401fa8a20)) (.leaf 0x15eeaf649be4a2dbc6dc2d81656aff)) (.fork (.fork
      (.leaf 0x10107f43f79d288b9)
      (.leaf 0x6202e1d628a5952c27a123891b445a2171018273fbd42e9f84fa23d016e08e))
      (.leaf 0x5300fbe7b4))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x36a9b4cda4)
      (.leaf 0x1254894c405fb4dae6d3acac1820a3)) (.leaf 0x2090f1c6622e61280109)) (.fork (.fork
      (.leaf 0x3342db9) (.leaf
      (words [0x8183d59d901aa0b7, 0x850b2457926f5198, 0xa79bf0da66b9b1bd, 0x52497a278fef76d3,
      0x18b1657c69f94a29, 0x2ea97]))) (.leaf 0x296138a923c4a41800b7))) (.fork (.fork (.fork
      (.leaf 0x29cd28e889) (.leaf 0x26ef133894a88542c0b6))
      (.leaf 0x2bb74f3920c40dae8cc1533a88415a0a5)) (.fork (.fork (.leaf 0x669f0f784b)
      (.leaf 0x2eab255)) (.leaf 0x125592648e2202fd6)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19a8cd366933459a0) (.leaf 0x1754894bf681800b7)) (.leaf 0x576e78f1297ffa7c016e0a3))
      (.fork (.fork (.leaf 0x7e1e2ff171)
      (.leaf 0x61f6e9974aaf44e422671007eb3f2db5cda46c3311d6b878d)) (.leaf 0x44c9904c46))) (.fork
      (.fork (.fork (.leaf 0x36c56b2aff) (.leaf 0xaf857ba95d4a29c0c9458dea044e3830016e099))
      (.leaf 0x58aebb60b9)) (.fork (.fork (.leaf 0x2e315ec9ca44f2020b61) (.leaf 0xa2d))
      (.leaf 0x161ea57528e78d36d8b74459fe67c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15eaaf3) (.leaf 0x9c5491e252fda59583041580a3)) (.leaf 0x31057109303b75458900))
      (.fork (.fork (.leaf 0x3ff5b4ad69) (.leaf 0x24ab11f880b1bc15808e))
      (.leaf 0x2961380925491e27f129885c40d3920c3))) (.fork (.fork (.fork (.leaf 0x271e7b1)
      (.leaf 0x1377923c4a41820b6)) (.leaf 0x2bd94a29bb3b1941e9c7)) (.fork (.fork
      (.leaf 0x61dec3f5e3) (.leaf
      (words [0x8c340e1f802200c1, 0x994c8c62330c9288, 0x405e3adf66fab6e1, 0x59c9a24bd17a88c4,
      0x1710a]))) (.leaf 0x3a51ad0d5e)))) (.fork (.fork (.fork (.fork (.leaf 0x29eb4f3)
      (.leaf 0x1755a57528a7a5381952440209cfd56b4311d440a054fca510180099)) (.leaf 0x894c405b4ed73))
      (.fork (.fork (.leaf 0x52b6253115)
      (.leaf 0x14a28b7c4ce23d04578b3b35994c47533285d3dc93e4762038f7c0b7))
      (.leaf 0x3fcdd90c7050ba3b0f7e0b7))) (.fork (.fork (.fork (.leaf 0x4f1d4cea03)
      (.leaf 0x272b254923c8ea47113e7edbb91d8cc51))
      (.leaf 0x94e4932485238899c40db78c8d62928e9468a2d)) (.fork (.fork (.leaf 0x19b2a814f5999c947)
      (.leaf 0x22020a3)) (.leaf 0x7e2d28893d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2093043) (.leaf 0x4979af8c50)) (.leaf 0x1bf4daa)) (.fork (.fork (.leaf 0x2e26edf)
      (.leaf 0x637b1181aa0b7)) (.leaf 0x579671b376))) (.fork (.fork (.fork (.leaf 0x4a9528a8cd)
      (.leaf 0x4dde4bf255894b33d4420c0))
      (.leaf 0x14ae9c0c93248512888f4452200a164f71f28f1e75b088830c13608f)) (.fork (.fork
      (.leaf 0x15e492644818e07bf) (.leaf 0x136c92ab16d4040b6)) (.leaf 0x2e7d036764)))) (.fork
      (.fork (.fork (.fork (.leaf 0x52e419a0af) (.leaf
      (words [0x7e33c6835019608e, 0x44293e49e240501c, 0x691b1ac50533a8b9, 0x4e45e2236f1a6d7b,
      0xf29e84e0254b29e9, 0x1881c3edc4abc74]))) (.leaf
      (words [0xb2b533a7e527c75b, 0x27912b6fc35fd8ea, 0xe0a4ab25091ec50a, 0x1558a295d3c89e34,
      0x1755b]))) (.fork (.fork (.leaf 0x61fe54b261) (.leaf
      (words [0xa3a5021f2015a0a3, 0xb10d736b431e18b6, 0x952498fdf6fdb6e1, 0x8cdc3abdd5ec9bb4,
      0xb]))) (.leaf 0x36b9904c28))) (.fork (.fork (.fork (.leaf 0x36958f2c29)
      (.leaf 0x2a0136d8be44a6236a02)) (.leaf 0x33659aecd666aa7ad17a8bc450e236cce)) (.fork
      (.leaf 0x4121fdcd6b) (.leaf 0x4dda23cc71))))))

/-- A part of `db8_81`. -/
def db8_81_36 : Bank ℕ :=
  .fork db8_81_34 db8_81_35

/-- A part of `db8_81`. -/
def db8_81_37 : Bank ℕ :=
  .fork db8_81_33 db8_81_36

/-- A part of `db8_81`. -/
def db8_81_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1840c0) (.leaf 0x64630c96ccaf2))
      (.leaf 0x2e995daa5736954447ca)) (.fork (.fork (.leaf 0x440d8a6c49) (.leaf 0x4db6253100))
      (.leaf 0x52c2230b3e))) (.fork (.fork (.fork (.leaf 0x5d5c2260c3) (.leaf 0xa51cdde6d8ec7))
      (.leaf 0xaf152b294b36f91c48d9988cbe63831214309ee3e0030416e091)) (.fork (.fork
      (.leaf 0x530e72f36f)
      (.leaf 0x58ba7292509233fc9fbefdb7eb3b3199ecca62d2cfd28a8f4461044014608e))
      (.leaf 0x51b28354089c7)))) (.fork (.fork (.fork (.fork (.leaf 0x2255128)
      (.leaf 0x26ef25492545c226711e8804021ffaff36d728853e08f5065030416e0a2))
      (.leaf 0x2eab6299eb4f5014a09a)) (.fork (.fork (.leaf 0x4435fc2fcd)
      (.leaf 0x528a7013779b6c5e2200fde76f3619ae6c5a623ae896b8a2c4e320701820ad))
      (.leaf 0x7feb6951ea8b8))) (.fork (.fork (.fork (.leaf 0x3092905)
      (.leaf 0x1713a79cf327293819bbc97e4ab10a7f9bb218f6a204fc044416e08f)) (.leaf
      (words [0xb26584a044f1e765, 0xad4cc165f2e616b0, 0xa6a2530087e63a55, 0x3c5d3ae99713a5ec,
      0xc]))) (.fork (.fork (.leaf 0x308926889e36e19187e3)
      (.leaf 0x2e1d3c89e3491a4811016c335c98e0c5a614233014608e)) (.leaf 0x4e35dbaeb2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x18a4c50)
      (.leaf 0x5d3a9594a39c54e02481129880c019fe4ec8763319588e9c7478a3a816c0ad))
      (.leaf 0x61930a15e49c6)) (.fork (.fork (.leaf 0x4985b62d7f)
      (.leaf 0x2a053d689fc405bf6dbc6dc31e188e9c6)) (.leaf 0xa584e2a49724789fc4a41800b7))) (.fork
      (.fork (.fork (.leaf 0x58ad0367c1) (.leaf 0x4e566ef133894bacdb5c0b6))
      (.leaf 0x61e29e924a8b84409892a67)) (.fork (.fork (.leaf 0x7e1ec5b621)
      (.leaf 0xcd15d2ac5161eaf652ba7033769b6c9562e116e8a044f18f29f4)) (.leaf 0x4dd9d92eb2))))
      (.fork (.fork (.fork (.fork (.leaf 0x2c57629) (.leaf 0x24ab1297ed030016e0a3))
      (.leaf 0x4dda6d912088b440d8b6c514e39ea8146091)) (.fork (.fork (.leaf 0x5c6627b129)
      (.leaf 0x171eaf9450a02cb66)) (.leaf 0x32c13208f))) (.fork (.fork (.fork (.leaf 0x58ad4e6a19)
      (.leaf 0x15e4af14f2671adaf51628a81960a2)) (.leaf 0x2e215e4899c435f96d89)) (.fork (.fork
      (.leaf 0x31f98e8af5) (.leaf 0x13d1)) (.leaf 0x66969e54c0)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x127a93b) (.leaf 0x14b09c64e2a25311f88cc42a01afef464030414608e))
      (.leaf 0x104c7fe3f51d2e8b8)) (.fork (.fork (.leaf 0x58bd99ec75) (.leaf
      (words [0xc6f632a88142e0b7, 0x22d10b880bfcdd90, 0xa6a4bd255926c4ca, 0x3cd3f29594a29c0c,
      0xc]))) (.leaf 0x576697938a9c0491e27d1297f72ca938c0c0))) (.fork (.fork (.fork
      (.leaf 0x3a5cf1e785) (.leaf 0x9eb4f42700a05)) (.leaf
      (words [0x7ca3da030415e0a3, 0xb4cc7a5062071022, 0x48222d114880b6c5, 0x2fc95e49917a8b84,
      0xa60d2b278d2a59, 0x5d878c3b5886bb55, 0x33]))) (.fork (.fork (.leaf 0x5c4e97b4b1)
      (.leaf 0x2bdd3777f93a558e07be)) (.leaf 0xaf2493223ec70)))) (.fork (.fork (.fork (.fork
      (.leaf 0x271b38b) (.leaf 0x11298803ff1fb4dab6232880f92110)) (.leaf 0x576623e0b7)) (.fork
      (.fork (.leaf 0x612e02f00d) (.leaf 0x15d9a795289f969c6)) (.leaf 0x4951b4ed7c))) (.fork (.fork
      (.fork (.leaf 0x445d41e9f1) (.leaf 0x4dde4ab1296d5b1ed3f00c0))
      (.leaf 0x4dbe23cebe759b6258c8c5b3df835416e0af)) (.fork (.fork (.leaf 0x2be08eb)
      (.leaf 0xa584e2a49d2388803fa1904c4750b9eb0144099)) (.leaf 0x49adb76d7c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1d7eebd) (.leaf 0x4f4671938a92a44a620304e6d331e81820a3))
      (.leaf 0x4a824a1246)) (.fork (.fork (.leaf 0x4435d6aea1) (.leaf 0x161fa5131bd8c89bd))
      (.leaf 0xa584e2a48f12988a271c15a0a3))) (.fork (.fork (.fork (.leaf 0x1dbe905)
      (.leaf 0x112988f4451ae6c71623a85818008f)) (.leaf 0x9bbb1bd42ea05)) (.fork (.fork
      (.leaf 0x28c13e875b) (.leaf 0x4db1faca20)) (.leaf 0x445dd78ea1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x44fc1ae091) (.leaf 0x15d9a57497e23d1006413195864c28510a7b818008f))
      (.leaf 0x1878c3b490a2dd13588f445988ec295079d6c146091)) (.fork (.fork (.leaf 0x529649b243)
      (.leaf 0x5d5694408f)) (.leaf 0x3c6501c782))) (.fork (.fork (.fork (.leaf 0x49a56c2b25)
      (.leaf 0xfdf74ab6e1ad2c28)) (.leaf 0x2ea174aaedd28dfe4ec66c631b8f7c0b9)) (.fork
      (.leaf 0x2ead62a9e945ea09cb9d) (.leaf 0x1255894b6998f47c9))))))

/-- A part of `db8_81`. -/
def db8_81_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfbe7dd)
      (.leaf 0xcd14f1a2df11f74fb314f7c7b5)) (.leaf 0x3f0cdf9)) (.fork (.fork (.leaf 0x4dbd8cec5d)
      (.leaf
      (words [0xa2050b27d138c8f4, 0xad0c6562d311d850, 0xfcdfbcea174f3619, 0x26450226510b8803,
      0xaf257669453819]))) (.leaf 0x4db5fdcfdf501a72415e0a3))) (.fork (.fork (.fork
      (.leaf 0x24f5022753) (.leaf
      (words [0xb9d5b12c915e4a2a, 0x27d13376f36f1b72, 0xe564d125e928c502, 0xf7579ebc94c1a5d4,
      0x44c215c42e1d5f1a, 0x66b33498])))
      (.leaf 0x61e2c435e2aedd3ce2e0e976bab1214309ee4089ed4144091)) (.fork (.fork
      (.leaf 0x61ee79b38f) (.leaf 0x18e8c70)) (.leaf 0x4935fe4fd7)))) (.fork (.fork (.fork (.fork
      (.leaf 0x249b24b) (.leaf 0x4e324a924a8bd44ce25311e880c021f9408e)) (.leaf 0x1f24f7e75b))
      (.fork (.fork (.leaf 0x4e5e026fe1) (.leaf 0x310d5e5a5e528a6db23a899442a00cfde6d7b62165608f))
      (.leaf 0x35a11708a4))) (.fork (.fork (.fork (.leaf 0x314d3f69c9) (.leaf
      (words [0x9f94668444194099, 0x8f0c65623ac99418, 0x47a200fd6772b235, 0x6052b24d52689204,
      0x66bb359878a]))) (.leaf 0xa7ad29416e0af)) (.fork (.fork (.leaf 0xb6259d2c215e8893)
      (.leaf 0x24a8ffd)) (.leaf 0x4a7e47ad8c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ad6d69) (.leaf 0x4db01aa0a3)) (.leaf 0x2018ee05ae28c12080cd)) (.fork (.fork
      (.leaf 0x610db7edb1) (.leaf 0x2c3d5f1a79baf591ac6f6323169866a204439eaceb40d5))
      (.leaf 0x124789f44a6206b3f4e3830c16e0a3))) (.fork (.fork (.fork (.leaf 0x285d1d6887)
      (.leaf 0x62db11d440a16)) (.leaf 0x660ae614cea34506280911275d)) (.fork (.fork
      (.leaf 0x66beeaf71b) (.leaf 0x5d56c3f133)) (.leaf 0x48e5fbcfd7)))) (.fork (.fork (.fork
      (.fork (.leaf 0x30fb877) (.leaf
      (words [0x8c43ad030016e08f, 0x8f0c6e623a7c13dc, 0xb25d40dfa6fc3321, 0x23447a200fda7e5b,
      0x54b89d28a7192559, 0x17]))) (.leaf 0x13cb5ca24f9278891)) (.fork (.fork (.leaf 0x66be2f713f)
      (.leaf 0xa514db223d114772311d38c0a2)) (.leaf 0x4dd9fe4fde))) (.fork (.fork (.fork
      (.leaf 0x323d6c6af5) (.leaf 0x9bbc4a588ca21)) (.leaf 0x2252c6e63231718909ef)) (.fork (.fork
      (.leaf 0x1714af44e42018b57) (.leaf 0xc83)) (.leaf 0x576278f1297fe27c016e0a3)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1476a35) (.leaf 0x225304e7febf29b4e8c5))
      (.leaf 0x2c515d89253b3542c8ea)) (.fork (.fork (.leaf 0x3b95b72d5f)
      (.leaf 0xba85d2aa054b2a584f1a70137691b447e22d10b5959ea81580a3))
      (.leaf 0x576e96138a925491e27f129881a81538c0c3))) (.fork (.fork (.fork (.leaf 0x24da7e3)
      (.leaf
      (words [0xfdb6c6b11c14608e, 0x47123688fc429fd4, 0x28a6d9250926491a, 0x8758aac515d8a565,
      0x171eb]))) (.leaf 0x2bb74a39bbbf8415e0a3)) (.fork (.fork (.leaf 0x5d5ec575db) (.leaf
      (words [0xa0540784401820b6, 0xb54c5b623a99d42c, 0x121f96f167633af5, 0xcac9522e91408994,
      0x57c2bb14f29]))) (.leaf 0x23d0f96750)))) (.fork (.fork (.fork (.fork (.leaf 0x29774b7)
      (.leaf 0x11327eab11c13208e)) (.leaf 0xaecce0e6f310d)) (.fork (.fork (.leaf 0x4e5627b10b)
      (.leaf 0x44781960b7)) (.leaf 0x14b892144598ca7b4))) (.fork (.fork (.fork (.leaf 0x4ddd42ea03)
      (.leaf 0x31052a58bd37d999481c)) (.leaf 0x5d2a9833779b7c4f226712088b3f81918c6650b9f04f1a0d5))
      (.fork (.fork (.leaf 0x33454f29e33c5997c941)
      (.leaf 0x61da54b26a926492a48d24291e48ea46cfdb7e53b218b60a3)) (.leaf 0x57bddc8ec9))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x201b009) (.leaf 0x19b2cd766b27ad17a8bc450e236cce))
      (.leaf 0x9bf448a068f94751)) (.fork (.fork (.leaf 0x578ddb6ec7)
      (.leaf 0x8bc3acdd42d726b4b1bd1840b7)) (.leaf 0x187caf452f1b5ca30))) (.fork (.fork (.fork
      (.leaf 0x492d1d68cd) (.leaf 0x4dde4bf255899c4a54420c0)) (.leaf 0x61e29e9170881a99c16e0a3))
      (.fork (.fork (.leaf 0x9c848f1b187b1) (.leaf 0x9b6495416c08f)) (.leaf 0x497a265100)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4f242120a5) (.leaf 0x57662520c1))
      (.leaf 0xc3c497e4ab24d8b844d623f1016d7a8b14329f9)) (.fork (.fork (.leaf 0x610e4df25f)
      (.leaf 0x9bb495014608f)) (.leaf 0x31052a58bd37d999481b))) (.fork (.fork (.fork
      (.leaf 0x357d866c29) (.leaf 0x15d89b644a58f69f1)) (.leaf 0xb8dce567020a3)) (.fork
      (.leaf 0xf167633af1ac2782) (.leaf 0x4dda23cff2))))))

/-- A part of `db8_81`. -/
def db8_81_40 : Bank ℕ :=
  .fork db8_81_38 db8_81_39

/-- A part of `db8_81`. -/
def db8_81_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf08782) (.leaf 0x19a2a793c59b18cbe))
      (.leaf 0x33455eca6036e54687dc)) (.fork (.fork (.leaf 0x48dd8b6c51) (.leaf
      (words [0x7ac08884181aa0b7, 0x850a3a51b27d11fc, 0x5f1904c5a628b11d, 0x4f37edb5eda56c33,
      0xde7edbb95dbcebc7, 0xfb14088b442e200f, 0xda7a73819b6c9462, 0x61f6c5f5eea5d52])))
      (.leaf 0x14ad9c1a8d140a9c6))) (.fork (.fork (.fork (.leaf 0x66bc2260d7)
      (.leaf 0x2947377894c4001820b6))
      (.leaf 0x1878b10d76a6f336c930c5c2202fff6bab1214ce8113ad82e415e0a3)) (.fork (.fork
      (.leaf 0x5c4671b383) (.leaf 0x8eb45c1f28f7e7ac)) (.leaf 0x36ed918c28)))) (.fork (.fork (.fork
      (.fork (.leaf 0x22eb171) (.leaf 0x27913959bbcdb5fbca04))
      (.leaf 0x925447d42ca04475030416e09b)) (.fork (.fork (.leaf 0x491dfdefdb) (.leaf
      (words [0x93e4812308f7c78d, 0x64ca66517285d41a, 0xb95d78d72623ad5d, 0xca4dde2f911e8803,
      0x5c4ac594a29]))) (.leaf 0x92aa3d1198886))) (.fork (.fork (.fork (.leaf 0x7e1d28e941)
      (.leaf 0x2c554fea79c9a24ab24c91b299d4409c74a024f910e81f)) (.leaf 0xaeca85cf9c7bf)) (.fork
      (.fork (.leaf 0x31012a48bc37d199081f) (.leaf 0x4f1a6d808e)) (.leaf 0xb9459d2bf537a765)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x191cc8c)
      (.leaf 0x13d09c54e026ef36c91b4429fbec71)) (.leaf 0x3f81d68d8862e2810f580a3)) (.fork (.fork
      (.leaf 0x2a02dfb) (.leaf 0x637b19138e0b7)) (.leaf 0x13918a044fa2531196d5a8c418608f))) (.fork
      (.fork (.fork (.leaf 0x30fe81f) (.leaf 0x1377899c4a5b5cc6462da85919a0b6))
      (.leaf 0x1710af24e32269008)) (.fork (.fork (.leaf 0x61f6ea3715) (.leaf 0x1755899445d8f00b7))
      (.leaf 0x58ae54924d)))) (.fork (.fork (.fork (.fork (.leaf 0x2e3b71b)
      (.leaf 0x2eab6289c0c9562f0ffc6d231e0f900c0)) (.leaf 0x49562f0cc85abac915fa9bc47ba33512081f))
      (.fork (.fork (.leaf 0x62062f3133) (.leaf
      (words [0x9c749f23c4f1a0a2, 0x8cac5a614a85d3dc, 0x42a200ffd7f7b631, 0x4d497e48d174899c,
      0xe29c64dde6db29c9, 0xa174eb8dd7cebc95, 0xc3bdd52e]))) (.leaf 0x44a2214fca))) (.fork (.fork
      (.fork (.leaf 0x66854cea3b) (.leaf 0x92fb20d8a0a2b))
      (.leaf 0x2e214c19b7c4f226b129633a8101aa0c3)) (.fork (.fork (.leaf 0x24a924a91b4401fa8b27)
      (.leaf 0x9e631ed8b68f5)) (.leaf 0xb145761fe6ec863da85cf7e0b7)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x140aa03) (.leaf 0x4e526d80d5)) (.leaf 0x13d29c148e1d6aa04))
      (.fork (.fork (.leaf 0x61fd99ec85) (.leaf 0x124c88f440588c0b7)) (.leaf
      (words [0xb7057829413208f, 0x2431034e4835419a, 0xdde4dd2428be44fa, 0x8f5c62c595eea574,
      0xb])))) (.fork (.fork (.fork (.leaf 0x3fd4f8278f) (.leaf 0x11298854405f94d724e323d01820a3))
      (.leaf 0xbaaca964ae945)) (.fork (.fork (.leaf 0x621ea074bd) (.leaf 0x9bb3b1dd640ad))
      (.leaf 0x23b4f7c750)))) (.fork (.fork (.fork (.fork (.leaf 0x27ab3d1)
      (.leaf 0x894c401ff8fda6d33119440110)) (.leaf 0xb8c52b2700c78)) (.fork (.fork
      (.leaf 0x497e267101) (.leaf 0x2e2170eb0fd7629673c892a45c2234ffd59fa85d4089f0))
      (.leaf 0x58794cca16))) (.fork (.fork (.fork (.leaf 0x490541a9f9)
      (.leaf 0x1878c3b5d32e95710b8757babd95e8a514db246efdb63a31b988e905))
      (.leaf 0x2bb54a39b7c8da2dd13c899c4a622910a881bad18b80a3)) (.fork (.fork
      (.leaf 0x30894b69c53b69904901) (.leaf 0xfe9)) (.leaf 0x4e5146ea05))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3f69facfd4) (.leaf
      (words [0x94446684401820b6, 0xd7ae9f6d331913e0, 0x8e22671297febf69, 0xc84e2a6ef26a92a4,
      0x31015ee9]))) (.leaf 0x1f94e9e6b931193dc8c2)) (.fork (.fork (.leaf 0x4dbdd7eeb5)
      (.leaf 0x44c98dea0d4fc2334f5675b)) (.leaf 0x1fb4b2a))) (.fork (.fork (.fork
      (.leaf 0x413528a8b9) (.leaf 0x22651007e5ba813e08c4))
      (.leaf 0xba85d322e11295ca299d4469c64a0a31110c75a)) (.fork (.fork (.leaf 0x10067ea3f29ad078d)
      (.leaf 0x9c0cdb24ab101)) (.leaf 0x15e588f82d8144099)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49ac1ae09b) (.leaf 0x11297ed31958b60c0)) (.leaf 0xa51830415e08f)) (.fork (.fork
      (.leaf 0x57c64df24f) (.leaf 0x52c66db116)) (.leaf 0x93a475229110c750))) (.fork (.fork (.fork
      (.leaf 0x61156c2b57) (.leaf 0xb0f528a6ecff376431b98c80b7))
      (.leaf 0xc25dd46e3b710b8757ce966a3b)) (.fork (.leaf 0x93a475229d10c750)
      (.leaf 0xd8c5ca24f9278891))))))

/-- A part of `db8_81`. -/
def db8_81_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x23211888c2) (.leaf 0xb8dce066d80a3))
      (.leaf 0x2e89654b09)) (.fork (.fork (.leaf 0x52dd906c65) (.leaf 0x926b1bd8a09f8))
      (.leaf 0x493a474b2a))) (.fork (.fork (.fork (.leaf 0x2c1cf06765)
      (.leaf 0x30ed74aa51cf1a6d924289944a62151017f93b198dcc464f8830416c098))
      (.leaf 0xa7e52b2480a0c)) (.fork (.fork (.leaf 0x66be7a7397) (.leaf 0x24a9100))
      (.leaf 0x576225111e)))) (.fork (.fork (.fork (.fork (.leaf 0x9504a7a53929a)
      (.leaf 0xaecc95625304e7fe04401800b6)) (.leaf 0xa57a88cf9675b)) (.fork (.fork
      (.leaf 0x578e00eff3) (.leaf
      (words [0xd5065830416c0a2, 0xb4cd685ab27e0eb4, 0x95223cffd76f36bd, 0x144e026db26892f4,
      0x2ea970eb]))) (.leaf 0x3f1562aa7f37ed4e281a))) (.fork (.fork (.fork (.leaf 0x332d4e69c9)
      (.leaf
      (words [0x7ca3d502dc14408f, 0x4049c7466a21d034, 0x1ed6b8a7150ba815, 0xf9bf79dbcec87633,
      0x7c8bc447a2151007, 0x453d69e84e565491, 0xb8857629]))) (.leaf 0xa8152926dd2509234459fb6b3f))
      (.fork (.fork (.leaf 0x45022308c3) (.leaf 0xa57c405fe60a2)) (.leaf 0x4a912888cc))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1b7edb9) (.leaf
      (words [0x8c9083032c1820a3, 0x8f0c7163729c5454, 0x4ca252fda76f3b19, 0xeb4a964bd2468bc4,
      0x8cfc35d52e2162c9, 0x1f]))) (.leaf 0x3b95d7aeb3)) (.fork (.fork (.leaf 0x3f1adfb)
      (.leaf 0x528a728c6f4a2a3d110c0b7))
      (.leaf 0x29fb3d2937490225304c82133218c8c5c629aca822610706182e415e099))) (.fork (.fork (.fork
      (.leaf 0x2e7528a891) (.leaf 0x2bdd4a39bbbfc98e0a17)) (.leaf
      (words [0x11106a82dc14a090, 0x446a0f504a3d4f62, 0x1958b4c4761930a1, 0xf7bb9db0cd6b6373,
      0x1e885440dffeff37, 0x17189bbc95e26b1]))) (.fork (.fork (.leaf 0x7e370ff877)
      (.leaf 0x9c0cdb1d66a20)) (.leaf 0x61e6c3d5e5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1f8efc67e2bf11f86) (.leaf 0x2e274a29e64f19fe6ebc6d73621906c6462d23b016e0a2))
      (.leaf 0x6d23619ae4d68)) (.fork (.fork (.leaf 0x4dde497237) (.leaf 0x14a262d311c14408f))
      (.leaf 0x308d4b89c63b719068ff))) (.fork (.fork (.fork (.leaf 0x3b9d6c6b09)
      (.leaf 0xb1757629e74a3952c9522f51297593a7d8c8a0c50127c51d880f))
      (.leaf 0x668a9473c69cbcdbe28513c89ac4a5fe4ec66bab1b98b8a21506a7c020e0b9)) (.fork (.fork
      (.leaf 0xb65) (.leaf 0x138b))
      (.leaf 0x576694536c92ac92a25311e8803fc9fa8c5050ba71d1d80b6)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2cf9674b38) (.leaf 0x11297fe3f2db54d73)) (.leaf 0x19b2b8f49b9dcaa3a))
      (.fork (.fork (.leaf 0x440dafed75) (.leaf 0x880bf5df96d73))
      (.leaf 0xa7f52c27153819b7c91e25311e881b14d38c0c3))) (.fork (.fork (.fork (.leaf 0x528cf7e7b5)
      (.leaf 0x26ef254899c4a588c0b6)) (.leaf 0x2bc738e9bbc4aa204fcd3ae82dc14a08e)) (.fork (.fork
      (.leaf 0x6216c5f5e7) (.leaf 0x5b12ce960eaf3)) (.leaf 0x10087eb3f2dad278d)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2bb55d8) (.leaf 0x2549129628a3d11980c0)) (.leaf 0x14aca514db2228fe8))
      (.fork (.fork (.leaf 0x54062ff119) (.leaf 0xa514db623f115))
      (.leaf 0x44a2200ea54f723082220c0))) (.fork (.fork (.fork (.leaf 0x52dd456a0d)
      (.leaf 0x4f2272b377894bac98dec51)) (.leaf 0x14a39b7a88942e9f0)) (.fork (.fork
      (.leaf 0x8f64762311174891) (.leaf 0xfca)) (.leaf 0x5d3653b254))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x20a304f) (.leaf 0x1878af252e2719254899c4020109c6))
      (.leaf 0x8213fc9fd078c)) (.fork (.fork (.leaf 0x611ddceedd) (.leaf 0xc6f))
      (.leaf 0x528a6ec0b6))) (.fork (.fork (.fork (.leaf 0x2976905) (.leaf 0x4db18b4a05)) (.leaf
      (words [0x7ac06a82dc14a08f, 0x20a8ec466a044f80, 0x99d418a024f8271d, 0x60b1e18e0c485cc2,
      0x708a0bff1fe8da46, 0xdd25592748e22e91, 0x33594a59e34de26]))) (.fork (.fork
      (.leaf 0xb8a36a98fc7c9) (.leaf 0x136c628b0a415808e)) (.leaf 0x3f79d64e94)))) (.fork (.fork
      (.fork (.fork (.leaf 0x576c1860b9) (.leaf 0x14a39bbc4a6202c5a623a8841820b6))
      (.leaf 0x30f15eca52d28a71936e89ab6bd88ea184fa27b8f807aa3ae830416e091)) (.fork (.fork
      (.leaf 0x66a654326f) (.leaf 0x17559bb4951442098)) (.leaf 0x66bc2200d4))) (.fork (.fork (.fork
      (.leaf 0x3a85892c35) (.leaf
      (words [0xa3450ba3d51887e0, 0xd78dbb6afb315470, 0x94649912988dbb19, 0xf653027ad26a9344,
      0xcd95d42be15eea]))) (.leaf 0x9e6c9ba4a1246)) (.fork (.leaf 0x129c9264909afa9fa)
      (.leaf 0xb89b209864c28))))))

/-- A part of `db8_81`. -/
def db8_81_43 : Bank ℕ :=
  .fork db8_81_41 db8_81_42

/-- A part of `db8_81`. -/
def db8_81_44 : Bank ℕ :=
  .fork db8_81_40 db8_81_43

/-- A part of `db8_81`. -/
def db8_81_45 : Bank ℕ :=
  .fork db8_81_37 db8_81_44

/-- A part of `db8_81`. -/
def db8_81_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15c0ac) (.leaf 0x2eab3d28bd23d51da8b8))
      (.leaf 0x278d3769b636354047aa)) (.fork (.fork (.leaf 0x2092cc3) (.leaf 0xa514db6253101))
      (.leaf 0x76d3a79abcc32))) (.fork (.fork (.fork (.leaf 0x5c6c1ae0c3) (.leaf
      (words [0x9013d81eb41820b6, 0x852b665ae2831378, 0x6bd8e2c6e632316d, 0xb649a9fe4fdf7633,
      0x4eaec52da7153809, 0x335d7]))) (.leaf 0x5c62c55628aedd2b294510b766b1d51da0c1)) (.fork (.fork
      (.leaf 0x52be70736f) (.leaf 0x2eab37692a31e188ca21)) (.leaf 0x610e27b132)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2237117) (.leaf 0x138c92a492a2f5133894c47a2030087e5231118408e))
      (.leaf 0xaeca85cf967bf)) (.fork (.fork (.leaf 0x3f1af1d) (.leaf 0x528a71d38c9bbc401ae6c47))
      (.leaf 0x894447dffa0c0))) (.fork (.fork (.fork (.leaf 0x5d3527a8f7)
      (.leaf 0x2bc529a926490a2dd11e50ba7e4196098)) (.leaf 0x26db133804bf2dd42db1633b0a4f807b5))
      (.fork (.fork (.leaf 0x308d26a89f36e991c7df) (.leaf 0x14c19b635ccfbc08e))
      (.leaf 0x3fa9d7ac6559d2834f6a0ad))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1868c32)
      (.leaf 0x2e2161faec4e2a70136c926492a4851338043f7d38e8ea06502d814608e))
      (.leaf 0x3f1574c94e3c754d093c)) (.fork (.fork (.leaf 0x48e5b12d7f) (.leaf 0x88fc4058de0a2))
      (.leaf 0x296138a923c4a538c0c0))) (.fork (.fork (.fork (.leaf 0x57bcfbe7c1)
      (.leaf 0x272b37792ac4ce252eb364631698520b6))
      (.leaf 0x30f15db8b84409d90c6f62eb1254308113e0042416e0a5)) (.fork (.fork (.leaf 0x66cec5b5f1)
      (.leaf 0x5d564a80b6)) (.leaf 0x411527a8b8)))) (.fork (.fork (.fork (.fork (.leaf 0x2be75f1)
      (.leaf 0x899c4a623cfda7ea830016e0a3)) (.leaf 0x4dde6da0a3)) (.fork (.fork
      (.leaf 0x58a62f311f) (.leaf 0x1712b88528a6db29c926491a47b2388b8447e214ee562d28d938e0a2))
      (.leaf 0x493416c098))) (.fork (.fork (.fork (.leaf 0x57b546aa17)
      (.leaf 0x29593779b644a5d2ac51)) (.leaf 0x2286a08)) (.fork (.fork (.leaf 0xc7a6383171890af3)
      (.leaf 0x14ad)) (.leaf 0x610ddc8edb)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x12028ff) (.leaf 0x9c048e41820a2)) (.leaf 0x37e9b54d61)) (.fork (.fork
      (.leaf 0x57bd91ec71) (.leaf 0x49362e2c74065830416e08e))
      (.leaf 0x2bb33809214479fdcc5b5012724186091))) (.fork (.fork (.fork (.leaf 0x1b7e7e1)
      (.leaf 0xa51c4ca25310a880b6998f49f047a832c1820b6))
      (.leaf 0x61e2c433909c54de64d124c91cc8da2e1120880bf51af89f8481233102209b)) (.fork (.fork
      (.leaf 0x587e9e74a3) (.leaf 0x9b6288542e9f0)) (.leaf 0x44ca012fca)))) (.fork (.fork (.fork
      (.fork (.leaf 0x26f3377) (.leaf 0x2e9d5d99274932252fdf665316988c9c64761ef82200c0))
      (.leaf 0x209cfd647a23a91847cb)) (.fork (.fork (.leaf 0x5d3608afff)
      (.leaf 0x61dae9d74ab0fd7a2791390899412501c7cb)) (.leaf 0x1b18b99))) (.fork (.fork (.fork
      (.leaf 0x440d3f69f1) (.leaf 0x2e2162e92ac4a5d92ea06d731b93e08f545ca2941800a2))
      (.leaf 0x17509504a79e32d89)) (.fork (.fork (.leaf 0x126a92148e18a48cf) (.leaf
      (words [0x1110830328158098, 0x8eac50510283101e, 0x91a4831707ea35f1, 0x5ed2ba70329c926c,
      0xcd65c42e1d628a]))) (.leaf 0x4979904c50))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1d4aea1) (.leaf 0x58aa715377952495209cfdf638830414608e)) (.leaf 0x1fdcb3e)) (.fork
      (.fork (.leaf 0x404ddcee97) (.leaf 0x161fa5144c98dec64))
      (.leaf 0x14b09c5491e253114881a71c15a0a3))) (.fork (.fork (.fork (.leaf 0x36bd1fe8a5)
      (.leaf 0x540e71538089944a62371008293619440a1647a830014608f))
      (.leaf 0x30f15dba79c95a2e11035339f2415a0a5)) (.fork (.fork (.leaf 0x900467231114c753)
      (.leaf 0x9c0cdb1440a17)) (.leaf 0x7e2e9ff4f2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44ac186091) (.leaf 0x894bf681800b7))
      (.leaf 0xc3b529272138a9264482202fea7e6b1c1890c295151efc15e091)) (.fork (.fork
      (.leaf 0x4f3654323d) (.leaf 0x1754a514db220208f)) (.leaf 0xf167633af1abc782))) (.fork (.fork
      (.fork (.leaf 0x4905672b25) (.leaf 0x2bb117a894bac988ca20)) (.leaf
      (words [0xec86c4832c182091, 0x71d38a9bc44ce240, 0xc3ac435dba524e5e, 0x3b6112e9571ab8c5,
      0x19a2c]))) (.fork (.leaf 0xb97) (.leaf 0x88fc42db0ed68))))))

/-- A part of `db8_81`. -/
def db8_81_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1f38f947c8) (.leaf
      (words [0x7c83df1ea816c0a3, 0xfa8ec876331b8f9e, 0x93246d1298803ff1, 0xf457669473809bbc,
      0x1710a]))) (.leaf 0x1f8cb165401bea81c)) (.fork (.fork (.leaf 0x4a75982c53) (.leaf
      (words [0xb60579a8b10387e3, 0xdbcdf46de36e1744, 0x9aa4d125f928c5e1, 0xf757b297538e9524,
      0x1710a]))) (.leaf 0x540a78d3809bb48da23310b5011ea815e0a3))) (.fork (.fork (.fork
      (.leaf 0x23b4f82753) (.leaf
      (words [0xc295022408f9e0a3, 0xb78db86c4320d8b6, 0xdb24dd23a7efbb71, 0xd257ba9834b89ca4,
      0x19b2c]))) (.leaf 0xaedd296242d7562402b414a091)) (.fork (.fork (.leaf 0x610e72b391)
      (.leaf 0x11788803a953dc8c2)) (.leaf 0x3f1562aa7f37d54e281a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2487241) (.leaf 0x49524871297ed04401960c1)) (.leaf 0x16ccb3e)) (.fork (.fork
      (.leaf 0x4e05ffafdf) (.leaf 0xa513fc9fd27be)) (.leaf 0x31c542c9c6))) (.fork (.fork (.fork
      (.leaf 0x2e7d4e69bf) (.leaf
      (words [0x7ac3ad028813208f, 0x4cca1750227e5288, 0x8e22f117088036f1, 0xc0cdde4df24691d4,
      0x18b1557babd93949, 0x2e3d7]))) (.leaf 0xb0fc115fe67bf)) (.fork (.fork
      (.leaf 0xb6059c2c195e4891) (.leaf 0x4e51fd6fdf75e2718f1a75b)) (.leaf 0x2792d8c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x199eccd) (.leaf 0x5796946cbf50627e13e29c7))
      (.leaf 0x3ff1b48c7851023d0f900c3)) (.fork (.fork (.leaf 0x2e9edab)
      (.leaf 0x161ea79d2c1e34ebd6d531bd8c8c5a57924e903280f))
      (.leaf 0x5d327913789b74479fe6fee7e5aca94089ee))) (.fork (.fork (.fork (.leaf 0x26f5122887)
      (.leaf 0x26ef133894b6b942e0b6)) (.leaf 0x2c52ec950ba070f7e7b13ae830016e0a5)) (.fork (.fork
      (.leaf 0x669ee9f71d) (.leaf 0x2eab101)) (.leaf 0x4f4c2200a2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3097849) (.leaf 0x2ea91297ed1f201800b7)) (.leaf 0xb10cdddfe8ebf75ab1c11d80b7))
      (.fork (.fork (.leaf 0x66862e7143) (.leaf 0x26ee08e)) (.leaf 0x295d4a39b6c459fd4b3f))) (.fork
      (.fork (.fork (.leaf 0x3195672af3) (.leaf 0x5c6294538062d31194429c7)) (.leaf
      (words [0x90240e1f3c1720a3, 0x8c8c5c595a8b9408, 0xf81db4eb474fb5a5, 0x94c48222d1027f93,
      0x7e8bd44fa2791328, 0x473c69c54e026df1, 0x6ae31715b8753069, 0x668b0ed844ba55c]))) (.fork
      (.fork (.leaf 0x295d4a49b74459fd4b3f) (.leaf 0xd73)) (.leaf 0xaecce026ecfde)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1462a2d) (.leaf 0xa584e2a48f1298802cad38c0a3))
      (.leaf 0x2c515d89253b2542c8ea)) (.fork (.fork (.leaf 0x3acdb0ed5f)
      (.leaf 0x1255880b1bd42e08f)) (.leaf 0x126a92128153f69c9))) (.fork (.fork (.fork
      (.leaf 0x22fa81d) (.leaf 0xa51493223ea2a4e3841c1960b6))
      (.leaf 0x61e2bc55dba7e528e7213779b7c466202fdf624a8b1454a044fa1efc15e0a3)) (.fork (.fork
      (.leaf 0x5c6ebdf5db) (.leaf 0x5c3e7033779274405b4c8f4466a21c2200c1)) (.leaf 0x413d2888b8))))
      (.fork (.fork (.fork (.fork (.leaf 0x29674af) (.leaf 0x44ca252ffc7ed31194e0110))
      (.leaf 0x29a5432a0f)) (.fork (.fork (.leaf 0x4e0625310b) (.leaf 0x32318c8c5a))
      (.leaf 0x8b8447e22c9f0))) (.fork (.fork (.fork (.leaf 0x4a954e29f9)
      (.leaf 0x528a6d91147f42cfc1820a2))
      (.leaf 0x17189c04dbe27912988a4429fc0fcd75a35d58cac5c510a864f580a3)) (.fork (.fork
      (.leaf 0x33454f29e33c5997c93d) (.leaf 0x141a7b5)) (.leaf 0x3ac9b12d5e))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1ffeffd) (.leaf 0xc3c61da71ed8c)) (.leaf 0x4986206d7f)) (.fork
      (.fork (.leaf 0x5305dcaebd) (.leaf 0x44c98de9f9)) (.leaf 0x5d362e3128))) (.fork (.fork (.fork
      (.leaf 0x45c527a8c5) (.leaf 0x26ef255894a88510e0c0))
      (.leaf 0x1878ba6d28e53525792545c22dd11e516288d41e9f04089d6c20e0af)) (.fork (.fork
      (.leaf 0x4e3a4747ad)
      (.leaf 0x57babc94ae9bbc47a2010108043f79ae4c65623a8853f00b6056828813008f))
      (.leaf 0x5c46265128)))) (.fork (.fork (.fork (.fork (.leaf 0x4e3419a0a5)
      (.leaf 0xba757927a125592745e225311a6d331c58c8b3f083830016c0ac))
      (.leaf 0xc3c53ce94717088135f1890a673df841c17208f)) (.fork (.fork (.leaf 0x5d2e537255)
      (.leaf 0x5d566ed25488fa88540a0b7)) (.leaf 0x126892048d98a08cc))) (.fork (.fork (.fork
      (.leaf 0x66cd746b67) (.leaf 0x2c3d5d8a5852b24ab12963d316d44075a))
      (.leaf 0x1750ba64a6a2531016b9b2f820e091)) (.fork (.leaf 0x33118e8c2b)
      (.leaf 0x1878ba7cf222e11007f9a99c16e0ad))))))

/-- A part of `db8_81`. -/
def db8_81_48 : Bank ℕ :=
  .fork db8_81_46 db8_81_47

/-- A part of `db8_81`. -/
def db8_81_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeb875a) (.leaf 0x4dda6d8a05))
      (.leaf 0x187caf452f1b5ea30)) (.fork (.fork (.leaf 0x44fd91ec49)
      (.leaf 0xb17d7ba9f93d0772b1bd8a2c285d128e946e9c64a2221c2220a2))
      (.leaf 0x4e3248513388f44522151038043f2d8dc9c9084830c16e08f))) (.fork (.fork (.fork
      (.leaf 0x668c20e0d5) (.leaf 0x171caf84502028b66)) (.leaf 0xaecce0e6f336f7fab11c15e0a3))
      (.fork (.fork (.leaf 0x5886793379) (.leaf 0x30414608f)) (.leaf 0x308d26a89f36e991a7df))))
      (.fork (.fork (.fork (.fork (.leaf 0x22e316f) (.leaf 0x1254921c4a5fb4c6e47a84401960c1))
      (.leaf 0x9e84e0246ca02)) (.fork (.fork (.leaf 0x45c608afcd)
      (.leaf 0xc42ca922f0ede76e3321864c295aba51512081c)) (.leaf 0x8fe4662309148750))) (.fork (.fork
      (.fork (.leaf 0x3356947) (.leaf 0x2c3f4c19ca4dde2520c0)) (.leaf
      (words [0xa184089f00f6a0b7, 0x97cc705ac2cad454, 0xfd1f96ede6d8b5a5, 0x1ec5c22551037ffb,
      0x5f92b49424992469, 0x21628aedd29678d2, 0xc3c5c4ee]))) (.fork (.fork
      (.leaf 0x31012a48bc37d199081b) (.leaf 0x29ff4ac92a31e58caa0c)) (.leaf 0x35f18a0c28)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x18fec79) (.leaf 0x1247894bf696560a3))
      (.leaf 0x3f69654099)) (.fork (.fork (.leaf 0x4f4dbeed89) (.leaf 0x1394637a71c16e0ac))
      (.leaf 0xaf757b24d5268923c8e967e099))) (.fork (.fork (.fork (.leaf 0x30927e3)
      (.leaf 0xa51cdde4a916e88f4401fb6c5b628311d42c8cd3d6041c1800b6)) (.leaf
      (words [0x11106182dc14a09b, 0x430a0f4a39f20f80, 0x6918f0c70629288d, 0x5852ba7a125691c3,
      0x5c42bb74fca]))) (.fork (.fork (.leaf 0x61eee9f713) (.leaf 0x2eab13288bb1e18ca0b7))
      (.leaf 0x53fd4e0a0c)))) (.fork (.fork (.fork (.fork (.leaf 0xb8f5c72e35718)
      (.leaf 0x92abff1faa8cd)) (.leaf 0x491dfb6b2b)) (.fork (.fork (.leaf 0x61d62e3133)
      (.leaf 0xa514db623f10162d311d38e0a2)) (.leaf 0x44a14409f1))) (.fork (.fork (.fork
      (.leaf 0x61fd4e2a2d) (.leaf 0x1377894b631ad2c47))
      (.leaf 0x6112e295e4af1576a49924691b45ba2791297f53b69904c5c478a32014608f)) (.fork (.fork
      (.leaf 0x3b31d48b09) (.leaf 0x5c6d6560d5)) (.leaf 0x5762700ffc)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x13ea9f1) (.leaf 0xaec4e066eea03)) (.leaf 0x13d09c048d9d66a02))
      (.fork (.fork (.leaf 0x611d91ec85) (.leaf 0x94d49ba4a124e9253f6d8e89f8))
      (.leaf 0x162cb10d76e49524291b45c6200ffc7ea36918f0c70506a7e4f900c3))) (.fork (.fork (.fork
      (.leaf 0x3f84f5a78f)
      (.leaf 0x66babb14b3a514f4a72136c926491a23f1167f931914e09c74669ed41820b6))
      (.leaf 0x76e3a81ac0c34)) (.fork (.fork (.leaf 0x61de9e74b7) (.leaf 0x2e23132))
      (.leaf 0x5761ff87cb)))) (.fork (.fork (.fork (.fork (.leaf 0x279b3c9)
      (.leaf 0x5d3ae2161faecc92a48d13388f3ff1fbefda6d731694409c63e4030016e0a3))
      (.leaf 0x2e4d4ce80f)) (.fork (.fork (.leaf 0x492e23f101)
      (.leaf 0x2e1d4a29c0cdde6db25491c3ff58caa024e3030415a0a2)) (.leaf 0x4952251100))) (.fork
      (.fork (.fork (.leaf 0x45e54e29ef)
      (.leaf 0xb884e3246f133880402200cfd66beb1d188ea2c504a7e52048cd))
      (.leaf 0x576a4992368b744f225311462e232014608f)) (.fork (.fork (.leaf 0xb8f52c98fc8f7)
      (.leaf 0xff3)) (.leaf 0x4e524d7239))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e36f19)
      (.leaf 0x66baeab4a29c04db22fb14089f44a622905363c2cfc1820b6)) (.leaf 0x314588ec29)) (.fork
      (.fork (.leaf 0x249eecd) (.leaf 0x22651006be3579866b2659224111987ab)) (.leaf 0xfc47b0)))
      (.fork (.fork (.fork (.leaf 0x401d1fe8b9) (.leaf
      (words [0x7dd3ad02dc13008f, 0xafac8d4a023d119a, 0x5c2200ffc6de36e9, 0x3649aa4bf2558b9c,
      0xcd3668aea94f39]))) (.leaf 0x29e93c8660323586ab955b32505022783)) (.fork (.fork
      (.leaf 0x3b81d48783) (.leaf 0x13819b64956202fd7)) (.leaf 0x52e64bd243)))) (.fork (.fork
      (.fork (.fork (.leaf 0x495c18609b) (.leaf 0x270137792a3ff1fb4c5b62384441800a3))
      (.leaf 0x4e4226512b890311d8527bf065830414609b)) (.fork (.fork (.leaf 0x576e4af24d)
      (.leaf 0x14a2)) (.leaf 0x61fe54b25e))) (.fork (.fork (.fork (.leaf 0x2c5aba3)
      (.leaf 0x1628aec4dda6d924a88fc429d64e9e6b9b119850a0d)) (.leaf 0x587e98336f899c4a01aa091))
      (.fork (.leaf 0x4201700ae) (.leaf 0xaecce026ed10a))))))

/-- A part of `db8_81`. -/
def db8_81_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114c8a4)
      (.leaf 0xb0f3fcdd90c7050ba8351d80b7)) (.leaf 0xb9e5932c1d37c892)) (.fork (.fork
      (.leaf 0x4f4d996c5d) (.leaf 0x17109bb495623d1017e5b5f1ae6c6e462832813008f))
      (.leaf 0x2bb3242894bfb94069c9083030c1580a3))) (.fork (.fork (.fork (.leaf 0x299d01e75b)
      (.leaf
      (words [0xcb06082d8146098, 0x8a09f44e39ef8f54, 0x699af8c83637316d, 0x8b3fc9fa8ec66d5b,
      0x5f92a492a48111f8, 0x6d4a39c64e026d92, 0x57629])))
      (.leaf 0x5d32bb5102637b1254cea0f4f71f0016e091)) (.fork (.fork (.leaf 0x6686797397)
      (.leaf 0x1fe6fe9)) (.leaf 0x4f254cca05)))) (.fork (.fork (.fork (.fork (.leaf 0x24db269)
      (.leaf 0x92ac4a5ffafda)) (.leaf 0x5c4db54c7e)) (.fork (.fork (.leaf 0x54060a2fef)
      (.leaf 0x57669e54a29b6bf2d8a0c46)) (.leaf 0x5d5209effc))) (.fork (.fork (.fork
      (.leaf 0x323d46e9c9) (.leaf
      (words [0xa204fc041816e08f, 0x4ab10a7f9bb218f6, 0xf327293819bbc97e, 0xc47e1ae274f39eac,
      0xf]))) (.leaf 0x4e55dcac8d)) (.fork (.fork (.leaf 0x10127f53f81d2c8bb)
      (.leaf 0x52be202a17502203cf580a2)) (.leaf 0x404db76d68))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1b60dae) (.leaf 0x92f36bdafac29)) (.leaf 0x20a4dfa6672e8903c113)) (.fork
      (.fork (.leaf 0x66b5beadb9) (.leaf 0x15f164630a15faaf2)) (.leaf 0x52c2715247894b174180098)))
      (.fork (.fork (.fork (.leaf 0x2d5d1fe891) (.leaf 0x1377899c4a542c0b6))
      (.leaf 0x171bb8849a248123889536998f4a0f504271cf927b1)) (.fork (.fork (.leaf 0x66b70ff84b)
      (.leaf 0x9e34e066ed36c759b1694400c0)) (.leaf 0x5d36c3d5d8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x19b2cd866bb3599aa) (.leaf 0xba7528a6d92509234479fbcfda7723af5b10c64614a7b814408f))
      (.leaf 0x161ea57528e78d36e8b74459fe67c9)) (.fork (.fork (.leaf 0x7e362fb175)
      (.leaf 0x528a26510062d311c14408f)) (.leaf 0x53fc2200ac))) (.fork (.fork (.fork
      (.leaf 0x37dd73eaff) (.leaf
      (words [0x9bc4489ed0ec80d4, 0xd64c645332831404, 0x5f62e112988c3fa1, 0x81d3fa9f94f392a4,
      0x8afc47e1ac5d5d8a, 0x1f]))) (.leaf
      (words [0xc5c50223a81720a3, 0xd8ceb46d235d58dc, 0x97e4af1357f93f81, 0xa85d2abb74a39b7c,
      0xb]))) (.fork (.fork (.leaf 0x2e315ec9ca44f2020b63) (.leaf 0x9f8)) (.leaf 0x44ca200c46))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1612b07) (.leaf 0x894bff41800a3))
      (.leaf 0x310170e92f3b854548fe)) (.fork (.fork (.leaf 0x4045b72d69)
      (.leaf 0x125588f44058de0b7))
      (.leaf 0x171aa584e567153809bbca764d524a923c4a623cc5c624272415a0a3))) (.fork (.fork (.fork
      (.leaf 0x4f250227ad) (.leaf 0xfc55d32c3f4ada514a724a8f1a660b14542c750)) (.leaf 0x3fcd1d67bf))
      (.fork (.fork (.leaf 0x61fec535e5) (.leaf
      (words [0x8cd46222e01a808e, 0x5e6a3b4f824151e2, 0xb69d78daf6c62d59, 0xa044ca23ef1d76f3,
      0xc1a5b4e2a4d925e8, 0x6202bdd4]))) (.leaf 0x5c4545aa20)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a074fd) (.leaf 0x2eab71ab1557ba72b38092348da27d129829b699afad726b431e11ea8c4))
      (.leaf 0xcd65c624d0a34)) (.fork (.fork (.leaf 0x530627b115)
      (.leaf 0xa514e566db16f88f3fc9fd0eb253323d0f7e75b)) (.leaf 0x57601800b6))) (.fork (.fork
      (.fork (.leaf 0x528d42ea0d) (.leaf 0x294526f92345c222aff37edbb258e80b7))
      (.leaf 0xc3b4a6a2dccbe)) (.fork (.fork (.leaf 0x7c83df1ea8f18767) (.leaf 0x1395))
      (.leaf 0x7e2c220106))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x829414209d04c)
      (.leaf 0x24a91297ed04401820a3)) (.leaf 0x92bc5e6206887)) (.fork (.fork (.leaf 0x2e9ef1d)
      (.leaf 0x18de0b7)) (.leaf 0x52898e2c64))) (.fork (.fork (.fork (.leaf 0x2722903)
      (.leaf 0x1377952495223d1007edb5f58f6a2150ba7e416e099))
      (.leaf 0x14a59b6c50a27910d7fa31c167ca183e01ea816e0a5)) (.fork (.fork (.leaf 0xaf449418e87c1)
      (.leaf 0x26d80b7)) (.leaf 0x4db1fd6fde)))) (.fork (.fork (.fork (.fork (.leaf 0x53d42120af)
      (.leaf 0x15038bd45e2236b9e59fa071034765)) (.leaf 0x53cd4ce80f)) (.fork (.fork
      (.leaf 0x669e53f26d) (.leaf 0x19acb8c314546e9c6)) (.leaf 0x5c6c1a80c0))) (.fork (.fork (.fork
      (.leaf 0x36ed91ec2b) (.leaf 0x161fa514db6252c47)) (.leaf 0x5305d7ac65)) (.fork
      (.leaf 0x116e88f4451aea9ee) (.leaf 0x9b63191418a03))))))

/-- A part of `db8_81`. -/
def db8_81_51 : Bank ℕ :=
  .fork db8_81_49 db8_81_50

/-- A part of `db8_81`. -/
def db8_81_52 : Bank ℕ :=
  .fork db8_81_48 db8_81_51

/-- A part of `db8_81`. -/
def db8_81_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ac0d4)
      (.leaf 0xcd766b335571bb17d7babd92688bec50227912880b37ecfc40d5))
      (.leaf 0x2e995daa57369d4447ca)) (.fork (.fork (.leaf 0x445d8cec49) (.leaf 0xa7944a6202a08))
      (.leaf 0x309538a9b7c90a27b129890445a00cda651528894329c9464041c1820b9))) (.fork (.fork (.fork
      (.leaf 0x611c1ae0cd) (.leaf 0x2bb14a39bbcdb24a924b88fc401fe4fd66d235f58dc9f947a030416c099))
      (.leaf 0x30f14f3a52c5c2202d7f62429a0eba0b7)) (.fork (.fork (.leaf 0x53fe7a736f)
      (.leaf 0x278d3769b63fc9fbeecc6be35cd1e88c23e5844014608e)) (.leaf 0x44fddc8ea1)))) (.fork
      (.fork (.fork (.fork (.leaf 0x8a1450227d13c) (.leaf 0x14ae921442d8c8c5a4fca7182200cb))
      (.leaf 0x7feb6951ea8bb)) (.fork (.fork (.leaf 0x4485feafcd)
      (.leaf 0x53ca94538f88f4401ae6c47)) (.leaf 0x49514409f8))) (.fork (.fork (.fork
      (.leaf 0x620d28e901)
      (.leaf 0x61e30ed74eb89d87e7913c69c8cdde54129c92ac91a252c6e49f24f119a0c0))
      (.leaf 0x5b02ce160caf2)) (.fork (.fork (.leaf 0x187894e45c198080f)
      (.leaf 0xd8c5c924f9274890)) (.leaf 0x5c6e9814af))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x18ccc64) (.leaf 0x9c5c93a485240894bf6967c7ac3d5030016e0a3)) (.leaf 0x74b35a917478e))
      (.fork (.fork (.leaf 0x4a9dbeed7f) (.leaf 0x2e9d3959c031bd8c89c7))
      (.leaf 0x296138a9c0c95648f13f894b6181800b7))) (.fork (.fork (.fork (.leaf 0x5c7cfc67cf)
      (.leaf 0xaf857b27013779264401fbefdb759b6218cac5b628311c1800b6))
      (.leaf 0x14ac9c04db597cc6e62da8841820a5)) (.fork (.fork (.leaf 0x6116e3370f)
      (.leaf 0x2eab74a8b731e0f900b7)) (.leaf 0x29c103675a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2c5f62b) (.leaf 0x3f55afa8cd)) (.leaf 0xbaac9554429fb)) (.fork (.fork
      (.leaf 0x5d562f3129) (.leaf
      (words [0x80e3f11f80f1a75b, 0x6ccb6351da8d120a, 0x45b5ed8d6613301, 0x6052f296d3c88a14,
      0x1eaf857a2bc54f3a, 0x30857]))) (.leaf 0x4a90220098))) (.fork (.fork (.fork
      (.leaf 0x5c6d46ea23) (.leaf 0x2c3d5d8a513ff5fe6ec874a35a18e00b7))
      (.leaf 0x53066df13c899c4a58c80d5)) (.fork (.fork (.leaf 0xda46c335c9ad0aff)
      (.leaf 0x2266d73)) (.leaf 0xa51830415808f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x128e945) (.leaf 0x540a78d3809bb48da23310b5011ea81580a3))
      (.leaf 0x22f512a8813a7d3e08c4)) (.fork (.fork (.leaf 0x5c6d91ec7b) (.leaf 0x528d8dea17))
      (.leaf 0x58b295d3829bb495648512989044598e0c6e62e314541aa024fd27241860b7))) (.fork (.fork
      (.fork (.leaf 0x3afcf6e785) (.leaf 0x14b09bbc4a6202d734f823d01820b6))
      (.leaf 0x187851603341720af)) (.fork (.fork (.leaf 0x5c6e9874af) (.leaf 0x3fcdfd67bf))
      (.leaf 0x576295ea20)))) (.fork (.fork (.fork (.fork (.leaf 0x272338d)
      (.leaf 0x2ea174eb0fd7641800b7)) (.leaf 0x88fc42db0ed6b)) (.fork (.fork (.leaf 0x66b609b011)
      (.leaf 0x2e1d61faec528a6ef36d92a4451fbceb274f31c138e7bf3d61ea8f1a08f)) (.leaf 0x445d8c8c46)))
      (.fork (.fork (.fork (.leaf 0x44ad4469f1)
      (.leaf 0x294536c88c3f79d7adaa62d285cf907be3d5035414408f)) (.leaf 0x298336f88f3af81aa0b7))
      (.fork (.fork (.leaf 0x2bd94a29bb3b198dc8f1) (.leaf 0x124e9234401ff8fe87eda85cf580a2))
      (.leaf 0x3c75dc8dbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x7703b79db8eda)
      (.leaf 0x2be55eeaf1cdde6d926888fb6fd8e27e0)) (.leaf 0x2090fee)) (.fork (.fork
      (.leaf 0x4485d92ea1) (.leaf 0x2be33949b6b1918b4afc)) (.leaf 0x52c2715247894a71c15a0a3)))
      (.fork (.fork (.fork (.leaf 0x3f2d1868b9) (.leaf 0x9bbc4a62360b6)) (.leaf
      (words [0xa18502204416e0a5, 0x23d1036bab1b94ce, 0xe326ef2a792bc4a6, 0x8853fa9f94b09c74,
      0x5d32e95712b]))) (.fork (.fork (.leaf 0xb565922bf15e4765) (.leaf 0x92abff5faeda5))
      (.leaf 0x530227f117)))) (.fork (.fork (.fork (.fork (.leaf 0x45ec226091)
      (.leaf 0x44a58f49f8088830013208f))
      (.leaf 0xb0f52922e116e8904405feac7062430a54ce7bf3ad841c15e091)) (.fork (.fork
      (.leaf 0x52e64c3243) (.leaf 0x14a292a3691442098)) (.leaf 0xf187643af5abe783))) (.fork (.fork
      (.fork (.leaf 0x271eb5d) (.leaf 0x295d4a388b3fcdd8ec64))
      (.leaf 0x19a2a794f1a2defca6b931254ce9f14f724f9184091)) (.fork (.leaf 0x2ead62a9e945ea09cb9f)
      (.leaf 0x4e022f312988028081800a3))))))

/-- A part of `db8_81`. -/
def db8_81_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x40f2071034818) (.leaf 0x58aebb00b6))
      (.leaf 0x44818409a)) (.fork (.fork (.leaf 0x4e0d8f6c5d) (.leaf 0x528a6ecff37ef3acdd287b0))
      (.leaf
      (words [0xc4850b2724f940b9, 0x84ff276331b98b8, 0xe022dd14289f44a6, 0xed52ba9594a39e34,
      0xa])))) (.fork (.fork (.fork (.leaf 0x26fcece75d)
      (.leaf 0x175094d492a252cbe628b0a54589c7083830416c099)) (.leaf 0x57666ee0b7)) (.fork (.fork
      (.leaf 0x61f679b391) (.leaf 0x578a49511e)) (.leaf 0xa57a880f9675b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x24a324d) (.leaf 0x26eeeb274fa810f7c7ac3d5030416e0a2))
      (.leaf 0x92aa9cd4469fb)) (.fork (.fork (.leaf 0x4f4e09efe1) (.leaf 0x14f2a514db24aafcb))
      (.leaf 0x92fc4ce200daf))) (.fork (.fork (.fork (.leaf 0x319d41e9c9)
      (.leaf 0x13949bbc4a54080c0)) (.leaf 0xcd766b335571bb17d7babd92688bec50227912b80b37ecfc40d5))
      (.fork (.fork (.leaf 0x36f9b188a5) (.leaf 0x58a29613d0923bfbd28a8c4))
      (.leaf 0x2e5527a890))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1afed7d) (.leaf
      (words [0x8a40658304146098, 0x3f09c748023d519a, 0x621ae4c8359fa811, 0x80bf69dc2ec87633,
      0x3a8bec5022671298, 0xad25e92a494648d2, 0x174fb8858b27]))) (.leaf 0x202cdbe5b328e8fc40d7))
      (.fork (.fork (.leaf 0x61fdbf6daf) (.leaf 0x4401af8c285922bc91987ab))
      (.leaf 0x52c2715247894c40c1800b7))) (.fork (.fork (.fork (.leaf 0x28ad1fe887)
      (.leaf 0x14ae9bbc97a4a924b88f3ff18b6c51510a8593dc9c706002d813208f))
      (.leaf 0x1f8cfc361e2bb74f39eb4a7a2e9170881b33d8dca67502a33415a0a5)) (.fork (.fork
      (.leaf 0x7e1eeab751) (.leaf 0xbaad2ba6db116)) (.leaf 0xa792830f6875b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x310387f)
      (.leaf 0x5d3abb14a29b645d2200fda6b9abc9442a054fc2218eb40ca06002dc14408f))
      (.leaf 0xa60cdb415a0a5)) (.fork (.fork (.leaf 0x66c62fb143)
      (.leaf 0x9e44dde6db10b880bb21b4cc5a50227e414408f)) (.leaf 0x3fc91da8b8))) (.fork (.fork
      (.fork (.leaf 0x332d73eaf5) (.leaf 0x22520c1))
      (.leaf 0xb15d3fa9493d29bc4135feaec866531c128a8ea)) (.fork (.fork (.leaf 0x1714af44e42018b59)
      (.leaf 0xa17)) (.leaf 0xbaac9554429f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x14d2a67) (.leaf 0xba5528e715247894c459ffafda595a7181820a3))
      (.leaf 0x31057109303b6d458900)) (.fork (.fork (.leaf 0x3f55afad69)
      (.leaf 0x2ea174aa79530695f3804079ed01580a3)) (.leaf 0x14b0923c4fe253101632a80d3920c3)))
      (.fork (.fork (.fork (.leaf 0x4ddcf7e7ab) (.leaf 0x9524951facd7d628ac99442099))
      (.leaf 0x30f174caedd306947170880b1254cea0f4089efc15e0a3)) (.fork (.fork (.leaf 0x6126be75e7)
      (.leaf 0x1755aeccdda6d92548a0bfc9d640b6)) (.leaf 0xa2c4fca7c138e75b)))) (.fork (.fork (.fork
      (.fork (.leaf 0x297b4bb) (.leaf 0x7eab5f5ad08cd)) (.leaf 0xa60ce5dfc0d8862e280cf580a3))
      (.fork (.fork (.leaf 0x4f462f310b) (.leaf
      (words [0x80e3c69d6c16e098, 0x88ec3350ba71d27c, 0x479fdeec7646b1f9, 0x1d48e22e116f8a04,
      0x51b8752e278d38e9, 0x17]))) (.leaf 0x4a762e3100))) (.fork (.fork (.fork (.leaf 0x4e3545aa05)
      (.leaf 0x1377894c452200c46)) (.leaf 0x89e44ce25511488544093e08c4)) (.fork (.fork
      (.leaf 0x19aea7f4f49994945) (.leaf 0x44056540a3)) (.leaf 0x30c960caf2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x202f011) (.leaf 0x2c5525491b45ea252fda632a3341820a3))
      (.leaf 0x440dafec53)) (.fork (.fork (.leaf 0x57bddceec9) (.leaf 0x161f92fb1bd88c0b7))
      (.leaf 0x579626511e))) (.fork (.fork (.fork (.leaf 0x497d1fe8cd)
      (.leaf 0x272936d8bfc50a21505380a3f79d7ac285cf844414408f))
      (.leaf 0x2bb54ae88f445142ca024f71f2818608f)) (.fork (.fork (.leaf 0x14b692044518c87b7)
      (.leaf 0x13949bb4db2472fdf62db0a53f00a3)) (.leaf 0x620e2f7132)))) (.fork (.fork (.fork (.fork
      (.leaf 0x52941720af) (.leaf 0x528a252fda)) (.leaf 0xc3c587a949170880b5fd890a67507a724f7e0b7))
      (.fork (.fork (.leaf 0x61de53725f) (.leaf
      (words [0x94445ca0702200b6, 0x474a2c5152859404, 0x4618f0c7462db141, 0x874dda54b254920c,
      0xb]))) (.leaf 0x935490a470c51))) (.fork (.fork (.fork (.leaf 0x35f58a2c29)
      (.leaf 0x5762252c7b)) (.leaf 0x9cac04dfbeeb3)) (.fork (.leaf 0x10447fa3fa9ad278e)
      (.leaf 0x30013008e))))))

/-- A part of `db8_81`. -/
def db8_81_55 : Bank ℕ :=
  .fork db8_81_53 db8_81_54

/-- A part of `db8_81`. -/
def db8_81_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ec0f587aa)
      (.leaf 0x576694713262302b014608f)) (.leaf 0x33495eea6136ed46c7de)) (.fork (.fork
      (.leaf 0x492d8dec51) (.leaf
      (words [0xc285d128ed3e80d5, 0xb78da56be316988e, 0x45a217100772b7ed, 0x7e4f427032689234,
      0x19aca]))) (.leaf 0xaed52f271537792144fa25311e88cb11d38c0c3))) (.fork (.fork (.fork
      (.leaf 0x7e2c226109) (.leaf
      (words [0x7aa06082d8146099, 0x458a2a5049ef8f5a, 0x5cd8dcc5162330a1, 0x853fc9d8cdbc6be3,
      0x6c926490647111f8, 0x1d5d8a51ce327153, 0x5d3ae])))
      (.leaf 0x30f15d9a5249862e1101623a044f7e0b7)) (.fork (.fork (.leaf 0x5d36793383) (.leaf
      (words [0x8f4466a21d0380c1, 0x906c705ab2859288, 0xf59d98daf6b43329, 0x174e026ef25e880b,
      0x2eab70eb]))) (.leaf 0x5301918c64)))) (.fork (.fork (.fork (.fork (.leaf 0x22ff17b)
      (.leaf 0x2e1d5d89e44dde6db254921c5ea25311e7ed3f29442a17502032c14408e))
      (.leaf 0x8273ff9fac8ba)) (.fork (.fork (.leaf 0x495dffefd7) (.leaf 0x29e54a29c7c401f96c47))
      (.leaf 0xec67593a79d28b06))) (.fork (.fork (.fork (.leaf 0x2ced41e9bf)
      (.leaf 0x1f8ab1557629fb4f3a56495648d16e894b6918f4a715101d6820e0c0)) (.leaf
      (words [0x7c805b829413608f, 0x460a2a50c283d022, 0xffdb48c70637299d, 0x27491a47b170899b,
      0xdba574f1a6db2559, 0xc3c5c56c435]))) (.fork (.fork (.leaf 0x1f88f60751)
      (.leaf 0x4f1e6d8ff2)) (.leaf 0x7e2d03680e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x198acbf) (.leaf 0x5c464a80c0)) (.leaf 0x3fb967c0ad)) (.fork (.fork (.leaf 0x2be6dbd)
      (.leaf 0x2200d73628b11d6b8af2)) (.leaf
      (words [0x498093ad5b10c67, 0x27d12988f4452207, 0xe466db24a923c8e2, 0xf252f294b3c89e34,
      0x4eba65c4ae215e8a, 0x30f17])))) (.fork (.fork (.fork (.leaf 0x66850227e3)
      (.leaf 0x9bbc4ce252dae62da85919a0b6)) (.leaf 0x3f2dd3ed73)) (.fork (.fork
      (.leaf 0x61feeab713) (.leaf 0x5d56498c5a)) (.leaf 0x52be70136c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2e9f74b) (.leaf 0xbaa5c562671297ed35f5904b5d5ab23101800b7))
      (.leaf 0x335acca4a3835415e0a5)) (.fork (.fork (.leaf 0x66862e313d)
      (.leaf 0x2ea938191c285d4089f04e3835415a0a2)) (.leaf 0x3f7dd66d8862da810f580a3))) (.fork
      (.fork (.fork (.leaf 0x7e1d4e2a69) (.leaf 0x3f79d64d89))
      (.leaf 0x1710a60cdbe2f913c894b1914080d5)) (.fork (.fork (.leaf 0x24ad24c91c4409facb2b)
      (.leaf 0xba2)) (.leaf 0x299942ca0c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x141ea0d) (.leaf 0x7ef3ac8f5a78d)) (.leaf 0xa8152ca48cebd)) (.fork (.fork
      (.leaf 0x66bd996c8f) (.leaf 0x9bb4db6202c6f62da71816e098))
      (.leaf 0x2bb75029c0cdde47111e80bbffd654a214e4830013008f))) (.fork (.fork (.fork
      (.leaf 0x404cfbe78f) (.leaf 0x4db2253115880bf29ae4c46506a7b918808e))
      (.leaf 0x18789c6cde66dea2c)) (.fork (.fork (.leaf 0x66969eb4c3)
      (.leaf 0xba85d3abb0ff276336a81820b6)) (.leaf 0x610e4df25e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27af3d5) (.leaf 0x4405faad7d)) (.leaf 0x6dc3619abcc28)) (.fork (.fork
      (.leaf 0x4a6e2df101) (.leaf 0x53ca9449c6)) (.leaf 0x4a754cc9f8))) (.fork (.fork (.fork
      (.leaf 0x49554429f9) (.leaf 0x26ef36c8bfc4a58dc0c0)) (.leaf 0x44d6206091)) (.fork (.fork
      (.leaf 0x3084903) (.leaf 0x923445a0a6fea)) (.leaf 0x4401af8c50))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1fc0fde)
      (.leaf 0x1880b884e2a54b26f92a44ce252fda6d3319167e94446684401820a3)) (.leaf 0x2d716b0b56))
      (.fork (.fork (.leaf 0x4e35dbaeb5) (.leaf 0x89931bd19a7ab)) (.leaf 0x2858f7c75a))) (.fork
      (.fork (.fork (.leaf 0x22328c9) (.leaf 0x27291428a0442814408f))
      (.leaf 0x1878ba653d22e111e881a99c16e0a3)) (.fork (.fork (.leaf 0x10087eb3f31ad478f)
      (.leaf 0x9c0cdb249923888035c816c0a2)) (.leaf 0x610c1a80cb)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4a9c22609b) (.leaf 0xedb64130cd6b8b07)) (.leaf 0x4e5e7152368853f7d8b47b1)) (.fork
      (.fork (.leaf 0x587e53724b) (.leaf 0x9bb48e22e31017f9bf51b4ad88510a81538e08e))
      (.leaf 0x2e355ee9cac4fa024b61))) (.fork (.fork (.fork (.leaf 0x61e572ab59)
      (.leaf 0x2bd15d8a5c52da9674ac9c84a8647b1747edb6ad730a20)) (.leaf 0x14c19b7c4a01aa091)) (.fork
      (.leaf 0x2e6167cafd) (.leaf 0x2c5b17a82704401800a2))))))

/-- A part of `db8_81`. -/
def db8_81_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x119c8cc) (.leaf 0x7f923c117078c))
      (.leaf 0xcc863c314186a9c6)) (.fork (.fork (.leaf 0x53cd97ec65)
      (.leaf 0x24bf24d880b1bd3dc098))
      (.leaf 0x19a4aecd30a70137892144fa2551217ffbfb9fc0c5c595280938c0c0))) (.fork (.fork (.fork
      (.leaf 0x2d8cfbe767) (.leaf 0x310317d57e2bc8196098)) (.leaf 0x3f35aea8c5)) (.fork (.fork
      (.leaf 0x7e1e7a73cd) (.leaf 0x1b4ed72)) (.leaf 0x310571092fbb85458900)))) (.fork (.fork
      (.fork (.fork (.leaf 0x253f29d) (.leaf 0x92ac4a5fb4110)) (.leaf 0x162e9eb45fa0a4ba2)) (.fork
      (.fork (.leaf 0x588608aff5) (.leaf 0x66531e98a29c7)) (.leaf 0x4dda23d10a))) (.fork (.fork
      (.fork (.leaf 0x1dc2a2f) (.leaf 0x29453959bbcdb5fe6ec950ba810f540a2)) (.leaf 0x4de66dea05))
      (.fork (.fork (.leaf 0x45022308c5)
      (.leaf 0xb87578a70313e88b442e20304c8033f29442a1750227b91840a2)) (.leaf 0x3356944))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1beedf5) (.leaf 0x3f1574c94e3c694ce93c))
      (.leaf 0x288d3f6889)) (.fork (.fork (.leaf 0x3f85d6ae97) (.leaf 0x52898dec6457ea9c537a945))
      (.leaf 0xbab58aa7a504c7fe23211848b8))) (.fork (.fork (.fork (.leaf 0x35a51728a5)
      (.leaf 0x14fea7e4f4a7a0ccf)) (.leaf 0xaedcdbe4ad1036c3b5f590aa0c5021f00eba0cd06182dc15a0a5))
      (.fork (.fork (.leaf 0x7e2f35f9a5) (.leaf 0x5765fe40b7)) (.leaf 0x587a793376)))) (.fork
      (.fork (.fork (.fork (.leaf 0x440c136091) (.leaf
      (words [0x81f40e032814408f, 0x9909f84f7251119a, 0x5e228311e806b5f5, 0xe34a924bf24a9234,
      0xfda5e52ea9713cc9, 0x57a2bc94]))) (.leaf 0x1756b16cf4a2f504e)) (.fork (.fork
      (.leaf 0x4e2e4bf237) (.leaf 0x528a6d8c47)) (.leaf 0x2d65202890))) (.fork (.fork (.fork
      (.leaf 0x202ab67) (.leaf 0x576294724a8bec45a2290507f99efc16e0ac)) (.leaf 0x530591aa35))
      (.fork (.leaf 0x2e9561e9e345ba084b93) (.leaf 0x4e527152368853f7d8b47b1)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x5b32d916c4b60) (.leaf 0x4e2a2650066d2b5c816e08e))
      (.leaf 0x3f1574c94e3c5d4d093c)) (.fork (.fork (.leaf 0x44adb4ed75)
      (.leaf 0x111f880b1bc146098)) (.leaf 0x4e566daeb3))) (.fork (.fork (.fork (.leaf 0x5304fba7b5)
      (.leaf 0x1377899c4a588c0b6)) (.leaf 0xb1752ca7ad25088b4451fb6b2b)) (.fork (.fork
      (.leaf 0x621ec5f5e9) (.leaf 0x2eab36c92a3fc942c0b6)) (.leaf 0x10087eb3f2dad278c)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2bcf5e3) (.leaf 0x1133894c479fb4fd56b4030016e0a3))
      (.leaf 0x3ffdb4e8f7)) (.fork (.fork (.leaf 0x576625311f) (.leaf 0x14a2632316988e9c7))
      (.leaf 0x894830014408e))) (.fork (.fork (.fork (.leaf 0x53cd4cea0d)
      (.leaf 0x576272b3809bbc952494fd674a35a18e0c6f4f8030414408e))
      (.leaf 0x2c5936f92744fa279133894baf591ac6462da7d4f5410706a82e415e091)) (.fork (.fork
      (.leaf 0x23c1190893) (.leaf 0x1380)) (.leaf 0x3b91918c32))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2207101) (.leaf 0x30f138c92a492a481170899c479ffafda7e527e11ea0c1))
      (.leaf 0x30c1720a5)) (.fork (.fork (.leaf 0x61e5e32edd)
      (.leaf 0x29e54a29ca4e3a719376899c40188e0a2)) (.leaf 0x174e8b94119b1ab93))) (.fork (.fork
      (.fork (.leaf 0x57952028ed) (.leaf 0x66babe74c09b6c9aa4d124c92548ddff8fdb74ab1694769c7))
      (.leaf
      (words [0xd505b829413608f, 0x18a8113e51f00222, 0x8313e09ee4e3a335, 0x3831b9890b2b533a,
      0xfc7fa3699b48c786, 0xad2468ba45c2254f, 0xce94b3c69bc4dba4, 0x1878b8752]))) (.fork (.fork
      (.leaf 0xb8a36a98fc7cb) (.leaf 0x2e2736c6b9316c15808e)) (.leaf 0x113e88b442dd40c47)))) (.fork
      (.fork (.fork (.fork (.leaf 0x57bc1ae0b9) (.leaf 0x6d7b20d850b57))
      (.leaf 0x9e3494247acc465f31756568ed)) (.fork (.fork (.leaf 0x7e2654b29b)
      (.leaf 0x5d42e9d3949b6c92a23efdf65f316d670a2c50b27e02200d406082d8146099))
      (.leaf 0xb6259d2c1d5e6890))) (.fork (.fork (.fork (.leaf 0x3afd8cec35)
      (.leaf 0x294513f894c4018dcc64623299945aa20)) (.leaf 0x4e5e6deeb5)) (.fork
      (.leaf 0x950494248cd7f) (.leaf 0x92f44018a0c47))))))

/-- A part of `db8_81`. -/
def db8_81_58 : Bank ℕ :=
  .fork db8_81_56 db8_81_57

/-- A part of `db8_81`. -/
def db8_81_59 : Bank ℕ :=
  .fork db8_81_55 db8_81_58

/-- A part of `db8_81`. -/
def db8_81_60 : Bank ℕ :=
  .fork db8_81_52 db8_81_59

/-- A part of `db8_81`. -/
def db8_81_61 : Bank ℕ :=
  .fork db8_81_45 db8_81_60

/-- A part of `db8_81`. -/
def db8_81_62 : Bank ℕ :=
  .fork db8_81_30 db8_81_61

/-- A part of `db8_81`. -/
def db8_81_63 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x12208f) (.leaf 0x44c9ae4c46))
      (.leaf 0x2794d87)) (.fork (.fork (.leaf 0x3b7590ac35) (.leaf 0x161fa514db62f9129))
      (.leaf 0x57ba9493787faba558e07c1))) (.fork (.fork (.fork (.leaf 0x58a42220b7)
      (.leaf 0x61f672311f885363414608e)) (.leaf 0x14a59b6bfcdd92d8662d285cf540a5)) (.fork (.fork
      (.leaf 0x7e1e54b2a1) (.leaf 0x19aecd657666ed36c92a45ea28704f6d5b3018f0c46510a7b91840a3))
      (.leaf 0x41c16e0ad)))) (.fork (.fork (.fork (.fork (.leaf 0x88d446222d114)
      (.leaf 0x5792719254899c402010ffd6d728851ea0c1)) (.leaf 0xdaf642b0ad6b8af5)) (.fork (.fork
      (.leaf 0x6685e3aee5) (.leaf 0x528814608f)) (.leaf 0x26f110c75a))) (.fork (.fork (.fork
      (.leaf 0x588527a8ed) (.leaf 0x29594a29b63fa014408f)) (.leaf 0x44d6206c49)) (.fork (.fork
      (.leaf 0x308926889e36e19187dd) (.leaf 0x24a8da7)) (.leaf 0x49518f6c50))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x5cc2e59728b92) (.leaf 0x22531016d535f016c0a3))
      (.leaf 0x3f1174a94d3c654cc93a)) (.fork (.fork (.leaf 0x44f5b72d73)
      (.leaf 0x223f101637a88142e0a2)) (.leaf 0xa584e2a49524789fc4a538c0c3))) (.fork (.fork (.fork
      (.leaf 0x53d50227b7) (.leaf 0x26ef13d899c4a5d660b6))
      (.leaf 0x30f13ca9e34db64af24b92348f62e0b2b533a85d1ea811)) (.fork (.fork (.leaf 0x6686c3f5f1)
      (.leaf 0x137692a3fcc16c0a3)) (.leaf 0x36b96b2afc)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2bd35e5) (.leaf 0x2267129880bf553f208e)) (.leaf 0xb15cf466ee0a3)) (.fork (.fork
      (.leaf 0x579626b121) (.leaf 0x52e24ab24c92348e2202ffd7f7b19538e0c1)) (.leaf 0x440013008e)))
      (.fork (.fork (.fork (.leaf 0x53fd4e6a0f)
      (.leaf 0x13809bbc8da264ff3759ba55b4cc46510841c1820b7))
      (.leaf 0x334574aa60d28e78d13c899c452214d69633a85d3e27b53c68304146091)) (.fork (.fork
      (.leaf 0x28213e89bd) (.leaf 0x15d8)) (.leaf 0x66954cca37)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x11e28eb) (.leaf 0x14a35061efc16c0ad)) (.leaf 0xdf46d235f1abe8a4))
      (.fork (.fork (.leaf 0x53fd996c67) (.leaf 0x92f4936265116880b2f988c099))
      (.leaf 0xa7f52ba484a0e))) (.fork (.fork (.fork (.leaf 0x2e75032765)
      (.leaf 0x66cb35d71f9e8cdb22f51788a044fa2371017efb62199cc5b51a2810f9e0a3))
      (.leaf 0x44ce20208f)) (.fork (.fork (.leaf 0x576e95f4a5) (.leaf 0x540a6db2509234459fb6b3f))
      (.leaf 0x528a49b243)))) (.fork (.fork (.fork (.fork (.leaf 0x254d2a4)
      (.leaf 0x5c4294724a899c47a010fdf6d7316d4089c63df1eb016e0a3)) (.leaf 0x52958e2a19)) (.fork
      (.fork (.leaf 0x5c3e00effd) (.leaf 0x2bb34f2a514db5f969c7)) (.leaf 0x4dd98e2c5a))) (.fork
      (.fork (.fork (.leaf 0x201aa2f) (.leaf 0x4dde4ab1296d5b1ed19a0c0))
      (.leaf 0x1379894c47dfc20b7)) (.fork (.fork (.leaf 0x227d1168863a818908c9)
      (.leaf 0x288014408e)) (.leaf 0x7e1d288941))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1d2ce94) (.leaf
      (words [0xa174fc2218f7c7b5, 0xfe4d7d5cc2cfd4e2, 0xa96495101829c119, 0xc35d2aa014a39e34,
      0x1f8cf]))) (.leaf 0x36c56b2901)) (.fork (.fork (.leaf 0x3fcdd8ee95)
      (.leaf 0x2c3d4a29c7b1bd8c8afd)) (.leaf 0x162fa814f5a485129890c4522151037e5b1b93de9c7)))
      (.fork (.fork (.fork (.leaf 0x35d518a8a7) (.leaf
      (words [0xa2c5152825188111, 0xfbefcb6672cfd4e2, 0x4ca23710a8804149, 0xe94f4271523c8bc4,
      0x620b1015039]))) (.leaf 0x576e9654a592ac452206fea6d231ed8f0a185021f20f807b53ae830c16e0a5))
      (.fork (.fork (.leaf 0x330134090) (.leaf 0x13809bbc401d8ceb3632a8814180ad))
      (.leaf 0x5d369e54af)))) (.fork (.fork (.fork (.fork (.leaf 0x445415a08f)
      (.leaf 0xc3e57a2bc94bca5d52e248d11e6d727b819408f)) (.leaf 0x4dddfe6ec7)) (.fork (.fork
      (.leaf 0x4e5e4d7239) (.leaf 0x14a29b6c4058b608f)) (.leaf 0x2240ec8750))) (.fork (.fork (.fork
      (.leaf 0x2232b3f) (.leaf 0x2bb117a894bac9d3ec46)) (.leaf
      (words [0x9f047503541720a3, 0xfe4fe075a35cd8b8, 0xdbe27b135894c459, 0x3b5d2a9493c69cbc,
      0xc]))) (.fork (.leaf 0x17509e645d2090b93) (.leaf 0x9b6baf58cac5a))))))

/-- A part of `db8_81`. -/
def db8_81_64 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf627ad) (.leaf 0x1268921c8d94189c7))
      (.leaf 0x33495eea6136f546c7de)) (.fork (.fork (.leaf 0x497d906c51) (.leaf
      (words [0x81c4071eb0f180d5, 0x28890247f23a903c, 0x9c5474a0d5022809, 0x28c5e9fb6ede595a,
      0xeca5d4f4a7a136d9, 0xc3edd56bdd5]))) (.leaf 0x5c6a72313e894c465b56a31))) (.fork (.fork
      (.fork (.leaf 0x2244eca751) (.leaf 0x4e426d924288b320d8cac5b614ad9946e9c7))
      (.leaf 0x1878a79c9862e11016bab1214cea19)) (.fork (.fork (.leaf 0x610e72f38b)
      (.leaf 0x142ea0d)) (.leaf 0x8093b95b74c8d5b128d8fbc0d5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2477237) (.leaf 0x170eaec4f226ef36d92a490e2f512988f3f69f94a2150b832c14408e))
      (.leaf 0x44a2200ea54f723082220c3)) (.fork (.fork (.leaf 0x4a86092fdb)
      (.leaf 0xa79528a200c47)) (.leaf 0x10127f53f7dd2a8b9))) (.fork (.fork (.fork
      (.leaf 0x2d8546a9bd) (.leaf 0x2c3d3949bbc9562520c0))
      (.leaf 0x61e2e274f492345c2206fff53382dc13008f)) (.fork (.fork (.leaf 0xa365072811390887)
      (.leaf 0x24a8c7b)) (.leaf 0x3c6572ab06))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x6673331994cc8) (.leaf 0x497e252fda7e5369dafa08e)) (.leaf 0x3fd1d90c7050c23b0f800b7))
      (.fork (.fork (.leaf 0x5c3db5eda5) (.leaf 0x57c646d100809bf2dae6c475ae2bc941a9c6))
      (.leaf 0x7f0bad4f5a78d))) (.fork (.fork (.fork (.leaf 0x66cd03e7e3) (.leaf 0x528d42e7bf))
      (.leaf 0x271d37788f440d8dca174f89d7416e0a5)) (.fork (.fork (.leaf 0x6686e9b719)
      (.leaf 0x1755b0f578a2020cb)) (.leaf 0x4e024a9239)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2ea374d) (.leaf 0x52f601ab5d)) (.leaf 0x588694aa19)) (.fork (.fork
      (.leaf 0x66862df141) (.leaf
      (words [0xc4761928813dc0c0, 0xfe6fef76d3a958f0, 0x28a71911e88a4401, 0x885c3abc94aea565,
      0xb]))) (.leaf 0x48e6215100))) (.fork (.fork (.fork (.leaf 0x30ad5feaf5)
      (.leaf 0x4dde252d8c)) (.leaf 0x6d33621ae8d6a)) (.fork (.fork (.leaf 0x52c2230b39)
      (.leaf 0xe9f)) (.leaf 0x9e3cdb41580a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1444a20) (.leaf 0x9e84e2a70136c91b4429fbe9c7)) (.leaf 0xa8152ca48cebf)) (.fork
      (.fork (.leaf 0x7e3d99ecc5) (.leaf 0x1255880b1bd42e0b7))
      (.leaf 0xb14578ebb14bc9c8c92a09300a7f9a889408a02))) (.fork (.fork (.fork (.leaf 0x413503278d)
      (.leaf 0x26ef129880b5f41820b6)) (.leaf
      (words [0x75b05b82bc146091, 0x38e8c24089efcf60, 0x1194cea2e510a7b9, 0xe53b9d91ec8362db,
      0x7988dc452202ff37, 0x1712b15528e7053]))) (.fork (.fork (.leaf 0x7e269fb4f3)
      (.leaf 0x57b416e0ac)) (.leaf 0x3b916c6b06)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa5952c295d4ac) (.leaf 0x1879b0f320d730b5c533a83538c94049f221c16e0ac))
      (.leaf 0x14f5a51c10dfeaa17)) (.fork (.fork (.leaf 0x4a9e2f7103)
      (.leaf 0x22e111f632316988c9c7)) (.leaf 0x587901c7be))) (.fork (.fork (.fork
      (.leaf 0x498545a9fb) (.leaf 0x9bbc4a540a0c0)) (.leaf 0xa60cdbe279135894b5cd8ca0d5)) (.fork
      (.fork (.leaf 0x184aa5e4e41dc0905) (.leaf 0x2c554fc92648f2475116829bff5fb6e95))
      (.leaf 0x53fd996c64))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fdefe9)
      (.leaf 0x2c555d89c04dde4a917a7efbf692888cc)) (.leaf 0x2e8973cb9c)) (.fork (.fork
      (.leaf 0x4f25e32eb5) (.leaf 0x44c98de7ab)) (.leaf 0x2880f9675a))) (.fork (.fork (.fork
      (.leaf 0x44a51ea8c3) (.leaf 0x2ea3715af452cdb5ca30))
      (.leaf 0x52ba6ed24a91b45c226712988fc45a206a675079f001860b7)) (.fork (.fork
      (.leaf 0x271923888636218b87ab) (.leaf 0x4db016e08f)) (.leaf 0x44c819408e)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4ddc16e0a3) (.leaf 0x1133894bf6988e0c0))
      (.leaf 0xcd766b27a125692749324751027eb3f51af8c504fc271d28a09b)) (.fork (.fork
      (.leaf 0x58ae54f24d) (.leaf 0x26ed25491e45c623efd4510a81519a0b7)) (.leaf 0x3fadd78e94)))
      (.fork (.fork (.fork (.leaf 0x620d73eb59) (.leaf 0x894c4058f6c47)) (.leaf 0xcd9540a7accce))
      (.fork (.leaf 0xcbe63731918529c6) (.leaf 0x1878a79c5c2200ffc53382dc13008f))))))

/-- A part of `db8_81`. -/
def db8_81_65 : Bank ℕ :=
  .fork db8_81_63 db8_81_64

/-- A part of `db8_81`. -/
def db8_81_66 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x212107)
      (.leaf 0x15eeaf649be4a2dbc6dc2d81656afc)) (.leaf 0x2e955d8a5636ad4407c8)) (.fork (.fork
      (.leaf 0x44a58f2c47) (.leaf 0x2252a02)) (.leaf 0x295d12988fc4658b69f03d61ea816e0a3))) (.fork
      (.fork (.fork (.leaf 0x61fc2260cb) (.leaf
      (words [0x9f9088030416c0a3, 0x200fdf7edbf2988e, 0x93248d236899c47e, 0x51cf4a6ef2a592a4,
      0xa]))) (.leaf 0x15d9a524db62e110b880bf7daeac475061d6c1720af)) (.fork (.fork
      (.leaf 0x578e717377) (.leaf
      (words [0x8c23e5844016c08e, 0xad0b3f4f823d119a, 0x4ca018ecc6be35cd, 0xc8ce326ed36c91c4,
      0x14b39]))) (.leaf 0x4e5227f10a)))) (.fork (.fork (.fork (.fork (.leaf 0x228713d)
      (.leaf 0x14ae9bbc952485133894c479fe6fda7eabf291ea8b8088032c14408e)) (.leaf 0x9e94e0a470a04))
      (.fork (.fork (.leaf 0x44ce00efcb) (.leaf 0x885bf79f96e9f)) (.leaf 0x31413f09c6))) (.fork
      (.fork (.fork (.leaf 0x334293b) (.leaf 0x2c3d5d8a514955fe6ec863227e4f920b7)) (.leaf
      (words [0x78f05b829413608f, 0x656b264089ed4f58, 0xa81b10cbe637319d, 0xe63c75dbcedc75eb,
      0x70899c4a62070087, 0x8d3779b749424851, 0x32e275eca5c52ce7, 0x1878ba75d]))) (.fork (.fork
      (.leaf 0x187894e45c1980811) (.leaf 0x587a7913c69b64919b1a08e)) (.leaf 0x5d46e36dbd)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x18e2c6f) (.leaf
      (words [0x8c53d6030015a0a3, 0xb56d8862db11d850, 0x5022531148804139, 0xc5cdde4bf24291c4,
      0x57babd15d99]))) (.leaf 0x75227d119008f)) (.fork (.fork (.leaf 0x4e2db5ed87)
      (.leaf 0x13956d5b1bd8c89c7)) (.leaf 0x15ecaed52ba72f3769b7493248f1167efa80d38e099))) (.fork
      (.fork (.fork (.leaf 0x5d550327c9) (.leaf 0x4dde267129759b6b99180b6))
      (.leaf 0xc5a623288542ea05)) (.fork (.fork (.leaf 0x612ee3b713)
      (.leaf 0x52da9654ae88bc4518c89ef)) (.leaf 0x29c1288886)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2e2370f) (.leaf 0x5d3ae994fc92349020a6cc063fb1954cca0c))
      (.leaf 0x174ab0f4f1a2dd042)) (.fork (.fork (.leaf 0x610e283133)
      (.leaf 0x294536d92348f626511f8854405ae4c6562d314138e0a2)) (.leaf 0x1878af252e1b5ca2c)))
      (.fork (.fork (.fork (.leaf 0x5d554e2a21) (.leaf 0x9bbc4a5b1ac51)) (.leaf
      (words [0x93e4751ef81860b9, 0x8f0c6e633b121280, 0xff1fe4ec66d235d1, 0x2ac91a48516e88f3,
      0x10b8752ce9473c69, 0x17]))) (.fork (.fork (.leaf 0xec67593a79d28b07)
      (.leaf 0x2084ec662db11d42c8ea)) (.leaf 0x5289d927be)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x13909c6) (.leaf 0x9c044a6214fde)) (.leaf 0x22f512a8813a853e08c4)) (.fork
      (.fork (.leaf 0x5d4598ac7f) (.leaf 0x926c4058de9ee))
      (.leaf 0x52c27031298213f51d3cc6f4e49f3c1860a3))) (.fork (.fork (.fork (.leaf 0x3b94fba783)
      (.leaf 0xb0fa998f7e7b5)) (.leaf 0x88fbf29b78dba6b9358588cb625ab2bc93dc8eb)) (.fork (.fork
      (.leaf 0x5d569fb4ad) (.leaf 0x18f6c46)) (.leaf 0x5d529ff4af)))) (.fork (.fork (.fork (.fork
      (.leaf 0x272f395) (.leaf 0x2c3d5d9a7f52ba49d24c8a044a58e0c6f51027e538c8f54761efc16e0a3))
      (.leaf 0x3f7dd66d87)) (.fork (.fork (.leaf 0x7e3e0a7049) (.leaf 0x14f2a513f2d38e80e))
      (.leaf 0x4951ff8fd7))) (.fork (.fork (.fork (.leaf 0x44f546a9ef) (.leaf 0x137792ac4a5b540c0))
      (.leaf 0x14c19b7c4781aa0b7)) (.fork (.fork (.leaf 0x1718a564e018f08f5)
      (.leaf 0x9233fcdfb60a2)) (.leaf 0x53ce980dbd))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1dccee4) (.leaf 0x1abcc8c61930a56ccb61)) (.leaf 0x1b54d8c)) (.fork (.fork
      (.leaf 0x44fddceea1) (.leaf 0xa5131bd8c8c5b))
      (.leaf 0xa5852b294b3809bbcdb24a924c923c8da241116881bfd5392099))) (.fork (.fork (.fork
      (.leaf 0x3f5d19e8bb) (.leaf 0x5d524a80c0)) (.leaf 0x4de6242c71)) (.fork (.fork
      (.leaf 0xb565922bf15e4767)
      (.leaf 0x52ba7033779b648e22f9178829bfc9d8ce956fb33294e2a164a29ef82220b6))
      (.leaf 0x4429b12d72)))) (.fork (.fork (.fork (.fork (.leaf 0x490415a099)
      (.leaf 0x2252fda632b16d3f00c0)) (.leaf 0x14a3890bfd415e091)) (.fork (.fork
      (.leaf 0x53ce537241) (.leaf 0x2944c5b)) (.leaf 0x44c9dbaea1))) (.fork (.fork (.fork
      (.leaf 0x2962b3f) (.leaf 0x2bb14a38bd44a5d64c46))
      (.leaf 0x228514089f44ce2511187e53a95d3cc4651a27b81aa091)) (.fork (.leaf 0xba1)
      (.leaf 0x2c3d3779b6bfcd8e0c335b32bcd1d80b7))))))

/-- A part of `db8_81`. -/
def db8_81_67 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x103e81b) (.leaf
      (words [0xa094751ef8f540b6, 0x23eff276331b9454, 0xf1a71938a9b64932, 0xa75d2ae1d5d8a51c,
      0x1876b]))) (.leaf 0x2078f9c783)) (.fork (.fork (.leaf 0x4e5591ac5b)
      (.leaf 0x24ab1328803f2dd409f0)) (.leaf 0x3342dbc))) (.fork (.fork (.fork (.leaf 0x283cf6e75d)
      (.leaf 0x125e899440588cc29)) (.leaf 0x576625510276435c98dec4950c27b8f800b7)) (.fork (.fork
      (.leaf 0x620e7a738d) (.leaf 0x223f115)) (.leaf 0x48e540a9f8)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24af255) (.leaf 0x2e1d5e29bbc9522f512988f440600cffd6b9b11942e0b7))
      (.leaf 0x12808f0)) (.fork (.fork (.leaf 0x52b5ffafe9)
      (.leaf 0x2bb34f2a514e026db29a92ac5c2084fde62827b820c08f)) (.leaf 0x620eea9711))) (.fork
      (.fork (.fork (.leaf 0x31e54429c7) (.leaf 0x587d42e7bf)) (.leaf 0xb98533a044ece75d)) (.fork
      (.fork (.leaf 0x36f9b188a7) (.leaf 0x310170e923446620300a7e53b794548c4))
      (.leaf 0x57bcfbe7be))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b1ad89) (.leaf
      (words [0x8f5464832c1820a3, 0xafad724f8a71d200, 0xb21d8ce9f6d53621, 0x1d44ce2531017ed3,
      0x1092f49524a32469, 0x17]))) (.leaf 0x8213c5997cb9253324e901c109)) (.fork (.fork
      (.leaf 0x620dbeedb1) (.leaf
      (words [0x8cc452a0710307ab, 0xafac285922bf5200, 0xa922f91786fc3699, 0x1658a2be3502a514,
      0x66bb359884b]))) (.leaf 0x52ba6f325792048da27d116880bf7dd40e9e62827b91840c3))) (.fork (.fork
      (.fork (.leaf 0x29c528a887) (.leaf 0x4dde26712962da88542c0b6))
      (.leaf 0x30f15dba79c5c2206d7363da99c15a0a5)) (.fork (.fork (.leaf 0x66970f3847)
      (.leaf 0x2eaaeb2)) (.leaf 0x2e21255894b6998f47cf)))) (.fork (.fork (.fork (.fork
      (.leaf 0x310b883) (.leaf
      (words [0x75a06002dc14408f, 0x88e9f847a23a8f7e, 0xa81ae6cc863c31c1, 0x803f69faefcb75eb,
      0xd892ac5e22e910a8, 0x1754ba75c4ec515]))) (.leaf 0x2c433779b6bfd18e0c335b32bcd1d80b7)) (.fork
      (.fork (.leaf 0x7e1e2fb171) (.leaf 0x528a6ef10a62d311c14408f)) (.leaf 0x44298b4c46))) (.fork
      (.fork (.fork (.leaf 0x36bd6aeafd) (.leaf 0x28851ea0c0)) (.leaf 0x5c4626b1297fab5a58e0c49))
      (.fork (.fork (.leaf 0x2e215e49c644d2010b5d) (.leaf 0xc71))
      (.leaf 0x162b9c044a623cffc7e5b1ed8a29c7)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15e8af2) (.leaf 0x5d2a94738a9c0493a48f13e894c40600cff259f271c1820b6))
      (.leaf 0x310170e92f3b754548fe)) (.fork (.fork (.leaf 0x3f85b12d6b) (.leaf
      (words [0x10706a032c1580a3, 0x8e8c6462db11942c, 0xe026ed25588fc405, 0xa5587abcb4aca51c,
      0x1876b]))) (.leaf 0x29613979c1cdba4ad24a923c4a6217103501a7241860af))) (.fork (.fork (.fork
      (.leaf 0x4e0cf967ad) (.leaf
      (words [0xc5b628841c16c099, 0xfbefdb78d37e1b5c, 0x5d22dd13388fc401, 0xb64a724a924691b4,
      0xa29e44f1a7013779, 0x19aeb8757629594]))) (.leaf 0x15eca514dd9d8cc6e)) (.fork (.fork
      (.leaf 0x612ebe75e9) (.leaf 0x4f4e4a8fdf7e53acdd3cda463c280d3f29443d6044014608e))
      (.leaf 0x3a50f18782)))) (.fork (.fork (.fork (.fork (.leaf 0x29e94f2)
      (.leaf 0x22651297ed044016c08f)) (.leaf 0xb15d4029f94a58be45e224311b)) (.fork (.fork
      (.leaf 0x5296243117) (.leaf 0x528a2e0eb3632316988e9c7))
      (.leaf 0x925447d42ca04475030416e098))) (.fork (.fork (.fork (.leaf 0x4e5d46ea05)
      (.leaf 0x9bbc4a62000d5)) (.leaf 0xa51c9a24a9236899c40df9ac53)) (.fork (.fork
      (.leaf 0x19aea7f4f49994947) (.leaf 0x491a2020a3)) (.leaf 0x5d3527a8f4))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x824411a089042) (.leaf 0x4952252fda46684401820a3))
      (.leaf 0x1628aec492942c8ea)) (.fork (.fork (.leaf 0x2c5aecd)
      (.leaf 0x14b89c7ce31db8c835b1ad59204900)) (.leaf 0x5795904c71))) (.fork (.fork (.fork
      (.leaf 0x4a7527a8cf) (.leaf
      (words [0x8b9443044420c0c0, 0xb4cccf4fc27b91d8, 0x956265129829ba81, 0xe8cdde6db2a492fc,
      0x162a9]))) (.leaf 0xc3c5c4a94725588bbffdfdea165079f28eb60d506182bc14a099)) (.fork (.fork
      (.leaf 0x15e292544798dc7bf) (.leaf 0x4dda6d8fdf759b16d4040a3)) (.leaf 0x6c62820f600a2))))
      (.fork (.fork (.fork (.fork (.leaf 0x52dc1960ad) (.leaf
      (words [0x8a440e2038fc678d, 0xe34da4533a885278, 0xe0253917a8bc446d, 0xa7d8a29e53d69e84,
      0x19aeb]))) (.leaf 0x5d564aa8f5)) (.fork (.fork (.leaf 0x620654b25f)
      (.leaf 0x24871144fc271c196098)) (.leaf 0x611d918c82))) (.fork (.fork (.fork
      (.leaf 0x36258bac2b) (.leaf 0x15eca514dda6daec6637b11d4409c7)) (.leaf 0x125692648ee20409b))
      (.fork (.leaf 0x10447fa3fa9ad678e) (.leaf 0x528a6ecec9))))))

/-- A part of `db8_81`. -/
def db8_81_68 : Bank ℕ :=
  .fork db8_81_66 db8_81_67

/-- A part of `db8_81`. -/
def db8_81_69 : Bank ℕ :=
  .fork db8_81_65 db8_81_68

/-- A part of `db8_81`. -/
def db8_81_70 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1720b7) (.leaf 0x14c178c3b21d7a7df))
      (.leaf 0x2e955d8a5636954407c8)) (.fork (.fork (.leaf 0x44058a2c47) (.leaf 0x9b6bfadfbeeb3))
      (.leaf 0x66bae354c3a5c445991e9c7))) (.fork (.fork (.fork (.leaf 0x5d542220c1)
      (.leaf 0x294737792344a6202ec6623a8841820b6)) (.leaf
      (words [0x7b5084830416e0ad, 0x890c295342860f80, 0x6f1b5ed86660b141, 0xb6ca7246d10c7fa3,
      0x14a59]))) (.fork (.fork (.leaf 0x530672b36d) (.leaf 0x4e526d8c5a))
      (.leaf 0x82637d1990b9c5382511030110)))) (.fork (.fork (.fork (.fork (.leaf 0x224311f)
      (.leaf 0x14a29e94e324a92428bd44a623d1187ed36b98a2a204f71f201940c1)) (.leaf 0x5d56c533d1))
      (.fork (.fork (.leaf 0x442dfbefcb) (.leaf 0x29e54a29bb3f78f600a2)) (.leaf 0x3ff11e88b8)))
      (.fork (.fork (.fork (.leaf 0x3086905) (.leaf 0x310571092fbb79458900))
      (.leaf 0x2e2125689536998f47ca)) (.fork (.fork (.leaf 0x30847e1) (.leaf 0x14c09cacdd9d8e0ad))
      (.leaf 0x4e35b5cd89))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1892c47)
      (.leaf 0x29594a29b63fa18e2c47)) (.leaf 0x4e426f911075c)) (.fork (.fork (.leaf 0x497db5ed7d)
      (.leaf 0x19aea81cf4a2f917888dc4058f09c6)) (.leaf
      (words [0xb2a4f7030c16e09b, 0x206ffc6d231e1890, 0x5e228112a88f442a, 0xcace2a6ef24e923c,
      0x2c515db9])))) (.fork (.fork (.fork (.leaf 0x58a50327bf)
      (.leaf 0x9cacdde267129759b6b98b40b6)) (.leaf 0xc3c53d26ef24a8b84409892a67)) (.fork (.fork
      (.leaf 0x7e1ec5761f) (.leaf 0x2eab254)) (.leaf 0x4479d92ea1)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb1758b2c55628) (.leaf 0xb0f52c2549255894c47d8b6c514fc830016e0a3))
      (.leaf 0x13c69bb4db14047aa)) (.fork (.fork (.leaf 0x5c4626b12b)
      (.leaf 0x174cb87587e49913288fbb21d66d8c6c435c997c7cf)) (.leaf 0x49ac1a8098))) (.fork (.fork
      (.fork (.leaf 0x58a54e2a17) (.leaf 0x1377894ba55ae4c51))
      (.leaf 0x30854c1a524e5e6df133894c46a23110d8803af58a4a0906683001720a3)) (.fork (.fork
      (.leaf 0xc7a6383171890af5) (.leaf 0x1179)) (.leaf 0x611e9814b9)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x4a024f927893a) (.leaf 0x89fc42814608e)) (.leaf 0x4149fb4e95))
      (.fork (.fork (.leaf 0x58ad996c71) (.leaf 0x29f94f3a56528a535255926c901fe6ec8638288142e0b7))
      (.leaf 0x14ff9c04dde48111e632316d41aa024e4830c1720af))) (.fork (.fork (.fork
      (.leaf 0x3a54f1a783) (.leaf 0x2e1d5d8a59d2b294536c92a491a23f1017febfc93e08f445c9ef820e0b6))
      (.leaf
      (words [0x8113e51ed015e0a3, 0x444a0c5012071034, 0x46e230fdf6d8a8a9, 0x20c5ea2f11708904,
      0xc6952c97e4af24c9, 0x435daa8053067a33, 0xc3c61dac]))) (.fork (.fork (.leaf 0x58ae9ff4a5)
      (.leaf 0x587a9e480e)) (.leaf 0x61fe2ff132)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9c84e3a71938a) (.leaf 0x2e215d892544ce25311e8043ff18b60c0)) (.leaf 0x51128614089f0))
      (.fork (.fork (.leaf 0x611e027009)
      (.leaf 0x2c3f5d9a574f224a923a88f44522030497febf518f4c7859fa718f94098)) (.leaf 0x3ff1b4ed68)))
      (.fork (.fork (.fork (.leaf 0x445541a9ef)
      (.leaf 0x1377952c91a2f9178894ba81bf4df86d5b5f58f6c294f82310f900c0))
      (.leaf 0x19a2a794f2de2ccbe)) (.fork (.fork (.leaf 0x2bdd4a49bc3b218e08eb)
      (.leaf 0xaf252e271938a641311d4189ef3d6032813208f)) (.leaf 0x611db76dae))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1d7cebc) (.leaf 0x125489944a5fb4dfb6beacac1820a3))
      (.leaf 0x2018fda)) (.fork (.fork (.leaf 0x442dd66e9f) (.leaf 0x61f6c3f4a2637b11942c0b7))
      (.leaf 0xb1552b27153809bbc91e2531148854409f9ab3f4e382b414608e))) (.fork (.fork (.fork
      (.leaf 0x37dd28e8a7) (.leaf 0x2947377894c4511d40b6)) (.leaf 0x5d56e955d8a563ffdb4e7c8))
      (.fork (.fork (.leaf 0xa2c4fd27c139075b) (.leaf 0x9b63f594400a3)) (.leaf 0x45be282dbd))))
      (.fork (.fork (.fork (.fork (.leaf 0x44f41aa08f) (.leaf 0x9b631958b6c33))
      (.leaf 0x1878af245ba23cdaf642b11d45675b)) (.fork (.fork (.leaf 0x528e497241)
      (.leaf 0xbaad28a6ee08f)) (.leaf 0x3af0f68782))) (.fork (.fork (.fork (.leaf 0x249eb2b)
      (.leaf 0x2bd14bda59ce41fdeb59)) (.leaf 0x6112e3170eaedd3066df1337641efc1aa091)) (.fork
      (.leaf 0x2ea96289e845e2098b9d) (.leaf 0x5d3ebb14ac92abff1b487c8))))))

/-- A part of `db8_81`. -/
def db8_81_71 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3f11f80fbc7dc)
      (.leaf 0x5d2a9e54a39e345b9fe4a17)) (.leaf 0x1f8cb165401bee81c)) (.fork (.fork
      (.leaf 0x4db58cac5b) (.leaf
      (words [0xba24fa20701aa0ca, 0xb70da562d311d850, 0x401dcaede6fa36f1, 0x28c91a2f1116885c,
      0x8e9c0ca924d525f9, 0xdd5eca5ccf427293, 0x1712b8858beb])))
      (.leaf 0xa584e2a48f13e894c46538c0c3))) (.fork (.fork (.fork (.leaf 0x24ed01e751) (.leaf
      (words [0x9c7088041c16c0a3, 0x8b6c2959228b1408, 0xb79d3ed886b4b2f9, 0x8dc406014ff27efb,
      0x3a8bd450227d1298, 0xd929d94d497a4a32, 0x3ac5f4b7a51cf466, 0x1750ba55c])))
      (.leaf 0x15db7febfa1fbce946de36e9ad28ed)) (.fork (.fork (.leaf 0x61ee79738f)
      (.leaf 0x1fe4ec650b23a8f7c0b6)) (.leaf 0x33494f39e43c6198093d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x928493a49924a) (.leaf 0x24a9243894bf682200c1)) (.leaf 0x449a224eb6753)) (.fork
      (.fork (.leaf 0x4e56022fdf) (.leaf 0x294536d92648ea26511f8033f79b5ec6462d280816c0a2))
      (.leaf 0x36b92028a4))) (.fork (.fork (.fork (.leaf 0x31453f29c7) (.leaf 0x161e9ca4dde2520c0))
      (.leaf 0x1878ba7cf222e11037f9a99c16e0ad)) (.fork (.fork (.leaf 0xb6059c2c195e4893)
      (.leaf 0x4951ffaff2)) (.leaf 0x61ee71ed8c))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1ad4d68) (.leaf 0x2bdd4a39bbbb218e08ec)) (.leaf 0x8033b69b5cc825ab28a91fc0cd))
      (.fork (.fork (.leaf 0x6115b72daf) (.leaf 0x587a718d73637a9994409f84dea21d01e0b7))
      (.leaf 0x2c594ae9c14de64ab24091b4436206ffc6d231e13e29c73e4030c16e099))) (.fork (.fork (.fork
      (.leaf 0x27ed19e889) (.leaf 0xc5b623a88142c9c7))
      (.leaf 0x7e33f0d5dba79cf5a2e9103667b1b94e6a67502a33415a0a5)) (.fork (.fork
      (.leaf 0x66b6eab719) (.leaf 0xbaad87e266c7b)) (.leaf 0x48e58b4c50)))) (.fork (.fork (.fork
      (.fork (.leaf 0x30f7877) (.leaf 0x1886c4261fa54b25f6fd37e1b5cd7d))
      (.leaf 0x4db5dceeb5633ad99612af3)) (.fork (.fork (.leaf 0x66b62f313d)
      (.leaf 0xa564e567011008093b9188ea214f8271818208f)) (.leaf 0x5761ff8ff2))) (.fork (.fork
      (.fork (.leaf 0x32356c2af3) (.leaf 0x4dde252d68)) (.leaf 0x89e44a6202eb36b582e415e0a3))
      (.fork (.fork (.leaf 0x1712af34e3a014b57) (.leaf 0x15e8))
      (.leaf 0x587ebb138188fc429fe69f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x146ea35) (.leaf 0x14b09c5491e25300d595a7181820a3)) (.leaf 0xb174941d928f0)) (.fork
      (.fork (.leaf 0x3b75b62d61)
      (.leaf 0x5c7abdd5eca594e024d5268928c8f246d17c88b4452216fef7edacac14608e))
      (.leaf 0xaedd2c271524a923c4fe253103502a718186099))) (.fork (.fork (.fork (.leaf 0x24767b1)
      (.leaf 0x1377894c4041820b6)) (.leaf 0x15dba51cdbe2e0c5a624a88415e0a3)) (.fork (.fork
      (.leaf 0x5d56c535d9) (.leaf 0x11e88ea4611efcf5878d)) (.leaf 0x5c452028f4)))) (.fork (.fork
      (.fork (.fork (.leaf 0x29734b7) (.leaf 0x44a5ffa0c0)) (.leaf 0xaecce0e6f2fe1)) (.fork (.fork
      (.leaf 0x4e3626b10d) (.leaf 0x528a2e111f632316988e9c7)) (.leaf 0xa5c490a22cc65))) (.fork
      (.fork (.fork (.leaf 0x4dbd41ea05) (.leaf 0x295b3949bbc4a6200ea0)) (.leaf 0x44cdae69f1))
      (.fork (.fork (.leaf 0x334093f)
      (.leaf 0x61daa074fca57cf5a7012a5937c9aa49924a8bc445a0a4c5b59584401820a3))
      (.leaf 0x610c1aa0ca))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2017009)
      (.leaf 0x4e5270326b88b442e200dfb6de36e1af8c474fa035414408f)) (.leaf 0x40d1f28eb8752)) (.fork
      (.fork (.leaf 0x53d5e32ebf) (.leaf 0x2264c6f)) (.leaf 0x28c13e875a))) (.fork (.fork (.fork
      (.leaf 0x45ed28e8c5) (.leaf
      (words [0xa714f8233510c0c0, 0x252ea06fc3331990, 0xdb654925f8bc44ce, 0xf852c27a33c89bbc,
      0x2c5b62aa]))) (.leaf 0xa51cdbe4ab24a91b4479442a0f3db82dc15e0a3)) (.fork (.fork
      (.leaf 0x271923888636218b87b1)
      (.leaf 0xaf74dde23d1008083f79ae4c65623a8593f00c105b02b413008f)) (.leaf 0x89936b9904c47))))
      (.fork (.fork (.fork (.fork (.leaf 0x4f1c20e0a3) (.leaf 0x15eea51cdde252fda))
      (.leaf 0x440588e9ef)) (.fork (.fork (.leaf 0x5d5e54f257) (.leaf 0x17559bb49514420b7))
      (.leaf 0xcca63d31458669c7))) (.fork (.fork (.fork (.leaf 0x7e3d746b99) (.leaf 0x5762252eb2))
      (.leaf 0xa51bfcdfd67bf)) (.fork (.leaf 0x3c71d98d5f) (.leaf 0x533a038f7c75a))))))

/-- A part of `db8_81`. -/
def db8_81_72 : Bank ℕ :=
  .fork db8_81_70 db8_81_71

/-- A part of `db8_81`. -/
def db8_81_73 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xece765)
      (.leaf 0xc3edd46e255d992544781800b7)) (.leaf 0x187caf452f1b62a30)) (.fork (.fork
      (.leaf 0x45ed996c49) (.leaf
      (words [0xa3a51b27d11fc0d5, 0x904c5a628b11d850, 0x7edb78daf6c335f1, 0x85c401fbcee574f3,
      0x6d93745f62811168, 0xdd5eca5b4f4e7033, 0x19acb8c58beb])))
      (.leaf 0x576ea0538a92144fa25311e88cc02138c0c3))) (.fork (.fork (.fork (.leaf 0x66b42220d5)
      (.leaf 0x528e6ef246894c4001820b6)) (.leaf 0x15dba51bfcc1720af)) (.fork (.fork
      (.leaf 0x5c3e717381) (.leaf 0xb87497a00effd7eb3b79bf4df86d7b5a14548b9))
      (.leaf 0x32316c6af2)))) (.fork (.fork (.fork (.fork (.leaf 0x22e7171)
      (.leaf 0x9e94e024a92468bd414d8f0c70632b16941a8f506082b014408e)) (.leaf 0x447e21608f)) (.fork
      (.fork (.leaf 0x490dfd6fd7) (.leaf 0x14f2a514e3e6ef1007ef3f2d88ea16)) (.leaf 0x3f5d1988b8)))
      (.fork (.fork (.fork (.leaf 0x7e1d28a941) (.leaf 0x2c554fe538a4f510e81f)) (.leaf
      (words [0x11105b829413608f, 0x656a674f723f8fc0, 0x5a58dcc676152d61, 0xb844a5ffeede6d8b,
      0xaea52cdba4ad2468, 0x1d5eca7a52ea9714, 0xb30f174eb89dc42e, 0x66]))) (.fork (.fork
      (.leaf 0x30fc81d) (.leaf 0x4f266ed36c)) (.leaf 0x5cf2c9937a891))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x190ac83) (.leaf 0x5d524a8ffd6d331e8f940c1)) (.leaf 0x3f6965409b))
      (.fork (.fork (.leaf 0x2a02df9) (.leaf 0x2e375d9a575289ff8a16502271c1800b7))
      (.leaf 0xa584e2a49924791c48de27d1296242cf81800a5))) (.fork (.fork (.fork (.leaf 0x30fe819)
      (.leaf 0x1377894c4518c8c5b623a85919a0b6)) (.leaf
      (words [0x11106182dc14a09b, 0x446a185079f20f80, 0x95a267114881b119, 0xedd3f29614ae9e84,
      0xa]))) (.fork (.fork (.leaf 0x61eee9f715) (.leaf 0xbaac4ca2000b7)) (.leaf 0x58ad2888ed))))
      (.fork (.fork (.fork (.fork (.leaf 0x2e3f719)
      (.leaf 0x58a2bb125592545e22151008263ff1f96da46b9b1f98f0c47462030016e0a2))
      (.leaf 0x6122e3d26e936450227d13c6de27d503e7e0)) (.fork (.fork (.leaf 0x61fe2fb133) (.leaf
      (words [0xc2951a27b927c78d, 0xd8cebc6dfb5798b4, 0x462200fde7e5bb71, 0xcacdde6db29e899c,
      0x86c4161dee9d4c09, 0x18]))) (.leaf 0x44a1ff8fca))) (.fork (.fork (.fork (.leaf 0x66954d2a37)
      (.leaf 0x26ef16f894b6318b4c46)) (.leaf 0x44fa2787e1)) (.fork (.fork (.leaf 0x493a474b25)
      (.leaf 0x16560d5)) (.leaf 0x14ae9c0c93248512888f4452200a164f71f28f1875b088830013008f))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2821408a02)
      (.leaf 0x24a924a8803f518e0c5b)) (.leaf 0x13d09c048d9d6aa02)) (.fork (.fork
      (.leaf 0x6205992c83) (.leaf 0xba54dda538c6f59f288142e0b7)) (.leaf 0xaedce066eea03))) (.fork
      (.fork (.fork (.leaf 0x3fccf7e78d) (.leaf 0x14b0a514db225310a880bfc9ae49c747a1ed41820b6))
      (.leaf 0x29fd4fc8bec46e0a104c7f7a07103078f)) (.fork (.fork (.leaf 0x620e9ff4b9)
      (.leaf 0x5061efc16c0ad)) (.leaf 0x7f923b4f7c78d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27a73d1) (.leaf 0x11298803ff1fb4da662328802200b7)) (.leaf 0x113e88b4431d40c48))
      (.fork (.fork (.leaf 0x495e257103) (.leaf 0x2c3f37692a4405ffaa044e3044416e08e))
      (.leaf 0x299901c75a))) (.fork (.fork (.fork (.leaf 0x48e540a9fb) (.leaf 0x1377894ba818de0c0))
      (.leaf 0x14a39b7c5ba27913388f4429fd2fe07e5bad18b80a3)) (.fork (.fork
      (.leaf 0x1848a5d4e39dbc8ff) (.leaf 0x1115)) (.leaf 0x530272936c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1f9afcb)
      (.leaf 0x1754af757626ef26a92a48e2228ffd7f93b21b4cc643e5032c1820b6))
      (.leaf 0x94049f203ceb6751)) (.fork (.fork (.leaf 0x4db5d7aeb3) (.leaf 0xb0fd3ce94480f))
      (.leaf 0x2715247894c409fb6b2a4e3030415a0a3))) (.fork (.fork (.fork (.leaf 0x411527a8bb)
      (.leaf 0x26ef36d92ac50a252da663d27c11880c0))
      (.leaf 0x9e9492a46d1037fe31e14468ed4439f20186091)) (.fork (.fork (.leaf 0x3b81d48785)
      (.leaf 0x13819b64956202d72)) (.leaf 0x117a894c4053e08c4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x49a41aa099) (.leaf 0x24ab1297ed31958b60c0)) (.leaf 0xa5182e415e0a5)) (.fork (.fork
      (.leaf 0x57c64db24f) (.leaf 0x5d5696137692a48f223f04f76327c51e80b7))
      (.leaf 0x310571092fbb75458900))) (.fork (.fork (.fork (.leaf 0x2e9eb99) (.leaf 0x35cd88e08e))
      (.leaf 0x298336f899c4a01aa091)) (.fork (.leaf 0x25011e08a5) (.leaf 0x1755b16cf4a2f504e))))))

/-- A part of `db8_81`. -/
def db8_81_74 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11768b9) (.leaf 0x4dda6d80a2))
      (.leaf 0xb9e5932c2537c892)) (.fork (.fork (.leaf 0x52b58f2c65)
      (.leaf 0x528e6daff3637b1181800b7)) (.leaf 0xaecd2f270124789f44a5fdce9e501a724f940c3))) (.fork
      (.fork (.fork (.leaf 0x29cd03675d) (.leaf 0x52da947377894a7c41820b6))
      (.leaf 0x136f66031c14069c7)) (.fork (.fork (.leaf 0x66b67a3395) (.leaf 0x30415808f))
      (.leaf 0x44798e2c46)))) (.fork (.fork (.fork (.fork (.leaf 0x24df26b)
      (.leaf 0x2bb1255894bf6988e110)) (.leaf 0x1988c74)) (.fork (.fork (.leaf 0x576dffeff5)
      (.leaf 0x5c62e1d3779b6c9a24bd11e76f23f8f5811106a832c15a0a2)) (.leaf 0x5d522f7128))) (.fork
      (.fork (.fork (.leaf 0x33254e29c7)
      (.leaf 0x4e55fbcb9c592299940aa024e3a21d03480e3e51ed4f540a2)) (.leaf 0x492e23e0b7)) (.fork
      (.fork (.leaf 0x227d1168863a818908c3) (.leaf 0xcd6dd32e951017ebbf2998a0a2))
      (.leaf 0x61fe54925f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b76db9) (.leaf
      (words [0x8c908804181820b6, 0xa6ff276333158dc, 0x5e2287132894c452, 0xc47e1a7ad3909b64,
      0x1f8cf]))) (.leaf 0x1efcf6a75b)) (.fork (.fork (.leaf 0x3f0edfb)
      (.leaf 0x2944c6f63230a1738afd4662219030764)) (.leaf 0x296138a923c4a4180098))) (.fork (.fork
      (.fork (.leaf 0x2e5527a893) (.leaf 0x26ef12963da85cf920b6))
      (.leaf 0x497e4791358033fbdfacee76beb5adabec65623ad815e6a30515283d2048cd)) (.fork (.fork
      (.leaf 0x7e27103877) (.leaf 0x9c0cdb14400c1)) (.leaf 0x7e1ec5f61e)))) (.fork (.fork (.fork
      (.fork (.leaf 0x33679af) (.leaf
      (words [0x11106002dc14408f, 0x38e8ec461221cf54, 0x5c98f6c4750ba7b9, 0x1ec42a200fda6d23,
      0xf0aec52c27a12a49, 0xc3f5d3ae275]))) (.leaf
      (words [0x9c849f2294f920a5, 0x854b9859c2c19404, 0x501fbcf187593169, 0xf653d27033789b6c,
      0x33595f0a]))) (.fork (.fork (.leaf 0x4dbe487239) (.leaf 0x294510062d311c14408f))
      (.leaf 0x308d4b89c63b71906905))) (.fork (.fork (.fork (.leaf 0x3b956c2b07)
      (.leaf 0x1755b1757b295d4a39e84db628113e88b3f6dd64e9f50228081580a3))
      (.leaf 0x53066df13c894b1914080d5)) (.fork (.fork (.leaf 0x171eaf9450a02cb63) (.leaf 0xa21))
      (.leaf 0x1878aec53ce2e11006b9a99c15a0a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1656b27) (.leaf 0x29593d69c0490a28112988f4401fb4fca6d503001580a3))
      (.leaf 0x19aeb8d49a9dcaa36)) (.fork (.fork (.leaf 0x4405afad73) (.leaf 0x528e6eec6f))
      (.leaf 0xba652c2715378923c8ea47116f894b3018fec484e3030c16e0ad))) (.fork (.fork (.fork
      (.leaf 0x4f5d03e7b1) (.leaf 0xb885c3a96739092345ba23cfef59fa8c11e20ca))
      (.leaf 0x2e9d74cb8c53ce700c74)) (.fork (.fork (.leaf 0x6216c5b5e7) (.leaf
      (words [0xaf34f824101a808e, 0xe3aeda75e36316ac, 0xdb248d13288fc14d, 0x5b52ce71d38a9bb4,
      0x82c4061fae9d710a, 0x334b8]))) (.leaf 0x52e545aa0c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a07501) (.leaf 0x9bb44a5fbefcb)) (.leaf
      (words [0x81c40d1ed4f1a0c3, 0xfdefd4629a8811d8, 0x4a6243114881bff1, 0x7e52b694b2558bc4,
      0x162ba]))) (.fork (.fork (.leaf 0x54062fb119) (.leaf 0x9b6c5ba23c9ee))
      (.leaf 0x52bc1800ac))) (.fork (.fork (.fork (.leaf 0x52bd446a0f)
      (.leaf 0x272b37792345c2252ee4759ba558dec51)) (.leaf 0xaf24932240c70)) (.fork (.fork
      (.leaf 0x8f44752309170891) (.leaf 0x9f1)) (.leaf 0x4a75982c50))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x20a704d) (.leaf 0x13d292a490e2f51297ed3f551ea8b808383281820a2))
      (.leaf 0x4a9e4ae9fb)) (.fork (.fork (.leaf 0x6115dcaedb) (.leaf 0x18dec46))
      (.leaf 0x528a6ed36c))) (.fork (.fork (.fork (.leaf 0x279a93f) (.leaf 0x137792f44a54420c0))
      (.leaf
      (words [0x81106a830c14a08f, 0x418a024e3a41519a, 0x3058f0b98533a8ed, 0xa0bff1fe6ec96d23,
      0x6d92ac8f62e91708, 0x19acb15529678d3]))) (.fork (.fork (.leaf 0x2e247c9)
      (.leaf 0x26d8c5b628b0a415808e)) (.leaf 0x4e36012fde)))) (.fork (.fork (.fork (.fork
      (.leaf 0x57641820b7) (.leaf 0x294738f9bbc4a6202c5a623a8841820b6))
      (.leaf 0x30f15e2aedcdba26b1216d7a8b1454a043df832c1820a5)) (.fork (.fork (.leaf 0x668653726f)
      (.leaf 0xb1558a26ed2548a044618f2a214fc044016c098)) (.leaf 0x36f420e0d4))) (.fork (.fork
      (.fork (.leaf 0x3a7d88ec33) (.leaf
      (words [0x8ea4431ef8f540d5, 0x984c8d51b28d11ea, 0x6f1b74db86c6b5a5, 0xf53c71e34ee574a3,
      0xc08a04052024ff37, 0x5c72bd94]))) (.leaf 0x5c4ddb8eda)) (.fork (.leaf 0x129a9254901afa9f8)
      (.leaf 0x1713af24e32267008))))))

/-- A part of `db8_81`. -/
def db8_81_75 : Bank ℕ :=
  .fork db8_81_73 db8_81_74

/-- A part of `db8_81`. -/
def db8_81_76 : Bank ℕ :=
  .fork db8_81_72 db8_81_75

/-- A part of `db8_81`. -/
def db8_81_77 : Bank ℕ :=
  .fork db8_81_69 db8_81_76

/-- A part of `db8_81`. -/
def db8_81_78 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x14a0a3) (.leaf 0x6d73209852b59))
      (.leaf 0x2794d89)) (.fork (.fork (.leaf 0x208ecc5) (.leaf 0x14a29b6c4a6202c46))
      (.leaf 0x44a62029ef))) (.fork (.fork (.fork (.leaf 0x5c641aa0c1) (.leaf
      (words [0x8c93df1ed41820b6, 0x8a0a7051724091e8, 0xb19b5eda46c6b1b9, 0x2a44ca23eff276f3,
      0xa39c7cdde6d925e9, 0x1755b87578ebb14]))) (.leaf 0x7e2ae9929c78d3c614d093c)) (.fork (.fork
      (.leaf 0x52b670336d) (.leaf 0xbaad76672938092a36918f0c464f723d016c08e))
      (.leaf 0x174cb0fcf222e1044)))) (.fork (.fork (.fork (.fork (.leaf 0x2233117)
      (.leaf 0x9e9495248717a894bf69faa8f545c03281820a2)) (.leaf 0x88bc434146091)) (.fork (.fork
      (.leaf 0x3f0ef1d) (.leaf 0xa514e3a71937788fc401ae6c47)) (.leaf 0x7fea3d51707c9))) (.fork
      (.fork (.fork (.leaf 0x5d2d2768f5)
      (.leaf 0xaf757b2bb14c1a574e524a924e8854401fb6c70510030014408f)) (.leaf 0x3e51f00f5878e))
      (.fork (.fork (.leaf 0x308926889e36e19187df) (.leaf 0x9b635cc13008e)) (.leaf 0x35415a0a3)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1856c29)
      (.leaf 0x52b2485240894c401fb4ec86d52cf815a0a3)) (.leaf 0x3f0cf1b)) (.fork (.fork
      (.leaf 0x48ddb0ed7d) (.leaf 0x3f29b54d72)) (.leaf 0x52c271524b923c4a5fdcc5d59527181860b9)))
      (.fork (.fork (.fork (.leaf 0x576cf967c1)
      (.leaf 0xb874dde4bf2548854401fb6edc7643acdb1ad8662d03281800b6))
      (.leaf 0x2ead3d28bd23d51da8bb)) (.fork (.fork (.leaf 0x66c6c5f5f1) (.leaf 0xbaac95016c0a3))
      (.leaf 0x5d3608affc)))) (.fork (.fork (.fork (.fork (.leaf 0x2be35ef) (.leaf 0x4a913f08f5))
      (.leaf 0x5d5d4468f7)) (.fork (.fork (.leaf 0x58862e3121)
      (.leaf 0x2e2b4a29b6c91a47b2388b8447e214ee562d28d938e0a2)) (.leaf 0x3f29d3cd7262327b918408e)))
      (.fork (.fork (.fork (.leaf 0x579545aa19) (.leaf 0x1377894bacdd2ac51)) (.leaf
      (words [0x7c83df1ea81720a3, 0xfa8ec876331b8f9e, 0x93246d12a8803ffd, 0xf4576a9493809bc4,
      0x1710a]))) (.fork (.fork (.leaf 0xc78637316988caf3) (.leaf 0xffd)) (.leaf 0x610d91ac82))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x48224092008fe)
      (.leaf 0x57ba9473777f93a558e07be)) (.leaf 0xdf66d335f9ac28a6)) (.fork (.fork
      (.leaf 0x57b591ac6f) (.leaf 0x2ea174aaec528e6ed24e923c5b9fe60b7))
      (.leaf 0x576671538092144a5fdcc5d59528093920c3))) (.fork (.fork (.fork (.leaf 0x1b7a7e3)
      (.leaf 0x5c6270126a92a31ec182098)) (.leaf 0x4e4271526191cb5fd2048cf)) (.fork (.fork
      (.leaf 0x57be9874a5) (.leaf
      (words [0xb6056828c13008e, 0x3dc9c74662070f7e, 0xac98f4c4659227e1, 0x2148ea202fd47e53,
      0xa574f466ed36c9]))) (.leaf 0x5c46012ffc)))) (.fork (.fork (.fork (.fork (.leaf 0x26f1376)
      (.leaf 0xba757669fd4a292749319948ec3df04401800b7)) (.leaf 0xc3e57a2978a30)) (.fork (.fork
      (.leaf 0x5d2e086ffd) (.leaf 0x5d5294536c92a3ff5fd2da66b431e8f180c1))
      (.leaf 0x13d29c0c8e1d64a04))) (.fork (.fork (.fork (.leaf 0x44053f29ef)
      (.leaf 0x4dde4ab12963da330f920c0)) (.leaf 0xc3b5d4279729a8243a9501e107)) (.fork (.fork
      (.leaf 0x126892048d98a08cf)
      (.leaf 0x66b2e2170eb1452f695d381952493648cdf86be33218eac5046620710307b4))
      (.leaf 0x4979b5cd7c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d4ae9f)
      (.leaf 0x4952252fda6d3acac1820a3)) (.leaf 0xaedce0d446a08)) (.fork (.fork
      (.leaf 0x4045dcae95) (.leaf 0x2c3d4a2637b1915fa9bd))
      (.leaf 0x66cb35d71ea8152b27ad3d293749014089c8))) (.fork (.fork (.fork (.leaf 0x369d1ee8a7)
      (.leaf 0x138b92fc92a2531006d331e81800a3))
      (.leaf 0x2e9d74ab88576e9592568953fd1d90c7050c1f001860b7)) (.fork (.fork
      (.leaf 0x8fe4662309148753) (.leaf 0x4db2200a20)) (.leaf 0x53c820c0ac)))) (.fork (.fork (.fork
      (.fork (.leaf 0x44a418208f) (.leaf 0x578e9733d09c74ddd990c6562828c54049c7088830016e0a2))
      (.leaf 0xaf1529272138a8994019fd4c85633b17415e091)) (.fork (.fork (.leaf 0x4f2e53f23d)
      (.leaf 0x52898b608f)) (.leaf 0x3e51efcf5878d))) (.fork (.fork (.fork (.leaf 0x2476b2b)
      (.leaf 0x2bb1255894bac9d3cc46)) (.leaf 0x14c29b7c4d62520d5)) (.fork
      (.leaf 0x17509e645d2090b95) (.leaf 0xb0f4dddfe6ebc75931c11d80b7))))))

/-- A part of `db8_81`. -/
def db8_81_79 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf827bf)
      (.leaf 0xaecce026ef24c91b285d1d80a3)) (.leaf 0x3f1562aa7f37d54e481a)) (.fork (.fork
      (.leaf 0x4a6d97ec51) (.leaf 0x15eeaf652da6db26a92fc946474eda6d7b2098cac5a61424091fc7ab))
      (.leaf 0xa8152ba71538092148da23310b4f7a72415e0a3))) (.fork (.fork (.fork (.leaf 0x23acf7e751)
      (.leaf
      (words [0xc8362db0a54080a3, 0xfbeee46de3621afa, 0x8ea2fb14089f4405, 0xf652e26d92a5934c,
      0xcd761f6c5f5eea]))) (.leaf 0xaedc40416e08f)) (.fork (.fork (.leaf 0x610e72f38f)
      (.leaf 0x11788803a853dc8c2)) (.leaf 0x3f1574c94e3c654ce93c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x247b23b) (.leaf 0x576294511e62382b414408e)) (.leaf 0x20a4fda)) (.fork (.fork
      (.leaf 0x4de5feafe1) (.leaf 0x587e9594a27f931c58b608f)) (.leaf 0x31ed4409c6))) (.fork (.fork
      (.fork (.leaf 0x2e754e29bd) (.leaf
      (words [0xa174fca510eb40a2, 0x2010166de29c54cc, 0x8ea4711788b845ba, 0xca4e064df2689234,
      0x18b1557babd93c99, 0x7e2ae3d7]))) (.leaf 0x1876ba5c95e499242894b2f94ce811)) (.fork (.fork
      (.leaf 0x28e9410889) (.leaf 0x5d3ae95713a584e022ff1017f935cd42c9c6475231016c08e))
      (.leaf 0x278ed8c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x199eccb)
      (.leaf 0x1f8cfc34dde54b24a92345f5fb4ec863827e1192106060828c13208e))
      (.leaf 0x3ff9b4cc7a51123d8f940c1)) (.fork (.fork (.leaf 0x5c7db7edab)
      (.leaf 0x161f4dea3b4f7e7b4)) (.leaf 0x14bc9c8c91e27d129881bfb9b56b2a4e3830c16e0a5))) (.fork
      (.fork (.fork (.leaf 0x7e2d036811)
      (.leaf 0x2bdd5ecaf4576694536c92ac8de2531007f9316d8a0c4750ba3b11d40b6))
      (.leaf 0xaedc485f98ec86ba31ed890a184f81f00eba0b7)) (.fork (.fork (.leaf 0x6696e9b71b)
      (.leaf 0x5d56c3d101)) (.leaf 0x53fe7a736c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x184ac24611b089842) (.leaf 0xb8844a6010d7d623030016e0a2)) (.leaf 0x32358b6c33))
      (.fork (.fork (.leaf 0x66862e3143) (.leaf 0x14a29b6b16988e9c7)) (.leaf 0x14aea51cdb622cfea)))
      (.fork (.fork (.fork (.leaf 0x314d64eaf5) (.leaf
      (words [0xc50614832c1820b7, 0x202fdb6c6b20d8b6, 0x97e4a9170899442e, 0x584e527013779b6c,
      0x15e2a]))) (.leaf
      (words [0x8ea3e41ef8f540b9, 0xb48d6a63728b9408, 0x45a202ff276336c5, 0xc54dde26b1298904,
      0xc3b5d2a9473c69]))) (.fork (.fork (.leaf 0x29594a29b64451fd0b3f) (.leaf 0x15e3))
      (.leaf 0x2bb14a39bbbf781580a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1462a2b) (.leaf 0x9c04dde4a92368802ca942e099)) (.leaf 0xb174941d8e8f0)) (.fork
      (.fork (.leaf 0x3a85aead61) (.leaf 0x24ab101637a85d3f208f))
      (.leaf 0x52c271524789f44a538c0c0))) (.fork (.fork (.fork (.leaf 0x22867e1)
      (.leaf 0x294525f894c47e22d1016d3314188c9c6462032c1820ad))
      (.leaf 0x30f174caedd30694736f8b84462202fdf641b1254cea0f4089efc15e0a3)) (.fork (.fork
      (.leaf 0x5c66bdb5d9) (.leaf
      (words [0x7ac06a030416c0ad, 0x468a1649f23b11d4, 0xb19d2ada665f3231, 0xa4041fe4fe87723,
      0xd88ba450227b1328, 0xba85c72e1f5]))) (.leaf 0x413d03678c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29634af) (.leaf 0xb0f44ca252ffc7ed31194e0110)) (.leaf 0x2ea2c74)) (.fork (.fork
      (.leaf 0x4de624310d) (.leaf 0x14a28b8447d91ac6462d311d38e08e)) (.leaf 0x2e5501c764))) (.fork
      (.fork (.fork (.leaf 0x4a754d29fb) (.leaf 0x528a72b3779b6bf79b0c0a2))
      (.leaf 0x530a6df13c89ac4a58ca0d5)) (.fork (.fork (.leaf 0x19a89e63c7198893b)
      (.leaf 0xc3b49aa49924a91e48ea46d10b7febf6dd2ac5b466207014608e)) (.leaf 0x3ac8f5a782)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ffcffc) (.leaf 0xcd966c335d9ac))
      (.leaf 0x18fcc74)) (.fork (.fork (.leaf 0x52e5dbaebf) (.leaf 0x15d99bbbacdd42c6f))
      (.leaf 0x587a2e311e))) (.fork (.fork (.fork (.leaf 0x45bd2768c3)
      (.leaf 0x4dde6d9255894a88510e0c0))
      (.leaf 0x30f174da51cdbe2e111e881bfbd892a20507a80d0227c83d602dc15e0a3)) (.fork (.fork
      (.leaf 0x271923888636218b87ad) (.leaf 0x57ba72b3809bbc479faefcb6b9b1e142c8c4))
      (.leaf 0x61fe2fb132)))) (.fork (.fork (.fork (.fork (.leaf 0x4e2c1960a3)
      (.leaf 0x15eea51cdddd90c70)) (.leaf
      (words [0x94545c9efcf1e09b, 0xfa8d7c62827e138e, 0x409ffeff57f53f81, 0x574f427052569264,
      0x66b2eaf4fca]))) (.fork (.fork (.leaf 0x5c6e4d7257)
      (.leaf 0x26ed25491e447d67ea21502a71d19a0b7)) (.leaf 0x3f51af8c5059227e1198098))) (.fork
      (.fork (.fork (.leaf 0x66bd73eb63) (.leaf 0x24ab12963d31e14408f4))
      (.leaf 0x588694aff4764319d1d80b7)) (.fork (.leaf 0xcc063831998569c8)
      (.leaf 0x14f3880299c1820ad))))))

/-- A part of `db8_81`. -/
def db8_81_80 : Bank ℕ :=
  .fork db8_81_78 db8_81_79

/-- A part of `db8_81`. -/
def db8_81_81 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea6751) (.leaf 0xa60ce526d8c5a))
      (.leaf 0x1878af252e1b5ea2c)) (.fork (.fork (.leaf 0x44f591ac47) (.leaf 0x3f2dae68c3))
      (.leaf 0x9c6c43414a08f))) (.fork (.fork (.fork (.leaf 0x66842120d5)
      (.leaf 0xaf7528e701377927491a47723891b44a622910a628b119442a16))
      (.leaf 0xc3c5886bb53819b649862e11016bab1214ce8113ad82e415e0a3)) (.fork (.fork
      (.leaf 0x587e78f377) (.leaf 0xbaacdda4a8a21)) (.leaf 0x308d26a89f36e991a7e3)))) (.fork (.fork
      (.fork (.fork (.leaf 0x8ba45ca2e116e) (.leaf 0xaec528a4a92438bd44a623cc50462032c14408e))
      (.leaf 0x495e20609b)) (.fork (.fork (.leaf 0x45be086fcb) (.leaf 0x5d564aa0c1))
      (.leaf 0xa2a4fc27b938c75a))) (.fork (.fork (.fork (.leaf 0x3356945)
      (.leaf 0x2ea962eb1657601800b7)) (.leaf
      (words [0x81105b829413608f, 0xdbcea0637299d418, 0x5c2279133881bffd, 0x52cf1a6dd2428bc4,
      0x21af657969714aea, 0x61e2c516]))) (.fork (.fork (.leaf 0x18848be37e1998819)
      (.leaf 0xb1453f24a8d8c6652d7145693e49da07d01e75b)) (.leaf 0x4f25982c5a))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x18f6c79) (.leaf 0x4e2e49d24292044a5fb4b3e3d61ea81800a3))
      (.leaf 0x3f59afcc5259327e919c099)) (.fork (.fork (.leaf 0x4f45bead87)
      (.leaf 0x2728c6f623a71c16e0ac))
      (.leaf 0x2e994b09e54e3271537795044a623ccc063fb1e9890b3e4f7272014a08f))) (.fork (.fork (.fork
      (.leaf 0x30867e3) (.leaf 0x4401ae48c5)) (.leaf 0x53f27a125591c3149446a0f4e3a51c22209b))
      (.fork (.fork (.leaf 0x61e6e9b711) (.leaf 0x4f2278d29a928492a4812366282cfd474a36))
      (.leaf 0x7e2d4e0a66)))) (.fork (.fork (.fork (.fork (.leaf 0x2e2b713)
      (.leaf 0x2bc938c899c02018008f)) (.leaf 0x6d8b215852b59)) (.fork (.fork (.leaf 0x611e27f135)
      (.leaf 0x13949c0cdde4df24c92548e1fd0fde772bb21b0ed7262d271c1820a2)) (.leaf 0x44a11e88c5)))
      (.fork (.fork (.fork (.leaf 0x61e54d2a2d) (.leaf 0x9bbc97a252d8c))
      (.leaf 0x1713a51c97e46cfff7e635d1890c354f823a8f900d5)) (.fork (.fork
      (.leaf 0xec875a3a81d2cb09) (.leaf 0xb8db1e96560d5)) (.leaf 0xaec440416e08f)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x13ea9ef) (.leaf 0x9c6c4298b4c47))
      (.leaf 0x8bf3a953e88c8)) (.fork (.fork (.leaf 0x610d91ac85)
      (.leaf 0x14a29bb4a6e4ab2509274452202fdb632285c1960b7)) (.leaf 0x9c6c4358bac47))) (.fork
      (.fork (.fork (.leaf 0x3f7cf5678d)
      (.leaf 0x14b0a56528a6d9237894c42a202fca6b927b938e8cd08802b414608e))
      (.leaf 0x1878c3b61d279738f)) (.fork (.fork (.leaf 0x611e9874b9) (.leaf 0x220008e))
      (.leaf 0x76631d11e00b6)))) (.fork (.fork (.fork (.fork (.leaf 0x27973c9)
      (.leaf 0x57662671298803ff1fb4da66b9b1c18b6c515101f202200b7)) (.leaf 0x587e9467bf)) (.fork
      (.fork (.leaf 0x490e22f103) (.leaf 0xa795289f967be)) (.leaf 0x5d524a8887))) (.fork (.fork
      (.fork (.leaf 0x45c54d29f1) (.leaf 0x26ef132894ba818de0c0))
      (.leaf 0xb885c3abd15e4a59c91a269115881bfbdf96c65)) (.fork (.fork (.leaf 0x171aa574e098f48f7)
      (.leaf 0x1fe608f)) (.leaf 0x57be729376))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1e3af17) (.leaf 0x1d98ea4)) (.leaf 0xa7aa83cf6e75b)) (.fork (.fork (.leaf 0x22faea5)
      (.leaf 0x18dec64)) (.leaf 0xa5e52966ef24c8bd44aa241102501a7241720ad))) (.fork (.fork (.fork
      (.leaf 0x3ffd1ee8bb) (.leaf
      (words [0x8f447623081aa0b7, 0x8b6a3851b28d13f0, 0x132028ff37ef36f1, 0xa144f22151008274,
      0x6d92ac5e22e116e8, 0x3d5f0a57528a7033, 0xb3345754b1558a2c, 0x66]))) (.leaf 0x92ac4a6206da5))
      (.fork (.fork (.leaf 0xedc7503581868783) (.leaf 0x270336c92ac405faea16))
      (.leaf 0x490d8c8c50)))) (.fork (.fork (.fork (.fork (.leaf 0x4954182099)
      (.leaf 0x22651297ed31958b40c0)) (.leaf 0xa51ce4226b12988f9efc182091)) (.fork (.fork
      (.leaf 0x57664ab24b) (.leaf 0x2944a20)) (.leaf 0x3b75904c32))) (.fork (.fork (.fork
      (.leaf 0x2be2b67) (.leaf 0x52ba7033767efbacd8b60a3))
      (.leaf 0x27a4fd7763a88d1d88cf4620304136091)) (.fork (.leaf 0x41816c0ac)
      (.leaf 0x88fbf29b78dba6b9357988cb625ab2bc93dc8eb))))))

/-- A part of `db8_81`. -/
def db8_81_82 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1126891) (.leaf 0x4429fbcd89))
      (.leaf 0xb9c5922c1d378890)) (.fork (.fork (.leaf 0x4f45992c5b) (.leaf
      (words [0xa714660444144098, 0xaf8ccf63831b98a0, 0x405fbcfdb7ea3635, 0x17528a6ed24d88f4,
      0xb]))) (.leaf 0xaecd2f270124789f44a5fdca034e49f282100c3))) (.fork (.fork (.fork
      (.leaf 0x288cf9675d) (.leaf
      (words [0xcb06082d8146098, 0x8dc9f94fa1ef8f54, 0xff5fe4ec66d331e9, 0xc64db24a924288fb,
      0x5d3abb14a39]))) (.leaf 0x587e9e6a67)) (.fork (.fork (.leaf 0x668e78f395) (.leaf 0x2bc74b7))
      (.leaf 0x4db1418a05)))) (.fork (.fork (.fork (.fork (.leaf 0x24d7269)
      (.leaf 0x894bf682200c1)) (.leaf 0x1730b3e)) (.fork (.fork (.leaf 0x53ce086fe9)
      (.leaf 0x14f2a5131c18ca9c7)) (.leaf 0x5d514e0a20))) (.fork (.fork (.fork (.leaf 0x323546a9c7)
      (.leaf 0x57c2bd95d8a514dde4a910a8803ff1fb6a20502830014408f)) (.leaf 0x3e41ef8f5478c)) (.fork
      (.fork (.leaf 0x10107f43f79d288bb)
      (.leaf 0x66b2e1d628a5952c27a124691c48da231116885c40609ca2150ba81016e08e))
      (.leaf 0x610db7edae))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b56da7)
      (.leaf 0x11007ed3f29b5e08e)) (.leaf 0x82637d1990b9c5382511030113)) (.fork (.fork
      (.leaf 0x334edbf) (.leaf 0x9b6baccf687ab)) (.leaf 0x9e84e2a70136f91b4429fbe9c7))) (.fork
      (.fork (.fork (.leaf 0x2c9d19e893) (.leaf 0x26ef255899c4a542c0b6))
      (.leaf 0x2e95710aec52b24d124089536adb4cc7a510282138e7b1)) (.fork (.fork (.leaf 0x66cf10b849)
      (.leaf 0x13c69bb4db246d133759b1693e00c0)) (.leaf 0x7e1d4e0a67)))) (.fork (.fork (.fork (.fork
      (.leaf 0x334f9a5) (.leaf 0x14b888b31953f09c7)) (.leaf 0x44cdae6c47)) (.fork (.fork
      (.leaf 0x7e3e2fb173) (.leaf 0x33494f39e43c6198093e)) (.leaf 0x528816c0ac))) (.fork (.fork
      (.fork (.leaf 0x37d573aafd) (.leaf 0xaf6d28c16e0ac)) (.leaf 0x11297f982e415e0a3)) (.fork
      (.fork (.leaf 0x171eaf9450a02cb61) (.leaf 0x124f)) (.leaf 0x44ca200d72)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1610b06) (.leaf 0x5766252ffd)) (.leaf 0x30fcedf)) (.fork
      (.fork (.leaf 0x4025b62d6b) (.leaf 0x92ac4058de08e)) (.leaf 0x9bbcdbe25311e88a319d8909c6)))
      (.fork (.fork (.fork (.leaf 0x4f1d01e7ab)
      (.leaf 0xa7f4e024a924b92348da2811298044019ff8fdf628a7bc1a80a3)) (.leaf
      (words [0x8ec47520441840a5, 0x240c7850b2831408, 0xde649924a8b844a2, 0x5852b29473909c14,
      0x78b10d7babd95d8a, 0x18]))) (.fork (.fork (.leaf 0x6206c535e3)
      (.leaf 0x668abc94baa5c52da26511f78b36316acaf351627c020e08e)) (.leaf 0x2d6545a9bc)))) (.fork
      (.fork (.fork (.fork (.leaf 0x2a034fd) (.leaf 0x2e355ee9cab6edae4d68))
      (.leaf 0x4e022f3129881a8081860a3)) (.fork (.fork (.leaf 0x52e626b117)
      (.leaf 0x528a72b2558b84479d2ac6462d311d42e9ee)) (.leaf 0x44a018008e))) (.fork (.fork (.fork
      (.leaf 0x4f4d4e6a05) (.leaf
      (words [0xc514e3044020c0b7, 0xfa8fca6b9b1f98b4, 0x5ea26711e8803fcd, 0xd752e27a524a921c,
      0xc]))) (.leaf 0x1718b17d28e700c6e63228093dc9c6)) (.fork (.fork (.leaf 0x1f38f60765)
      (.leaf 0x13c7)) (.leaf 0x4a7420c098))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2093047)
      (.leaf
      (words [0x8cc06a030416c0ad, 0x2dd133894bf69b4c, 0x97a4a9246921c5ea, 0xe34e2a6ef36c94d4,
      0x4ab8858aa9e54b39, 0x17]))) (.leaf 0x89ac40c132091)) (.fork (.fork (.leaf 0x2e9ef1b)
      (.leaf 0x587d8de0b7)) (.leaf 0x576295f4a2))) (.fork (.fork (.fork (.leaf 0x271e905)
      (.leaf 0x137792ac4a54420c0)) (.leaf
      (words [0x75d083832c16e08f, 0x656a1850627ed022, 0x5c1ff8ff46d231e1, 0x5b52b26db2558bc4,
      0xc3c58a2c434bca]))) (.fork (.fork (.leaf 0x15e492644818e07c1) (.leaf 0x4db24aa0b6))
      (.leaf 0x24f501c750)))) (.fork (.fork (.fork (.fork (.leaf 0x53cc20e0ad)
      (.leaf 0x1882c4061fa7ab38f)) (.leaf 0x1878a79d2922e11026be31214ce7bf)) (.fork (.fork
      (.leaf 0x669653b26b) (.leaf 0x66ba7293809b649a98ca9c6)) (.leaf 0x4e501a80a2))) (.fork (.fork
      (.fork (.leaf 0x36e591ac29) (.leaf
      (words [0xa3651027c138c75b, 0xb78d8d661319588e, 0x4a6236f1a772b7e1, 0x604f5a72938e8bd4,
      0x1500a]))) (.leaf 0xa5b4902228c64)) (.fork (.leaf 0x8ba4469ae69f4)
      (.leaf 0x136c66031c14069c7))))))

/-- A part of `db8_81`. -/
def db8_81_83 : Bank ℕ :=
  .fork db8_81_81 db8_81_82

/-- A part of `db8_81`. -/
def db8_81_84 : Bank ℕ :=
  .fork db8_81_80 db8_81_83

/-- A part of `db8_81`. -/
def db8_81_85 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x19a0cb)
      (.leaf 0x58a27a12558bc3ff14429f8)) (.leaf 0x2e955d8a56369d4407c8)) (.fork (.fork
      (.leaf 0x44558cac47) (.leaf 0x44a6202a20)) (.leaf
      (words [0x9c7475041c1820b9, 0x46ca2c51528893e0, 0x4a6241119886bfbd, 0xc64e2a6df24789f4,
      0x2e314b09])))) (.fork (.fork (.fork (.leaf 0x610c1aa0cd) (.leaf 0xaec4952496a20))
      (.leaf 0x57669453c89e34dda53929a91c48da25710b7fa3b218e0c6e50c1f00f540b7)) (.fork (.fork
      (.leaf 0x53f67a336d) (.leaf 0x137692a4919d98dab6b931e54e0a2147a044016c099))
      (.leaf 0x44fdb76d72)))) (.fork (.fork (.fork (.fork (.leaf 0x226b133)
      (.leaf 0x52ba94538c92a492a485133894c47a216fda7eabf298b48f545c044019608e))
      (.leaf 0xaeda88cf967bf)) (.fork (.fork (.leaf 0x447dfe6fcb)
      (.leaf 0xb15d78e94538f9c04dde6db1007ef3a79b0cd7362d311d7440b6)) (.leaf 0x497945a9f8))) (.fork
      (.fork (.fork (.leaf 0x620528a8ff)
      (.leaf 0x61e30ed74eb89d87e79b3919bbca8253925592344a58dc0c0))
      (.leaf 0x171392148e226710376e3ad5d40da46c435adac0c6e61502dc14a08f)) (.fork (.fork
      (.leaf 0x187694d45b997c80f) (.leaf
      (words [0x447edb6358e093e, 0x4a924691ec47e091, 0xf1a72338094d49ba, 0xa55c4ec3d4f29e44,
      0x668b0ed74eb]))) (.leaf 0x5c6ebdf5d8))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x18bac5b) (.leaf 0x2717129880bf6967c0a3)) (.leaf 0x74a35a117078c)) (.fork (.fork
      (.leaf 0x4a95bead7d) (.leaf 0x2202c6f))
      (.leaf 0x162eaf752c272b38a9c0c956495247894c479b70d8662404441800b7))) (.fork (.fork (.fork
      (.leaf 0x5c6cfbe7cb) (.leaf 0x2be75d99c04dde4ab24c7efbf6dd66d88632b16d8a0c4747623a816c0a3))
      (.leaf 0x14aca514db1fd0f1d75eba81444a0f)) (.fork (.fork (.leaf 0x610ee3770f)
      (.leaf 0x2e215e49c644cdb5408f)) (.leaf 0x1755b154f4a2f504e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2c5b62b) (.leaf 0x5c4249512980431181800a2)) (.leaf 0x881b1458929f1)) (.fork (.fork
      (.leaf 0x5d362e312b) (.leaf 0x334f5eca6036f14687dc)) (.leaf 0x58ac2200b6))) (.fork (.fork
      (.fork (.leaf 0x5c6546aa21) (.leaf 0x9e4cdde252c51)) (.leaf
      (words [0xc474811ef8f5a0b9, 0xfe4ec66d8b1b98ce, 0x93a46f16e89a4479, 0xf252ba9594a39bbc,
      0x2e2b710a]))) (.fork (.fork (.leaf 0x36a9b18afd) (.leaf 0x491a01afef))
      (.leaf 0xaec3fc814408e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x128c944)
      (.leaf 0x171aaf757666ef36c8a044fa252fdf638311d4109c6)) (.leaf 0x22f11288803a7d3dc8c2)) (.fork
      (.fork (.leaf 0x5c6591ac79) (.leaf 0x124d880bb358de9ee)) (.leaf 0x124a92032fd3f69c9))) (.fork
      (.fork (.fork (.leaf 0x3af4f6a783) (.leaf 0x14b0a56528a6d8b3b)) (.leaf 0xc3c5792970a2c))
      (.fork (.fork (.leaf 0x5c5697b4b3) (.leaf 0x2e9b171)) (.leaf 0x52bd440a0c)))) (.fork (.fork
      (.fork (.fork (.leaf 0x271f38d) (.leaf 0x295d4a39b6c459fe67bf))
      (.leaf 0x278d3769b636314047aa)) (.fork (.fork (.leaf 0x66a6093017)
      (.leaf 0xa795289fd0fcb78c3a5538e78c)) (.leaf 0x14b692044518c87b4))) (.fork (.fork (.fork
      (.leaf 0x44a54429ef) (.leaf 0xa514e566ef36d7ef36194040a2)) (.leaf 0xb0fd28c16e0af)) (.fork
      (.fork (.leaf 0x2be08ed) (.leaf 0x296124e92348e2200fe87eda85cf580a2))
      (.leaf 0x3c75dcadbd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1d9aec9)
      (.leaf 0x91bc42a202c51)) (.leaf 0x1d94eb6751)) (.fork (.fork (.leaf 0x447dd8ee9f)
      (.leaf 0x2c3d4a29c8b1bd8c8c5b)) (.leaf 0xa5e4e2a48512988ac409d3cb5d4e3830415a0a3))) (.fork
      (.fork (.fork (.leaf 0x1e3a93f) (.leaf 0x1377894c46d4400b6)) (.leaf
      (words [0x7b13ae830c15a0a5, 0x200fff50ba830f90, 0x92a48123889a44a6, 0x8ad76295937792a4,
      0xb]))) (.fork (.fork (.leaf 0x28c13e875d)
      (.leaf 0xb8d5c62bb14c1a574e066d926a926490a47111f632283416c0ad)) (.leaf 0x4db222f10a))))
      (.fork (.fork (.fork (.fork (.leaf 0x45e422208f) (.leaf 0x92a27e02220c0))
      (.leaf 0x88fbfd414a091)) (.fork (.fork (.leaf 0x52de4bf241) (.leaf 0x294408f))
      (.leaf 0x2bc938c9bc))) (.fork (.fork (.fork (.leaf 0x4a85732b2b) (.leaf
      (words [0x90448122e5038110, 0x6b2a70518a8a9288, 0xa79b70cc8641b0a1, 0xbd44a5dbcec67593,
      0xa593649a24bd24c8, 0x714a39e84e427192, 0x7abb1501a7e52f29, 0x5c]))) (.leaf
      (words [0x7c13da8304146091, 0xae4c7461aa7b9184, 0x47e21afe87e53a5d, 0xe6cf1a2df13d899c,
      0xa2ba65d2ae314c19, 0x19]))) (.fork (.leaf 0x2ea96289e845e2098b9f) (.leaf 0x5d514408f4))))))

/-- A part of `db8_81`. -/
def db8_81_86 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x102280f) (.leaf 0x2c513d092ac5e1ff8a21))
      (.leaf 0x440180098)) (.fork (.fork (.leaf 0x4e058f2c5b) (.leaf
      (words [0xc51623b0a12040a2, 0x264fde76d36198b4, 0x9aa4d325f928c8e2, 0x7e52e695936d9374,
      0x2bdd5eca]))) (.leaf 0x2bb34b99c0490246d129633830c15e090))) (.fork (.fork (.fork
      (.leaf 0x26f4eca75b) (.leaf
      (words [0xa04083830416c099, 0x8a0c2959228b1454, 0x635b10cc065f316d, 0x99c4a6236fdf74fb,
      0x3d91d45e228113e8, 0x3525e928c9324952, 0xde9473d19b64a725, 0x2ea1710b17d2])))
      (.leaf 0xc3c5886bb74f38b84405aeac4850c2044f6a75d)) (.fork (.fork (.leaf 0x61ee797391)
      (.leaf 0x2bdb4c1)) (.leaf 0x57614407cb)))) (.fork (.fork (.fork (.fork (.leaf 0x249f24d)
      (.leaf 0x15d87f9bb21d2ad69638285d1e88ea4611f20f540b7)) (.leaf 0x288d1ee7cb)) (.fork (.fork
      (.leaf 0x4f4609afdf) (.leaf 0x14f2a514956214fcb)) (.leaf 0x35f11988a4))) (.fork (.fork (.fork
      (.leaf 0x319541a9c7) (.leaf
      (words [0xba35b128d8fbc0d5, 0xff8fcb772b69199c, 0x4a62311168804049, 0x604f5a2f51788a1c,
      0xcd966bb35971ba]))) (.leaf 0x58a27a12558bc3ffd4429fb)) (.fork (.fork
      (.leaf 0xdba6c435818548a5) (.leaf 0x880bfccf7e0a2)) (.leaf 0x330572aaf2))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1afcd7c) (.leaf
      (words [0x8a4083832c1820a3, 0x906a2a50228091d8, 0xb85d90ec66c435c9, 0xa044ce2531017ed3,
      0x5e928c91a47517d8, 0xf5710b164f5a7a52, 0x30]))) (.leaf 0x8083b91b70c8c5b028d0fb80d7)) (.fork
      (.fork (.leaf 0x30eadb1) (.leaf 0xaf8b235866c29)) (.leaf
      (words [0xd884e39ea815e0a3, 0x2900d7f9b6adb4c, 0x4a6233116886440e, 0x1b45be28113e899c,
      0xb8e57c2a053769])))) (.fork (.fork (.fork (.leaf 0x288d1ee889) (.leaf 0x1377899c4a5b5c0b6))
      (.leaf 0xfc67e1abb74f3a564f5a78d23d8ba333d8dca67088030015a0a5)) (.fork (.fork
      (.leaf 0x7e1eeaf74f) (.leaf 0x5d5695ceb3)) (.leaf 0x2e21255894b6998f47cb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1886c42620b10187e) (.leaf 0x632b16d40a9c7))
      (.leaf 0x2e996209e445c2088b98)) (.fork (.fork (.leaf 0x66ce2fb141)
      (.leaf 0x5c3a9453779b6c93247110a880bf2d8caa044fca71815a0a2)) (.leaf 0x58ae09eff2))) (.fork
      (.fork (.fork (.leaf 0x332573aaf3) (.leaf 0x26ef129)) (.leaf 0x2c513d092ac5e1ffea21)) (.fork
      (.fork (.leaf 0x1712af34e3a014b59) (.leaf 0x9ee)) (.leaf 0xaec288542c8ed)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x14d0a66) (.leaf 0x22531017e535c988c9ee4e3231118408e))
      (.leaf 0x310170e92f3b6d4548fe)) (.fork (.fork (.leaf 0x3f35aead6b) (.leaf 0x587942c7be))
      (.leaf 0x14ae9cbce0248f2368bc450a28112a88132354049f04e302bc146091))) (.fork (.fork (.fork
      (.leaf 0x4dbcf6e7ad) (.leaf 0x26ef129623a3101820b6))
      (.leaf 0x61e2e995dba60d28e6df170880b1254cea0f4089efc15e0a3)) (.fork (.fork
      (.leaf 0x6126be35e7) (.leaf 0x15d99c0c951fe40b6)) (.leaf 0xa2c4fca7c138e75a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x297b4b9) (.leaf 0x894bf69f94110)) (.leaf 0x9bc82dc15a0a3)) (.fork
      (.fork (.leaf 0x4f262e310d) (.leaf
      (words [0x93e4071e34eb60b7, 0x88ec33518285d38e, 0xfbdd8ecc1646b1f9, 0xbc45be28113288f3,
      0x9c92fc95647b23a8, 0xba8dc3a78d2]))) (.leaf 0x4401faefca))) (.fork (.fork (.fork
      (.leaf 0x4e0d446a05) (.leaf 0x14a29cacdde4a923891bc452200fde7edbb19b0cc5a628acfc1820a2))
      (.leaf 0xaf145ba22ccbe633299d462a0f408841c1720af)) (.fork (.fork (.leaf 0x19aca7e4f41990945)
      (.leaf 0x174caecd2b9b4a7ca)) (.leaf 0x3579864c28))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x202b011) (.leaf 0x58aa7a338a92a44ce25310182736998ca9f846223081820a3))
      (.leaf 0x89ab6c590ac47)) (.fork (.fork (.leaf 0x57b5dcaec7) (.leaf 0x4e518de0b7))
      (.leaf 0x5c46bcb5d8))) (.fork (.fork (.fork (.leaf 0x495d1ee8cf) (.leaf
      (words [0x111083030016e0a2, 0x42ea024762314f7e, 0x121fe6fde75eb321, 0xbc45d226510a8804,
      0x959b6ca924bf2368, 0x1d5e8a59d28a7a33, 0x2e]))) (.leaf 0x9bcc40c1820b7)) (.fork (.fork
      (.leaf 0xa5e491a2347b5) (.leaf 0x272b36c92abf598c80b6)) (.leaf 0x45ed996c46)))) (.fork (.fork
      (.fork (.fork (.leaf 0x528c16e0ad) (.leaf 0x894bf6988c0b7))
      (.leaf 0x1878a5245c2202d7f63731214589fa3df9d6c16e091)) (.fork (.fork (.leaf 0x611e4d7261)
      (.leaf
      (words [0x11006a02d815808e, 0x42ca024a222e5038, 0x1d18b6c2951628a9, 0xc74dda2f11186d2b,
      0x53f296d3d29]))) (.leaf 0xcca63d31458649c7))) (.fork (.fork (.fork (.leaf 0x35d5892c2b)
      (.leaf 0x49d23a910c750)) (.leaf 0x171aaf74e5a27d012)) (.fork (.leaf 0x10427f93fa1ad278c)
      (.leaf 0x9bb44001820b7))))))

/-- A part of `db8_81`. -/
def db8_81_87 : Bank ℕ :=
  .fork db8_81_85 db8_81_86

/-- A part of `db8_81`. -/
def db8_81_88 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf1e78d) (.leaf 0xa60cdb01aa0b7))
      (.leaf 0x33455eca6036ed4687dc)) (.fork (.fork (.leaf 0x490d8cec53) (.leaf
      (words [0x8873d604181aa098, 0x8509f44e325111fc, 0x6198dec5a628b11d, 0x5e3a79bf6daf6d2b,
      0x7ef3f6ddcaede7, 0xa317d8a0445a2171, 0xda7a13819bb497e4, 0x358a2bdd4fca5d52, 0x187dc2])))
      (.leaf 0x4e2a6df242894c46588e9ef))) (.fork (.fork (.fork (.leaf 0x7e1c222109)
      (.leaf 0x57babb14a39bbcdb249d17a894c47e22d1017fea7c013208e))
      (.leaf 0x57669491356239efc16e0a3)) (.fork (.fork (.leaf 0x5d2e78f381) (.leaf
      (words [0x81c3d6032c16c0ad, 0x2048f4466a30910e, 0xd5945ca2a50b2511, 0xb43329906c705d12,
      0x87eb3b31bf4daf6, 0xef2a592f48da2e10, 0x30f370eb174e026]))) (.leaf 0x5c6d918c7b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x22fb17b) (.leaf 0x92a490e252fda47a84401960c1))
      (.leaf 0x92aa3dd19e889)) (.fork (.fork (.leaf 0x4955ffafd5)
      (.leaf 0x53ca94538f9bbc401f96c47)) (.leaf 0x10107f43f79d288b8))) (.fork (.fork (.fork
      (.leaf 0x2c953f29bd) (.leaf 0xcd766b2ea962eaf757b2bb13d68a1c1481800b7))
      (.leaf 0xba74939fe8daa6382860f800b7)) (.fork (.fork (.leaf 0x35815c0a4)
      (.leaf 0xaec4f1e6d8ff2)) (.leaf 0x53fd0367b4))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1982cbf) (.leaf 0xb88c952252fda6d32cac1820a3)) (.leaf 0x3fa9d7cc6659d2838f6c0ad))
      (.fork (.fork (.leaf 0x2be2dbf) (.leaf 0x4401b54d72))
      (.leaf 0x4dde6df13e7f72ca93dc9c706182dc14a08f))) (.fork (.fork (.fork (.leaf 0x66950227df)
      (.leaf 0x1710aecd2ba4ab12988a316d8a0c4750b233418008f))
      (.leaf 0x15db9e9c4ce206c46511a830f807b506182dc15a0a5)) (.fork (.fork (.leaf 0x620eeaf711)
      (.leaf 0x2eaa0b7)) (.leaf 0x4e00f967ad)))) (.fork (.fork (.fork (.fork (.leaf 0x2e9b74b)
      (.leaf 0x1710a574e064ab1298803f2db78c7a51a22e42220c0)) (.leaf 0xcd3c5c22dd141)) (.fork (.fork
      (.leaf 0x620e2f7135) (.leaf 0xaf957ba9453959bbcdb5fbc0a2)) (.leaf 0x15e292544798dc7be)))
      (.fork (.fork (.fork (.leaf 0x7e254e2a67)
      (.leaf 0x29453c892a492dffaff36d331e94429f906082dc13008e)) (.leaf 0x45e6253101)) (.fork (.fork
      (.leaf 0x24a924a91b4401fa8b2b) (.leaf 0xb5c)) (.leaf 0x29e6f1c78d3af501c7b5)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x141ca0c) (.leaf 0x4e064d526991c04401800a2))
      (.leaf 0x14fea574909d7aa0e)) (.fork (.fork (.leaf 0x668598ac8f)
      (.leaf 0x137692ac452202c6f62d285c1960b7)) (.leaf 0x57a24a0c74))) (.fork (.fork (.fork
      (.leaf 0x4044fba78d) (.leaf 0x26ef129880a3d01820b6)) (.leaf
      (words [0x9c83df9d6c15e0a3, 0x8b8c4959fa859408, 0x405fbeee7763320d, 0xbbcdbe2e111888b4,
      0x78c3a57b2bb74a39, 0x18]))) (.fork (.fork (.leaf 0x66869e74c3)
      (.leaf 0x5c3abc510180335cd4429f1)) (.leaf 0x7e1eea974f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27af3d3) (.leaf 0x5d554428f5)) (.leaf 0x65f31b98c89c6)) (.fork (.fork
      (.leaf 0x49ae27f103) (.leaf 0xa7952898b49c6)) (.leaf 0x299927a886))) (.fork (.fork (.fork
      (.leaf 0x49354329fb) (.leaf 0x1377894b5c98dc0c0))
      (.leaf 0x2bd93979b7c4f2252ebf75a323d8cac5c083830c1720af)) (.fork (.fork
      (.leaf 0x184aa5e4e41dc0901) (.leaf 0x31918b6a03)) (.leaf 0x4a91beed7c))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1fb6fd7)
      (.leaf 0x31017109c84e2a54b26f92a44ce252fda6d3319167e94446684401820a3))
      (.leaf 0x1facd7e6292c993f48ce)) (.fork (.fork (.leaf 0x4e2ddb6eb3) (.leaf 0x49553f28cd))
      (.leaf 0x447942c9f1))) (.fork (.fork (.fork (.leaf 0x440d19e8c5) (.leaf
      (words [0xa024f72410f540a2, 0xd7ac8262d2cfd454, 0x4ce25311e8063f79, 0x59ce3a71936d9234,
      0x4eba65c42e1d5e4a, 0x30f17])))
      (.leaf 0x1715a5c52da95936f8a144a622d10b63c31b98a2c46506280cf6e0a3)) (.fork (.fork
      (.leaf 0x10067ea3f29ad078f) (.leaf 0x13819b6495416c0a3)) (.leaf 0x444182099)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4a94222099) (.leaf 0x7633ac9d3ce94)) (.leaf
      (words [0xa6750b283d0227b0, 0x214fdf6d331c1890, 0xe2a6db2368b845ba, 0x3c61dabb54ae9cbc,
      0xc]))) (.fork (.fork (.leaf 0x57ce4df251)
      (.leaf 0x4db64a923a91c445a088ff37f53f798f0a2150ba81414408e)) (.leaf 0x171aaf74e5627d012)))
      (.fork (.fork (.fork (.leaf 0x61dd726b57) (.leaf
      (words [0xa204761f80f6a111, 0x99ecc5632316d8a0, 0xfa1dcae946d5b691, 0xca4e42483170894b,
      0xf3a5c52da9673d09, 0x1d5f3af657a2bb14, 0x33f0d9aec3c5c42e, 0x7e]))) (.leaf
      (words [0xa3651a27241aa0cb, 0x202ede6bfb20d8e0, 0xe3a6df238890445a, 0x8c5c42e1d4c19e5c,
      0xc3c611eea371ab]))) (.fork (.leaf 0xb9459d2bf537c766)
      (.leaf 0x5c6e4d12558a144f2250ffc7e5a8d01aa0c0))))))

/-- A part of `db8_81`. -/
def db8_81_89 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11928c5) (.leaf 0x125592648ee202098))
      (.leaf 0x33398fcc33)) (.fork (.fork (.leaf 0x530d91ec67)
      (.leaf 0x2bc511f660320d88ca2a4f8041813008e))
      (.leaf 0x19a4cd057ba9833789b7bfd5fdce97646b1b938c7b5))) (.fork (.fork (.fork
      (.leaf 0x2d84fba765) (.leaf 0x9b63af5d647ad)) (.leaf 0x44ce202d73)) (.fork (.fork
      (.leaf 0x7e3e7ab3cb) (.leaf 0x2ea917b)) (.leaf 0x8043b71b5ec835ac28b12000cb)))) (.fork (.fork
      (.fork (.fork (.leaf 0x254329b) (.leaf 0xbaace0246d17a894c139ff8fcb63db1454049c7))
      (.leaf 0x8f44752308f9678d)) (.fork (.fork (.leaf 0x587e086ff3)
      (.leaf 0x57669e54a29b6bf2d88c9c6)) (.leaf 0x4dd8f7c7ad))) (.fork (.fork (.fork
      (.leaf 0x1dbea31) (.leaf
      (words [0x7ca3d5030016e08f, 0x40a9c7476233510e, 0x6ad8f6c78538a85d, 0x854401fe6fcb76f3,
      0x77952491a46d1788, 0xb89cf4272b3]))) (.leaf 0xa60ce5e6dec5d)) (.fork (.fork
      (.leaf 0x227d1168863a818908c5) (.leaf 0x11017eba85c1800a2)) (.leaf 0x7e1e5492a1))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x6fd37e1becdf4) (.leaf
      (words [0xcc0533a4f101c7b5, 0x2e111688a414de34, 0xf226d92a594e490a, 0xa6587ea014f2a5b4,
      0xb]))) (.leaf 0x100c7702d71460904)) (.fork (.fork (.leaf 0x3f7dd66e95)
      (.leaf 0xa514a91e34df8637b191738afd4a2a219030764)) (.leaf 0x44a5f968c3))) (.fork (.fork
      (.fork (.leaf 0x198a93f) (.leaf 0x117e8be45e2200fcb6b9b11d4e28c4))
      (.leaf 0x2e215d89c74dde4ad12a88f4452206d8c623a8614087ca3e41d7416e0a5)) (.fork (.fork
      (.leaf 0x7e3f10f87d) (.leaf 0x2700ffc)) (.leaf 0x7e2ec5761e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x440413208f) (.leaf 0x5c4e71536d91b4429b5cc8363231691d88c5088830016e0a2))
      (.leaf 0x2c5b17a827044c1860a5)) (.fork (.fork (.leaf 0x4e0e4af239) (.leaf 0x528a200c47))
      (.leaf 0x6dd3621abec29))) (.fork (.fork (.fork (.leaf 0x2016b5d)
      (.leaf 0x2bb12548bd44a5d64e9f63231191d87be))
      (.leaf 0x335b71ab8c45022551026de36e1b56d7f51b27c01aa091)) (.fork (.fork
      (.leaf 0x171eaf9450a02cb67) (.leaf 0x0)) (.leaf 0x14a29b6bfcdd92d8662d285cf540a2)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x5ae2d696b0b56) (.leaf 0x2202ffc7eab7d9afab3e))
      (.leaf 0x19b2b8f49b9dcea3a)) (.fork (.fork (.leaf 0x44a5b4ad73) (.leaf 0x137692a447e20208f))
      (.leaf 0x66431e18a09c6))) (.fork (.fork (.fork (.leaf 0x52bcf967b7)
      (.leaf 0xb8d57ba72b37789f36f9b70d68)) (.leaf 0x4db5d7ac6e62eb119442a0f)) (.fork (.fork
      (.leaf 0x6216c5b5e9) (.leaf 0xbaad8b6c555ee9c04dda6d925488fbf7dd78eb362328591e20a3))
      (.leaf 0x3facf6878c)))) (.fork (.fork (.fork (.fork (.leaf 0x2bcb5e3)
      (.leaf 0x2e9d710aecce526db13388f4021fe6fdf6b432094069c645c030016e0a3))
      (.leaf 0x2e212568953ff18f4c7851023d0f900c3)) (.fork (.fork (.leaf 0x540e2ff11b)
      (.leaf 0x528a2e311f88531918b4c47)) (.leaf 0x5d502200c0))) (.fork (.fork (.fork
      (.leaf 0x530d46ea0f) (.leaf 0x26ef12974ab1bd8a2106))
      (.leaf 0x58b26df24e89f44f226712975eb2358c8c5b4fa9ea820e0d505c82bc134091)) (.fork (.fork
      (.leaf 0x8f64762311174893) (.leaf 0xc1)) (.leaf 0x5d36793380))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2205100) (.leaf 0x30f13c892a490e2e11297ed3f551ea8c406503041580a2))
      (.leaf 0x5d5654f255511a7e4f9675b)) (.fork (.fork (.leaf 0x61dde2eedb)
      (.leaf 0x14f2a514e5671d38c88035c988e0a2)) (.leaf 0x357d852b6057e23c11d88a5))) (.fork (.fork
      (.fork (.leaf 0x578d1fe8eb) (.leaf 0x15f3a604db64df24c92549020290127edba558b49c7)) (.leaf
      (words [0x7ca08882dc13608f, 0xb4ccbe63727b9022, 0xa764ad2468ba44a9, 0xc67e1ae1d4b3953c,
      0xf]))) (.fork (.fork (.leaf 0x2e247cb) (.leaf 0x13d266504401a80ac))
      (.leaf 0x10447f9bfa9ad078d)))) (.fork (.fork (.fork (.fork (.leaf 0x57b41aa0b7) (.leaf
      (words [0x81c3df1ea816c08e, 0x906c7163722e110c, 0x459fe4f1a76f3b19, 0x52c97a2f113288dc,
      0xa51ce3271536c9, 0xf574cb87587ebc75, 0x61f30])))
      (.leaf 0x529678d36d92848f5fe8c706333175852b2b50c2720f800b7)) (.fork (.fork
      (.leaf 0x66be54f26b) (.leaf 0x19aecd64dda4a917a63c28593f08c9443832c16c099))
      (.leaf 0x2bdd4a39bbbb218e08f1))) (.fork (.fork (.fork (.leaf 0x3af58cac33)
      (.leaf 0x2c3f4a29b6c4a6200c6f)) (.leaf 0xc22d2b270125489436918f07c8)) (.fork
      (.leaf 0x129c9264909afe9fa) (.leaf 0x92ac4a6200da5))))))

/-- A part of `db8_81`. -/
def db8_81_90 : Bank ℕ :=
  .fork db8_81_88 db8_81_89

/-- A part of `db8_81`. -/
def db8_81_91 : Bank ℕ :=
  .fork db8_81_87 db8_81_90

/-- A part of `db8_81`. -/
def db8_81_92 : Bank ℕ :=
  .fork db8_81_84 db8_81_91

/-- A part of `db8_81`. -/
def db8_81_93 : Bank ℕ :=
  .fork db8_81_77 db8_81_92

/-- A part of `db8_81`. -/
def db8_81_94 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x136099) (.leaf 0x4401ae4c46))
      (.leaf 0x278d3769b636254047aa)) (.fork (.fork (.leaf 0x3b9d91ec35)
      (.leaf 0x161f89944a6202c46)) (.leaf 0x44a5ffada5))) (.fork (.fork (.fork (.leaf 0x5c3c1960c1)
      (.leaf
      (words [0x7b506a032c16c08e, 0x20888640e1f8cf7c, 0xb19906c716372859, 0xbc446dfe4f1a76f3,
      0xa39eb4f4a54b25e8, 0x1876ba65c3abc74]))) (.leaf 0x934490246cc50)) (.fork (.fork
      (.leaf 0x528e6ef36d) (.leaf 0x19aeb8cd8bebdd5ec92a450e026daa64627e413208e))
      (.leaf 0x33494f39e43c6198093b)))) (.fork (.fork (.fork (.fork (.leaf 0x2233115)
      (.leaf 0x4e326ef25492544ce23d1008043ff5b5ca2150ba7c11ea0c1)) (.leaf 0x894830c14a091)) (.fork
      (.fork (.leaf 0x6685e3aee7) (.leaf 0x11788803a793dc8c2)) (.leaf 0x28813f0886))) (.fork (.fork
      (.fork (.leaf 0x58ad28e8ed) (.leaf 0x1755b144e064ab178894c400f900c0))
      (.leaf 0x16289c0c95a25312176436998e0a2d50c1f3cf800b7)) (.fork (.fork
      (.leaf 0x18489364501b787dd) (.leaf 0x19af664035015a0a3))
      (.leaf 0x3f79d64d8662d2808f540a2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1746b9d)
      (.leaf 0x11296d535f016c0a3)) (.leaf 0x1f8cba74a79e3293e)) (.fork (.fork (.leaf 0x45e5bead73)
      (.leaf 0xb874951b48c78)) (.leaf 0x271d38a935492e485129881bf69b0cc704e3030c16e08f))) (.fork
      (.fork (.fork (.leaf 0x53fd0367b7) (.leaf 0xb8d4f5a4d517c8bc446e200c8c63c31414e29c6))
      (.leaf 0xaedc4862049f04768294134091)) (.fork (.fork (.leaf 0x66bec575ef)
      (.leaf 0x495014608f)) (.leaf 0x2830f6875a)))) (.fork (.fork (.fork (.fork (.leaf 0x2be35ed)
      (.leaf 0x226712988f3f69faac514fc830016e0a3)) (.leaf 0x5766703129)) (.fork (.fork
      (.leaf 0x57be27f121) (.leaf 0x2e2b4aea564e5248d17088fc42940a0a2)) (.leaf 0x45c420c08e)))
      (.fork (.fork (.fork (.leaf 0x576d446a19) (.leaf 0x528a6daeb374ab11815a0a2))
      (.leaf 0xa60cdbe279133894b1901aa091)) (.fork (.fork (.leaf 0xa2250c28113e09bf) (.leaf 0x110))
      (.leaf 0x611e4d725e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x11ec8f4) (.leaf
      (words [0xb6056828c13008e, 0x3dc9c74662070f7e, 0xac98f4c4659227e1, 0x2148ea202fd47e53,
      0xaea51cf466ed36c9, 0x14]))) (.leaf 0x37e9b54d5f)) (.fork (.fork (.leaf 0x576d8f6c71)
      (.leaf 0x124d880b1bd3dc099)) (.leaf 0x14ff9c028081860b7))) (.fork (.fork (.fork
      (.leaf 0x199a81f) (.leaf 0x2947377894a7c41820b6))
      (.leaf 0x30f1621aed45c2204c49533a83d0220b7)) (.fork (.fork (.leaf 0x57969734a5)
      (.leaf 0xa574db622cfea)) (.leaf 0x4dda49b239)))) (.fork (.fork (.fork (.fork
      (.leaf 0x26dd36c) (.leaf 0x5c42bb324c899c4a6010fdf6d7316d4089c647623a8f7c7ac3ad84401940c0))
      (.leaf 0xb174f5a2fd052)) (.fork (.fork (.leaf 0x5c66022ffd)
      (.leaf 0x1754b0fcf224a911e88a4406088ffd63d311d01c0c1)) (.leaf 0x9e94e06470a04))) (.fork
      (.fork (.fork (.leaf 0x202aa3b) (.leaf 0xb89cdde4ab12963da330f7c0c0))
      (.leaf 0x923bfbd67e099)) (.fork (.fork (.leaf 0x126a92148e18a48cd)
      (.leaf 0x52da49d24788a3fa1fb67ac)) (.leaf 0x5c464bd254))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3a91d40e9e) (.leaf
      (words [0x8c9462032c1820a3, 0x8a0c284e3a3d519a, 0xb19bf6d7d63c31b9, 0x2344ca2531017ed3,
      0x4fb884f5a4bd2549, 0x30fd7]))) (.leaf 0x576e95ea23)) (.fork (.fork (.leaf 0x401ddb6e95)
      (.leaf 0x587a945133637b1915fa9bd)) (.leaf 0x4f5a4a9236881aca942e099))) (.fork (.fork (.fork
      (.leaf 0x35fd19e8a7) (.leaf 0x9bbc4a542e0b6))
      (.leaf 0xaedd3ce4ad1036c435f590aa67502033415a0a5)) (.fork (.fork (.leaf 0x900467231114c751)
      (.leaf 0x9c04401d64c5b)) (.leaf 0x53ca53b243)))) (.fork (.fork (.fork (.fork
      (.leaf 0x447c16e08f) (.leaf 0x2252fda63227e01800b7)) (.leaf 0x53d5982a69)) (.fork (.fork
      (.leaf 0x4f2e53f23b) (.leaf 0x9b63fa5fbceb2)) (.leaf 0x2e7d288890))) (.fork (.fork (.fork
      (.leaf 0x22e6b99) (.leaf 0x175492aa21c180099))
      (.leaf 0x61dae954a49e34e5e6df13d89ac4a622cff27f03ad1ae6c5c47503541720a3)) (.fork
      (.leaf 0x2e996209e445c2088b95) (.leaf 0x4e527152368853f7d8b47b0))))))

/-- A part of `db8_81`. -/
def db8_81_95 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf6e7b5) (.leaf 0x14a39b6288542e9f0))
      (.leaf 0x33495eea6136fd46c7de)) (.fork (.fork (.leaf 0x49a591ac51) (.leaf
      (words [0x9c647a23a901c78c, 0x850a20506a7e13e8, 0x619ad0c6562d311d, 0xef3c69e30e9e6fc3,
      0x3288b442e200ffc7, 0x329c928c5f62811, 0x7ebb34baa5b528a7, 0x1878c2358])))
      (.leaf 0x14bc9c54e0e6ef2428b7c4fa253119886c021f96dab6232718186090))) (.fork (.fork (.fork
      (.leaf 0x22e4f1a751) (.leaf 0x14609f4)) (.leaf 0xb10d3ce94a0b9)) (.fork (.fork
      (.leaf 0x610e72b38d) (.leaf 0x32f98c89c6)) (.leaf 0x33495eea60b6fd46c7de)))) (.fork (.fork
      (.fork (.fork (.leaf 0x2477239) (.leaf 0xb87578a2030066b9b1b94429f1)) (.leaf 0x576d4467cb))
      (.fork (.fork (.leaf 0x4dbdfd6fe1) (.leaf 0x53ca945100)) (.leaf 0x320945a9c6))) (.fork (.fork
      (.fork (.leaf 0x2e4d4ce9bd) (.leaf
      (words [0xa664dea50420e0a2, 0x2f11708b74059b78, 0x9a248d23a91c45ea, 0xf64f26729381937c,
      0x1eb8c58aac515eea, 0x7e2bf0d7]))) (.leaf 0x30f14f492345c2206fff53382dc13008f)) (.fork (.fork
      (.leaf 0xa34506280938c889) (.leaf 0x136c)) (.leaf 0x4f25e32eb2))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x199acc9)
      (.leaf 0x2ea1715af2d78abb1500952c92a23efda6beb2f94549f8083832c182099))
      (.leaf 0x3fc9d8cc6e50b23a8f7c0b9)) (.fork (.fork (.leaf 0x5c65b72da5)
      (.leaf 0x1750aecd289fe6ec86c631901800b7))
      (.leaf 0x2e9d4bc9c8c91e27d129881bfb96549c7084830c16e0a5))) (.fork (.fork (.fork
      (.leaf 0x7e2503280f) (.leaf 0x15e3a51ce026ef25592645e1ff8fdb7593691ad2c7850b830016c08f))
      (.leaf 0xb14576dfe8ec863da860f800b7)) (.fork (.fork (.leaf 0x6686e9f71b)
      (.leaf 0x5d562020cb)) (.leaf 0x4f4e2f710a)))) (.fork (.fork (.fork (.fork (.leaf 0x2ead754)
      (.leaf 0x2ea9712af344a5fb4c474fc23141800b7)) (.leaf 0x4e566dac5b)) (.fork (.fork
      (.leaf 0x669e2eb141) (.leaf 0x171aa564e0622d1017e5b2318cac4759228d94409c7065030015a08f))
      (.leaf 0xc78637316988caf2))) (.fork (.fork (.fork (.leaf 0x30d5612af5)
      (.leaf 0xaf14e026dac83637316d454a21065830415a0a2)) (.leaf
      (words [0xa2e504a7c4f7c0b9, 0xd8cdb16d235a98dc, 0x4d6253120880bfc9, 0x3b5d2a94738c9c54,
      0xc]))) (.fork (.fork (.leaf 0x295d4a49b74459fd4b3b) (.leaf 0x1132))
      (.leaf 0xa60cdb415a0a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x51828b9458a2a) (.leaf 0x4f5a4a92368802ca942e099)) (.leaf 0x2c555da9263b1d4308ec))
      (.fork (.fork (.leaf 0x3a5dad6d61) (.leaf 0x497e4ab24c89944058b48cc))
      (.leaf 0x578ebb14bc9c8ce0a495238824c029fe6a22502280816e0a5))) (.fork (.fork (.fork
      (.leaf 0x22827e1) (.leaf 0x52ce9594a29bbc91a26512988fc405b4cc514e3a3d41820a3))
      (.leaf 0xc3b578a96ca2a)) (.fork (.fork (.leaf 0x5c3ebc75d9)
      (.leaf 0x170f9c64e026ef238510a71d27c8f4466a21c16c0ad)) (.leaf 0x36ed6c6afc)))) (.fork (.fork
      (.fork (.fork (.leaf 0x29634ad) (.leaf 0xcd95d5670117a8a0c4a622b10b63c23202200a3))
      (.leaf 0x5cf2c9937c892)) (.fork (.fork (.leaf 0x4dbe22f10d)
      (.leaf 0x4e066db24191c45c223eee4759a8d014408e)) (.leaf 0x5d3501c7cb))) (.fork (.fork (.fork
      (.leaf 0x49ad46e9fb) (.leaf 0x4dde2520c0)) (.leaf 0x587e946a17)) (.fork (.fork
      (.leaf 0x33494f49e43c6198093b) (.leaf
      (words [0x78c088030414608e, 0xd78eb26463190f90, 0x8ea46d10b809bf6d, 0x37c9aa49924a91e4,
      0x2a073809]))) (.leaf 0x314164eaf2))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fe8ff2)
      (.leaf 0xcd76206eab74e9c54a964a917a899c4a5fb4c645b325101820a3)) (.leaf 0xb89d7a272100c))
      (.fork (.fork (.leaf 0x5295d92ebf) (.leaf
      (words [0x8cc40e1f8c194099, 0x88eba257eabcd458, 0xb79b78dbb6dc3235, 0xc7497e4a31788993,
      0x46c2157babd94ba9, 0x30958]))) (.leaf 0x162aaecc93142e8ec))) (.fork (.fork (.fork
      (.leaf 0x44cd1fe8c3) (.leaf 0x1751b885c3abd14b3829b6b9460904))
      (.leaf 0x1878ba6d7667012368b83fd1b48c70533a85d41e8113e002dc15e0a3)) (.fork (.fork
      (.leaf 0x9c848f1b187ab) (.leaf 0x4e066d9255)) (.leaf 0x61e420c0ca)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4e041820a3) (.leaf 0x2be55ee9bbcdb2214fcb75935cd88e9f0))
      (.leaf 0x61e2c3d4f39b6c5c22dd1148854409af8c485339efcf6e111083830c17209b)) (.fork (.fork
      (.leaf 0x5c464c3257) (.leaf 0xbaacdda4a911f827a8854080b7)) (.leaf 0x5289d92ebc))) (.fork
      (.fork (.fork (.leaf 0x669572ab63) (.leaf 0x5d564aaa21))
      (.leaf 0xb10bfd1d90c7050c28351d80b7)) (.fork (.leaf 0x33118e8c29) (.leaf 0xaecc4a223cfca))))))

/-- A part of `db8_81`. -/
def db8_81_96 : Bank ℕ :=
  .fork db8_81_94 db8_81_95

/-- A part of `db8_81`. -/
def db8_81_97 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x226111) (.leaf 0x174fa793af101e7b4))
      (.leaf 0xba852c9b567ce)) (.fork (.fork (.leaf 0x44cd906c47) (.leaf 0x22528f5))
      (.leaf 0x2279114885440df96c46))) (.fork (.fork (.fork (.leaf 0x61fc2220cd)
      (.leaf 0x279b29c94d493a48efdb)) (.leaf 0xaedcde41720a3)) (.fork (.fork (.leaf 0x57b672b377)
      (.leaf
      (words [0x8c23e5844016c08e, 0xad0b3f4f823d119a, 0x4ca018ecc6be35cd, 0x59ce326ed36c91c4,
      0x15e8a]))) (.leaf 0x5c6e27f128)))) (.fork (.fork (.fork (.fork (.leaf 0x228713f)
      (.leaf 0xaec528a48717a894c47a202c6f628231014408e)) (.leaf 0x9c1c47c1820b7)) (.fork (.fork
      (.leaf 0x44f6022fcb) (.leaf 0xbaa58bac59500a514dde4ab17e7f7b321744a0d4fc9d681aa098))
      (.leaf 0x27e1198886))) (.fork (.fork (.fork (.leaf 0x3342941) (.leaf 0x29833949bbc4a5fde0c0))
      (.leaf 0x167cb06507a71cf6a785)) (.fork (.fork (.leaf 0x31012a48bc37d1990819)
      (.leaf 0x14f29b626f512280f3df832c13208e)) (.leaf 0x66beea971b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x18eac71) (.leaf
      (words [0xc285ae2cf91900a3, 0xfb4ec86b4319588e, 0x8da2531148803ff1, 0xbbc97e4a924291c4,
      0x5c6abdd5d99]))) (.leaf 0x3f31d40d7462427c1188091)) (.fork (.fork (.leaf 0x4e55b72d87)
      (.leaf 0x31bc1aa0b6)) (.leaf 0x138392bc92a48f13f894a71c1860b7))) (.fork (.fork (.fork
      (.leaf 0x30867dd) (.leaf 0x1377899c4a5d66c6462db14142e0b6)) (.leaf 0x14f3881a99c1820ad))
      (.fork (.fork (.leaf 0x612ee3f715) (.leaf 0xa5952b24a12465ccace564ca0c))
      (.leaf 0x620d4e0a2d)))) (.fork (.fork (.fork (.fork (.leaf 0x2e2b70f) (.leaf
      (words [0xca06002dc14408f, 0x1fc8b844304441aa, 0x8d5454a175012719, 0x4131fd8b4c28595a,
      0x40885414db5ed686, 0x2126a934494648d2, 0x2e9d5eeaf252c27]))) (.leaf 0x1713af24e32269008))
      (.fork (.fork (.leaf 0x611627b133) (.leaf
      (words [0xa024e39ea81820a2, 0xd90d866b9316946c, 0x8e2214fe87ef3b95, 0xb6c9be49924a91e4,
      0x29453779]))) (.leaf 0x31052a58bd37d999481f))) (.fork (.fork (.fork (.leaf 0x610d46aa31)
      (.leaf 0x2e1d10b880b631ae4d69641b11c16e08e)) (.leaf
      (words [0x7b106182e415e0a3, 0x8cec484a024f91d4, 0xb19b4cda46ba31b9, 0xbbc91a46f16e894b,
      0x5c429673c69]))) (.fork (.fork (.leaf 0x3b31d48b07) (.leaf 0x446a230ec674a31e98b6c47))
      (.leaf 0x587a9447be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27d13e09ee)
      (.leaf 0x14ff9c028081800b7)) (.leaf 0x22f11288803a953dc8c2)) (.fork (.fork
      (.leaf 0x610d91ec83) (.leaf 0x49358dea16))
      (.leaf 0x58b271d38a9c0ca8248f1298213f518dcc5c50127181860a3))) (.fork (.fork (.fork
      (.leaf 0x3c5d01e783) (.leaf 0x14a29bbcdb0f687b0))
      (.leaf 0xaf757b249924a91e36f1b74b625ab2cfd656af2)) (.fork (.fork (.leaf 0x61169834b7)
      (.leaf 0x2bb111e)) (.leaf 0x3b31d48b06)))) (.fork (.fork (.fork (.fork (.leaf 0x27973c7)
      (.leaf 0x5c42c3d24a899c47a010fdf6d7316d4089c63df1eb016e0a3)) (.leaf 0xba84f2e2e9048)) (.fork
      (.fork (.leaf 0x48e621b103) (.leaf 0xa574e064a924191c440541a9c6)) (.leaf 0x5d52549254)))
      (.fork (.fork (.fork (.leaf 0x450d4769f5) (.leaf 0x9bbc9562520c0)) (.leaf 0xa60cdbc1aa0b7))
      (.fork (.fork (.leaf 0xb8f52c98fc8f5)
      (.leaf 0x3359715a574e062fb13c880414dff8c51595a331184886)) (.leaf 0x610e72938b))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x78e3c69e30f16) (.leaf 0x49522651297ed2cac1820a3))
      (.leaf 0x12088c8)) (.fork (.fork (.leaf 0x45c5e32ea1) (.leaf 0x3acd8dec64))
      (.leaf 0x52c2715247894c40c15a0a3))) (.fork (.fork (.fork (.leaf 0x3fd51da8bb)
      (.leaf 0x4dde2520b6)) (.leaf 0x2dc15a0a3)) (.fork (.fork (.leaf 0x2d71654767)
      (.leaf 0x4e066d808e)) (.leaf 0x4401af8d72)))) (.fork (.fork (.fork (.fork
      (.leaf 0x492c16e099) (.leaf 0x11297ed31953f00c0)) (.leaf 0x30c136091)) (.fork (.fork
      (.leaf 0x53f654b241) (.leaf 0x5d52944ecc)) (.leaf 0x52e5dbaebc))) (.fork (.fork (.fork
      (.leaf 0x540d746b3f) (.leaf 0xa514dd8f7c7b0))
      (.leaf 0x2c5d5e8af1576670713c6dc3329918a34482a33cfc00d506102e415e099)) (.fork
      (.leaf 0x2ead62a9e945ea09cba3) (.leaf 0xbaaca964a8945))))))

/-- A part of `db8_81`. -/
def db8_81_98 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1112887)
      (.leaf 0x1714b874e024d525e92a4909852af3)) (.leaf 0x81a3e51e14eb8752)) (.fork (.fork
      (.leaf 0x4f1d97ec5b) (.leaf 0x92fc4ca202d7d)) (.leaf 0x91bb16d4069c9))) (.fork (.fork (.fork
      (.leaf 0x2864f8275d) (.leaf 0x296d26a92f48e226511688a440588c9c7))
      (.leaf 0x5d3ebb312a881369d8dec494f72308f800b7)) (.fork (.fork (.leaf 0x621e7ab38f)
      (.leaf 0x2c534fd)) (.leaf 0x4f4d4e0a05)))) (.fork (.fork (.fork (.fork (.leaf 0x24c325f)
      (.leaf 0x2e1d5e29bbc9522f5132894c47a2030067feb11942e0b7)) (.leaf 0x49ba48d23c)) (.fork (.fork
      (.leaf 0x52f601afef) (.leaf 0xa79528a4aafcb)) (.leaf 0x5d524a8a20))) (.fork (.fork (.fork
      (.leaf 0x320d4569c7) (.leaf 0x13d39ca4dde2520c0)) (.leaf 0xb10d3d6946811)) (.fork (.fork
      (.leaf 0x10127f53f81d2c8b9) (.leaf 0x13c792348e2217101664a8a942e9f84f722e01960ac))
      (.leaf 0x669501c7df))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b4eda5) (.leaf
      (words [0x11f7efbf693e09c6, 0x4992368bd45ba267, 0xe026ef36c94d4952, 0x8858aabc94b89c54,
      0xb]))) (.leaf 0x82737d9994b9e5392519034111)) (.fork (.fork (.leaf 0x3342dbb) (.leaf
      (words [0x8183d59d901aa0b7, 0x850b2457926f5198, 0xa79bf0da66b9b1bd, 0x514a92278fef76d3,
      0x54b8c58b2be34fca, 0x17]))) (.leaf 0x894c40418608f))) (.fork (.fork (.fork
      (.leaf 0x2bf514a891) (.leaf 0x92f32098a2a2d)) (.leaf 0x125689536998f47c9)) (.fork (.fork
      (.leaf 0x66a70fb84b) (.leaf 0x1755)) (.leaf 0x52e6265117)))) (.fork (.fork (.fork (.fork
      (.leaf 0x334b9a3) (.leaf 0x22851407ef3af5b48d886b9357d88ec29)) (.leaf 0x4f1e6ef36d)) (.fork
      (.fork (.leaf 0x7e2e2f7171)
      (.leaf 0x61dae9974aaf4528a72138a9c04dde2f11007ef3f2d8b4c47516032815a0a2))
      (.leaf 0x44018a0c46))) (.fork (.fork (.fork (.leaf 0x36e56c2afd)
      (.leaf 0x58a6c3f17d533251110e7bf)) (.leaf 0x2e235d9a51c4d6252ff56b4b1e01aa0b9)) (.fork (.fork
      (.leaf 0x2e355ee9cb44fa024b61) (.leaf 0x124c))
      (.leaf 0x2bb34ae88f445142ca024f71f2818008f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x15fcafc) (.leaf 0x92a27e11ea8cc)) (.leaf 0x1884b893b7545c902)) (.fork (.fork
      (.leaf 0x3ffdb4ed6b) (.leaf 0x5d42bc55d9a5b4e326ed36c88fc4598b6a16083832c1820a3))
      (.leaf 0xaecd2c271536f923c4a622cc6662382bc14608f))) (.fork (.fork (.fork (.leaf 0x4e54fba7ab)
      (.leaf 0x1377894b5c81820b6))
      (.leaf 0x1878b10d2c27213819bcc9524a124c925491a2e112889031e10227c8)) (.fork (.fork
      (.leaf 0x61e6c435e5) (.leaf
      (words [0xaf351b27e520481c, 0x906c325d12e616ac, 0x6fdb78d7c6663329, 0xa03b95bf0df66fab,
      0x6c92f49022f917a8, 0x6d4aea564f4e54b2, 0x6ac515eea7f53069, 0x866bb08d755b8f5c, 0xcd])))
      (.leaf 0x404ddc8e94)))) (.fork (.fork (.fork (.fork (.leaf 0xa8154029fd4fc)
      (.leaf 0x1132894bf6822008f)) (.leaf 0x162aaed49314308ec)) (.fork (.fork (.leaf 0x52be257117)
      (.leaf 0x528a26511e88a4401fe69ee)) (.leaf 0x5c441940c0))) (.fork (.fork (.fork
      (.leaf 0x4f254d2a05) (.leaf 0x14b888b31958a29c7))
      (.leaf 0x5c6270129c934495e499236899c40db78c8d62928e945a9c7)) (.fork (.fork
      (.leaf 0x7c83df1ea8f18765) (.leaf 0xa2)) (.leaf 0x4f2420c0a2))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x208f045) (.leaf 0x2267129880bf55f949f94f7231118408e))
      (.leaf 0xb8d52ba704c7a)) (.fork (.fork (.leaf 0x2e26ee1) (.leaf 0x31bd88e0b7))
      (.leaf 0x528a23d117))) (.fork (.fork (.fork (.leaf 0x4a9d28e8cf)
      (.leaf 0x335d9acc43e11b0895e4af14f5a2f51787edb3391e28c5))
      (.leaf 0x30f14a4881a99d41e7bf06a82dc15e0a5)) (.fork (.fork (.leaf 0xaf449418e87bf)
      (.leaf 0x2e355ee9b644f9fbec5a)) (.leaf 0x332d73eaf2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x53041aa0ad) (.leaf 0x6fa3691af88a4)) (.leaf
      (words [0x93e3e41d6c22209b, 0x460a164fd27d53dc, 0x7e1af8c75628299d, 0x2145e22e913c895b,
      0xc89e34e0a5392559, 0x5d4ac9eb4f527a13, 0x42e1d62ab1457a29, 0x5c]))) (.fork (.fork
      (.leaf 0x620e54f261) (.leaf 0x5d566ed2546d2b119442098)) (.leaf 0x32096b2af2))) (.fork (.fork
      (.fork (.leaf 0x36bd906c29) (.leaf 0x44a58f4c7851027c1188110)) (.leaf 0x7faa3c117678f))
      (.fork (.leaf 0x116e88f4451ae69ee) (.leaf 0x187ac3a587e79b38e9c64dde48d23d88f31b820c0b7))))))

/-- A part of `db8_81`. -/
def db8_81_99 : Bank ℕ :=
  .fork db8_81_97 db8_81_98

/-- A part of `db8_81`. -/
def db8_81_100 : Bank ℕ :=
  .fork db8_81_96 db8_81_99

/-- A part of `db8_81`. -/
def db8_81_101 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1860c1) (.leaf 0x11008064029f96c46))
      (.leaf 0x5d3a960da5)) (.fork (.fork (.leaf 0x442d8b6c47) (.leaf 0x26db129))
      (.leaf 0x52c271938a923c4fa25310d7f7a80938e0c1))) (.fork (.fork (.fork (.leaf 0x610c1ae0cb)
      (.leaf 0xa51cdde253101623a8841820b6)) (.leaf 0x61e29e74a58b84405afec485341d7416e091)) (.fork
      (.fork (.leaf 0x53ce78f36d)
      (.leaf 0x495248d1327f93f7dd98d7266531e58e0b3f53823d02200cb05b028c13208e))
      (.leaf 0xa36506a81138e887)))) (.fork (.fork (.fork (.fork (.leaf 0x2257129)
      (.leaf 0x528a7a538c9c5495248517a894c479fe6fda6d731c18a2a2047aa2e01940c1))
      (.leaf 0x447c1860a5)) (.fork (.fork (.leaf 0x4455fd2fcb) (.leaf 0x13777f93f78f6078c))
      (.leaf 0x47aa3b11888b9))) (.fork (.fork (.fork (.leaf 0x61dd2768ff)
      (.leaf 0x53069613cc9ca4dde252fea4fc1f24180098)) (.leaf
      (words [0x8113d61d9414a08f, 0x6ccb585abac99612, 0x585982cbe633ae61, 0xbc4dba534f1d75eb,
      0x15ec9]))) (.fork (.fork (.leaf 0x308d26a89f36e991c7e3) (.leaf 0x1847646b2096ccb59))
      (.leaf 0x3f5daf8d68))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x18a6c51)
      (.leaf 0x2715247894bf696560a3)) (.leaf 0x61a30a95e89c8)) (.fork (.fork (.leaf 0x49a5b72d7d)
      (.leaf
      (words [0x9c608802d8144098, 0xb78da563c319567e, 0x5dfd4fcb77237ed, 0xbe44ca237101824c,
      0x809b6495249d2368, 0xaf6528a7ad3]))) (.leaf
      (words [0xd866242cac1800b7, 0x25311e885440db70, 0xe5671524a923c8da, 0x8c58a2bdd5d8a584,
      0xb])))) (.fork (.fork (.fork (.leaf 0x2e267cf) (.leaf 0x528a4aac6562db14188ea16))
      (.leaf 0x2c515dba56528a4a110b7fa3b21982c70595a99d442a0c5011f001820b7)) (.fork (.fork
      (.leaf 0x7e1ec5f621) (.leaf 0x2e954aea564e326ed36d92545ba23d11663c22e4f900b7))
      (.leaf 0x5879e32ec9)))) (.fork (.fork (.fork (.fork (.leaf 0x2c5b629)
      (.leaf 0x15d8a5849522531007ed3f2818008e))
      (.leaf 0x13819bb4db2241116881b1ed8b6c516249ea8146091)) (.fork (.fork (.leaf 0x5c6e27f12b)
      (.leaf 0x3b9591ab61)) (.leaf 0x92fc4ce200c83))) (.fork (.fork (.fork (.leaf 0x5c3d456a21)
      (.leaf 0x33453cd9ca4a6a4d72509273f6db74db8)) (.leaf
      (words [0xc5206683001720a3, 0x2671298854401d7a, 0xf1a72f36f8b744f2, 0x2153069714aea524,
      0xc]))) (.fork (.fork (.leaf 0xda46c335c9ad0afd) (.leaf 0x1f89)) (.leaf 0x66be9ff4c0))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x128293b) (.leaf 0x22791148854401f96c46))
      (.leaf 0x104e7ff3f59d2e8ba)) (.fork (.fork (.leaf 0x5c3d906c79) (.leaf
      (words [0xa17088832c16e0ad, 0xfe6fcb76431bd440, 0x4ca22d114885c405, 0x4d497a4ab24d91c4,
      0xaca514f2278d3819, 0x30f34]))) (.leaf 0x297938a9c0491e27d1297f72ca938c0c0))) (.fork (.fork
      (.fork (.leaf 0x3accf56783) (.leaf
      (words [0x7b53d602b414608e, 0x8b6b3a506a81138c, 0x429fd4fdf6c6b1b9, 0xc8cdb247b17488fc,
      0x27913c69]))) (.leaf
      (words [0xc105c82bc14609b, 0x41890240e2044f68, 0x5f1906c7a63c28b1, 0xb8448222d1148813,
      0x21aed52b271517a8, 0xc3c61dae1d6]))) (.fork (.fork (.leaf 0x5c569774b1)
      (.leaf 0x447dffa0c0)) (.leaf 0x57618f6c71)))) (.fork (.fork (.fork (.fork (.leaf 0x271f38b)
      (.leaf 0xaec52c24a91298804021ff8c465101f20180099)) (.leaf 0x14aea524dba22cfea)) (.fork (.fork
      (.leaf 0x61f609300d) (.leaf 0xaecd3ca944fcb)) (.leaf 0x44a1b4ed72))) (.fork (.fork (.fork
      (.leaf 0x447d42e9ef) (.leaf 0x26ef255894b6ad8f60c0)) (.leaf 0xb10a86501e7c1)) (.fork (.fork
      (.leaf 0x2bd94a29bb3b198dc8ed) (.leaf 0xb89bf79d64dae6b4b2098b4b94501203cf1a0a2))
      (.leaf 0x36f420c0d5))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3b31d90ec6)
      (.leaf 0x2ea174eb0f57601820b6)) (.leaf 0xf9c7b0)) (.fork (.fork (.leaf 0x4455d7ae9f) (.leaf
      (words [0xafc3da1eb01aa0c0, 0xb78d8863d319167e, 0xdb64a313c885bf2d, 0x5bce5271f38c9c0c,
      0x2bdd5eca]))) (.leaf 0xa5e529671d38a9b7c95e499120886c405ffafcd4e3a31415a091))) (.fork (.fork
      (.fork (.leaf 0x1dc2903) (.leaf 0x14a39bbc4a62280b6)) (.leaf 0x51a28314049c6)) (.fork (.fork
      (.leaf 0xa2a4fc27b938c75d) (.leaf 0x26d8a20)) (.leaf 0x445dfd6fca)))) (.fork (.fork (.fork
      (.fork (.leaf 0x45bc20e08f)
      (.leaf 0x295d36c92fc47a200fdf7ed3f2d8f6c6562db1454089ee4e3030016c08f))
      (.leaf 0x61e30ed4a48b845ba202ff36383121852a0f3df82bc146091)) (.fork (.fork
      (.leaf 0x52b64ab241) (.leaf 0xa514dd9d8e08f)) (.leaf 0x30a15f8af2))) (.fork (.fork (.fork
      (.leaf 0x49bd6ceb2b) (.leaf
      (words [0x94445c9ec02200cb, 0x670a7051528313f0, 0x6bd990c646142d65, 0x80bb79d64e9e6dc3,
      0xa39e84e424991298, 0x1877aec54069f94]))) (.leaf
      (words [0xa2d4621f8cf7c0b9, 0xf9aecd76331b986a, 0x4ce25512088b3fc9, 0x2a48e246d17a8a14,
      0xb8a56d28e78d2689, 0x3161faf2576e9834, 0xcd161dee]))) (.fork (.leaf 0x162c9ea45f20a0b9d)
      (.leaf 0x2e21255894b6998f47ca))))))

/-- A part of `db8_81`. -/
def db8_81_102 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xfc67dd) (.leaf 0x2252c6e632316d88e9ef))
      (.leaf 0x3f11628a7e37ed4e0818)) (.fork (.fork (.leaf 0x4ddd8dec5b)
      (.leaf 0xc23610abe35e8af203541960b7)) (.leaf 0x2bb3242894bfb94069c906182bc146091))) (.fork
      (.fork (.fork (.leaf 0x2515032751) (.leaf
      (words [0xc50614ae89648a2a, 0xb78db96c6b32d8b6, 0x4ce236f197723b79, 0xbd45e22df14089f4,
      0x9a934497a4a323d8, 0x753d19e34db25392, 0xbabd95e7af253069, 0x2610ae2170eb17d7, 0x19aec2])))
      (.leaf 0x7643ad1d40e96)) (.fork (.fork (.leaf 0x61f679738f) (.leaf 0x26ef36d))
      (.leaf 0x5102218f927bf)))) (.fork (.fork (.fork (.fork (.leaf 0x249f24b)
      (.leaf 0x9e949522f51297ed03281820a2)) (.leaf 0xc435c4d460904)) (.fork (.fork
      (.leaf 0x4f1e086fdf) (.leaf 0x5d529e54a29c0c95647104c638b1958b4c47)) (.leaf 0x369d1e88a4)))
      (.fork (.fork (.fork (.leaf 0x316d4069c7) (.leaf
      (words [0x111083035418008f, 0x8f0a2040d1eb4f1a, 0x42a200ffc7edbaf1, 0x2a493a2f514388f4,
      0xaca514f5a7a13949, 0xcd757629814]))) (.leaf 0x11038064029f96c49)) (.fork (.fork
      (.leaf 0x2d9967c893) (.leaf 0x1254)) (.leaf 0x61ee722d8c))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x1ae8d72) (.leaf
      (words [0xc29502240816c0a3, 0xb78d88641b1b98b6, 0xf7ddc8edc7633acd, 0x1d44ce08d00d7f93,
      0x76b8852e294736c9, 0x30f58]))) (.leaf 0x8093b99b74c8e5b128d8fbc0d5)) (.fork (.fork
      (.leaf 0x611db76db1) (.leaf 0x92ab6951ea8cc))
      (.leaf 0x295d38a91b44a623f119881bf69b48d863d61ea816e0a3))) (.fork (.fork (.fork
      (.leaf 0x28651da889) (.leaf 0xc5b628311d42c9c6)) (.leaf 0xcd75c6a4d4a36)) (.fork (.fork
      (.leaf 0x7e1eeaf74b) (.leaf 0x2eab61f)) (.leaf 0x4db2487239)))) (.fork (.fork (.fork (.fork
      (.leaf 0x30f7879) (.leaf 0xb8844a6010fd7623030016e0a2)) (.leaf 0x587ebb738188fc435fe69f0))
      (.fork (.fork (.leaf 0x66c62fb141) (.leaf 0x528a71d38c9bbc4ca200c47)) (.leaf 0x3fc8f7c78c)))
      (.fork (.fork (.fork (.leaf 0x32fd726af3) (.leaf 0x4dde252a21)) (.leaf 0xc3c4a722e0cc0))
      (.fork (.fork (.leaf 0x2e1d5e29c544ca00cb59) (.leaf 0x8c8)) (.leaf 0x1878c3b61d271ed8c))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1476a37)
      (.leaf 0x44a5fb4fca6d3b691b0c8c3)) (.leaf 0x2c555da9263b354308ec)) (.fork (.fork
      (.leaf 0x3b9db76d61) (.leaf 0x495623f101637b16816c08e))
      (.leaf 0x296138a925491e27f129881a81538c0c3))) (.fork (.fork (.fork (.leaf 0x24de7e1)
      (.leaf 0x57629594a29c04db24a91298854401fd4c4747aa31016c08e)) (.leaf 0x2bb74a3880bf8415e0a3))
      (.fork (.fork (.leaf 0x6116bdb5e3) (.leaf 0x1718aec4dde4a8fe87643a55b54a70502a3d11d4110))
      (.leaf 0x5d512888f4)))) (.fork (.fork (.fork (.fork (.leaf 0x297b4b7)
      (.leaf 0x11297e5030016e08f)) (.leaf 0x13958a145022160a3)) (.fork (.fork (.leaf 0x4e5e27f10d)
      (.leaf 0x24a124c925447a2020c0)) (.leaf 0xa7f52ba484a0d))) (.fork (.fork (.fork
      (.leaf 0x4de5432a05) (.leaf 0x2729377894c401d40d88))
      (.leaf 0x52ca79b10d8803fbdaead6959f8304146091)) (.fork (.fork (.leaf 0x33494f49e43c61980941)
      (.leaf 0x4405f940a3)) (.leaf 0x57be9814a2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x201b00b) (.leaf 0x24a9237894bf698c894446684401820a3)) (.leaf 0x5d5e4ae8f7)) (.fork
      (.fork (.leaf 0x5795dbaec9) (.leaf 0x161e759b5c98de0b7)) (.leaf 0x5760f967be))) (.fork (.fork
      (.fork (.leaf 0x49351da8cf) (.leaf 0x9bbcdb24ab132894b33d4420c0)) (.leaf 0x4de6242ff5))
      (.fork (.fork (.leaf 0x14b692044518c87b5) (.leaf 0x136c92abf59ae60b6))
      (.leaf 0x45ed2888c5)))) (.fork (.fork (.fork (.fork (.leaf 0x4f442220a3)
      (.leaf 0xa5144a5fb40b6)) (.leaf 0x30f14f3a5245c2204d7c624299cf7e0b9)) (.fork (.fork
      (.leaf 0x61164d325f) (.leaf 0x15038bd45e2236ff2772bb19d2ab9e5b12cfd42c94445ca070f7c0b6))
      (.leaf 0x3f59afac5159327e519a099))) (.fork (.fork (.fork (.leaf 0x358586ac2b)
      (.leaf 0xaec4db2252c7b)) (.leaf 0x4de66de0a5)) (.fork (.leaf 0xf187643af9ac2784)
      (.leaf 0x9bb3fc816e0a2))))))

/-- A part of `db8_81`. -/
def db8_81_103 : Bank ℕ :=
  .fork db8_81_101 db8_81_102

/-- A part of `db8_81`. -/
def db8_81_104 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf0a783) (.leaf 0xb0f285901e7be))
      (.leaf 0x33495eea6136e546c7de)) (.fork (.fork (.leaf 0x48e58bac53)
      (.leaf 0x9b6bf79e30d86662b16940493a40704181a80a2))
      (.leaf 0x171aaf757666ef36f8a044fa252fdf638311d4109c6))) (.fork (.fork (.fork
      (.leaf 0x7e1c226107) (.leaf 0x491e2f512988a442a202fca62327b81820a3))
      (.leaf 0x2bb34a49bccdb62e110b880bfa9aeac475061d6c1720af)) (.fork (.fork (.leaf 0x5c6672b381)
      (.leaf
      (words [0xd6863823d11847ac, 0xdbce956fd37e1b5e, 0x32010ffd7f93f59, 0xf452ce72137792f4,
      0x61f2e2170ea]))) (.leaf 0x49ad918c50)))) (.fork (.fork (.fork (.fork (.leaf 0x8bf45f22f5178)
      (.leaf 0x52b294536c9234035fd4fe8)) (.leaf 0x47f23311848a4)) (.fork (.fork
      (.leaf 0x492dfe6fd5) (.leaf 0xaf253ca94524c88fc401d3c8c2)) (.leaf 0x49511e88cc))) (.fork
      (.fork (.fork (.leaf 0x2bcd38e9bd) (.leaf 0x53f695d25563db191440a0d))
      (.leaf 0xc3c5c4e9e92468b8440dffeb2b53382dc13008f)) (.fork (.fork
      (.leaf 0x31052a68bd37d999481f) (.leaf 0x26d808e)) (.leaf 0x5ac2c995faaf3))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x191ec8d) (.leaf 0x92a3ff5fae8cc))
      (.leaf 0x3f79d64d8662d2808f540a5)) (.fork (.fork (.leaf 0x2a06df9) (.leaf 0x31bd8c89c7))
      (.leaf 0x29654b09c5493248f23889f44a5d92ebd6de319d890b3e51b1e3c1800a5))) (.fork (.fork (.fork
      (.leaf 0x310a81f) (.leaf 0x26ef133894b6b8f5a0b6)) (.leaf 0x899c025f96d73)) (.fork (.fork
      (.leaf 0x6206eab70f) (.leaf 0xbaac4c98f00b7)) (.leaf 0x58ae9ff4a2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2e3f71b) (.leaf 0x11297ed3f541800b7)) (.leaf 0xaedcde6253121)) (.fork (.fork
      (.leaf 0x61fe2fb135) (.leaf 0x15f3a514db623ed7262d311d38e0a2)) (.leaf 0x45c608afca))) (.fork
      (.fork (.fork (.leaf 0x66b54e2a35) (.leaf 0x660ae615e49c6))
      (.leaf 0x5d2a9eb4a39e345b9feaa17)) (.fork (.fork (.leaf 0x24ad24c91c4409facb27)
      (.leaf 0x18b6b2b)) (.leaf 0x1878ba6d7667012368b83fcdb48c70533a85d41880e3df82dc1580a3))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1412a03)
      (.leaf 0x9bbcdb225311e88a319188e9c6)) (.leaf 0x9eb48f1d6aa08)) (.fork (.fork
      (.leaf 0x668598ac8d) (.leaf 0x137692ac932202a1750227e138c0b7)) (.leaf
      (words [0xd506182e014a099, 0x984c7f59527b9392, 0x42a20704480bbfcd, 0x574dde48513e894c,
      0x5c7ae315eea])))) (.fork (.fork (.fork (.leaf 0x3ff4f9278d)
      (.leaf 0x13909c744ca25310a880bf281820a3)) (.leaf
      (words [0x7bf3d61d6c15e0a3, 0x67ea16504a809390, 0xb19d6ac8f641b125, 0x8c445a202fdf773b,
      0xe5aedd28e7151708, 0x1878c3b61d2bd95]))) (.fork (.fork (.leaf 0x66869eb4c1)
      (.leaf 0x4ddc16e0a2)) (.leaf 0x57611e88ed)))) (.fork (.fork (.fork (.fork (.leaf 0x27af3d1)
      (.leaf 0x92a3ff1faada7)) (.leaf 0x9b7c45a218fdf7e6b11c146091)) (.fork (.fork
      (.leaf 0x498626b103) (.leaf 0x14f2a58528a4a8cca66431e942c110)) (.leaf 0x5d354cca20))) (.fork
      (.fork (.fork (.leaf 0x490d41e9fb) (.leaf 0x4dde4bf1296b931b919a0c0))
      (.leaf 0x136f8b744fa279134894bfa9d68c6562e030c1720af)) (.fork (.fork
      (.leaf 0x308d4b89c63b71908901) (.leaf 0x139488b3f298f0c5a)) (.leaf 0x611e72938d))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1faefd5) (.leaf 0x24a917a894bf69f949f0466a2e019608e))
      (.leaf 0x1f98ea06ba31213e08c4)) (.fork (.fork (.leaf 0x4dddd8eeb3)
      (.leaf 0x161f4071eaceb40a2)) (.leaf 0x138a923c4a6204b2a4e3030415a0a3))) (.fork (.fork (.fork
      (.leaf 0x413d28e8bb) (.leaf 0xb885c3a97b4b38062cfd460904))
      (.leaf 0x5d329e9170890c40d8dea6750b82dc15e0a3)) (.fork (.fork (.leaf 0x10087eb3f31ad478d)
      (.leaf 0x52ca6ed36c8bc446e214fea7593a7967e0ad)) (.leaf 0x57941940b6)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4a6c20e099) (.leaf 0x894bf698ca0c0)) (.leaf 0x4e5e7152368853f7d8ba7b0))
      (.fork (.fork (.leaf 0x57ce4db24f) (.leaf 0x8223fcdfd478d)) (.leaf 0xdba6c4357d8528a5)))
      (.fork (.fork (.fork (.leaf 0x611d6c6b59)
      (.leaf 0x19aec3bd8bac3f5f1aec52b294525592144a5dcada46282d613f27aa)) (.leaf 0xc24dc76e2170e))
      (.fork (.leaf 0x25011e08a7) (.leaf 0x7e2ae9929c78d3c614ce93c))))))

/-- A part of `db8_81`. -/
def db8_81_105 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x118a8c3)
      (.leaf 0x2e3914080a4041dc8dbf64628d0fb80d4)) (.leaf 0xcc863c31418669c6)) (.fork (.fork
      (.leaf 0x52e590ac67) (.leaf 0x493623d114880b1bc194098)) (.leaf 0x174cb104f222e1044))) (.fork
      (.fork (.fork (.leaf 0x2c24f0a767) (.leaf 0x15f177236f1852af3))
      (.leaf 0x13767fa31c18dca6750ba83cf800b7)) (.fork (.fork (.leaf 0x7e2e7a73c9)
      (.leaf 0x270110a)) (.leaf 0x58ae2f711e)))) (.fork (.fork (.fork (.fork (.leaf 0x253b29b)
      (.leaf 0x1255894bf6988e110)) (.leaf 0x57666ef11f)) (.fork (.fork (.leaf 0x5796012ff5)
      (.leaf 0x58ba7ad2a57eb37e9bf0d686652e896ac94447a233518488740e1f2cf7e75a))
      (.leaf 0x82737d9994b9e538a515034111))) (.fork (.fork (.fork (.leaf 0x1b7aa3b) (.leaf
      (words [0x8ec06a030016e08f, 0x8e0c6e63228d93f0, 0xfcdd92dbc6d5b1e1, 0x52491a46d17f8803,
      0xadb89d87a72b3779, 0x19]))) (.leaf 0x410de2e80f)) (.fork (.fork (.leaf 0x8a14469d488c3)
      (.leaf 0x272afde6c32808f540a2)) (.leaf 0x620e54925e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1b7edbb) (.leaf 0x30fd7549eb45e22651297ed3b198e2c6e538a8c538e944088832c1820a3))
      (.leaf 0xedd61aad71612af3)) (.fork (.fork (.leaf 0x3f2dd3ee95) (.leaf
      (words [0x76408884181aa099, 0x738945476a331030, 0xc69bf0c6f63230a5, 0xa75c4a79b2a49203,
      0x1876b]))) (.leaf 0x13d2923c4a6098cc8595271c22610706182e415e099))) (.fork (.fork (.fork
      (.leaf 0x2e7d28e893) (.leaf 0x1377894b1ed42e0b6)) (.leaf 0x1878aedd3ce2e11036b9a99c15a0a5))
      (.fork (.fork (.leaf 0x7e1f10387d) (.leaf 0x19aca564f42701236628288141a9f9))
      (.leaf 0x587a53b24d)))) (.fork (.fork (.fork (.fork (.leaf 0x3f1bf8b)
      (.leaf 0x1713a514f1a71725091ebfcdfdcfda6d73621906c64482a3b016e0a2)) (.leaf 0x930c40d8a6c47))
      (.fork (.fork (.leaf 0x4de649b239) (.leaf 0xa51316988e0a2)) (.leaf 0x6d33621ae6d69))) (.fork
      (.fork (.fork (.leaf 0x3c5d726b07) (.leaf 0x171baf652ba94738188b3ac9d3e0a3))
      (.leaf 0x4dde2791298813b19d66d74637319d42c9f008382e415e0a3)) (.fork (.fork
      (.leaf 0x2e315ec9ca44f2020b67) (.leaf 0x7b1)) (.leaf 0x19ad66503541580a2)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x167eb39) (.leaf 0x1ff8fd56fb35f5ae4b3e))
      (.leaf 0x19acb8c49a1dcea34)) (.fork (.fork (.leaf 0x442db0ed73) (.leaf 0x92ac47a202c6f))
      (.leaf 0x113f88fc4341860b7))) (.fork (.fork (.fork (.leaf 0x5294f827b7)
      (.leaf 0x2959377899c4a588c0b6)) (.leaf 0x7f0bad5d2ad89)) (.fork (.fork (.leaf 0x621ec5b5e7)
      (.leaf 0x1755b16d8aabdd3809bb4db24a911f7efbaf1d66c5b62328591e20a3)) (.leaf 0x3ff0f9678c))))
      (.fork (.fork (.fork (.fork (.leaf 0x2bb75d9) (.leaf 0x2bb34ad9bb491a0a6fdf501a7181580a3))
      (.leaf 0x58ae9f94a59b64956495178894c4862291037fabf518dcc5351023b0f820c3)) (.fork (.fork
      (.leaf 0x540e2fb119) (.leaf 0xa603af191ac64)) (.leaf 0x4950180098))) (.fork (.fork (.fork
      (.leaf 0x52e545aa0f) (.leaf 0x9cacdde48d12974ab1bd8a2106)) (.leaf
      (words [0x7aa08382e415e099, 0x8a4b3f4f823dd1d4, 0xfc9facebd632316d, 0x2749322dd120881b,
      0xfe9c04dde6df2579, 0x3162cb1557a2bc54, 0x2e]))) (.fork (.fork (.leaf 0x23c1190891)
      (.leaf 0x110b)) (.leaf 0x7e2e54929d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x20a704f)
      (.leaf 0x61e2e314b89e44e327013779b6c9524952468b844ce23d1007f9bf6938c8f5))
      (.leaf 0x88f82e414a091)) (.fork (.fork (.leaf 0x610ddcaee1)
      (.leaf 0x53ca9453959c74e326ef11e88035c988e0a2)) (.leaf 0x2e995d9a5736954427ca))) (.fork
      (.fork (.fork (.leaf 0x57651ea8eb) (.leaf 0x57b66ee0b7)) (.leaf 0x4a964aa8cd)) (.fork (.fork
      (.leaf 0x2e1d25489436918f07cb) (.leaf 0x9b6314415808e)) (.leaf 0x3f79b12d68)))) (.fork (.fork
      (.fork (.fork (.leaf 0x578c1960b7) (.leaf 0xba8528e26512988b1f2c1820b6))
      (.leaf 0x402200ca2f)) (.fork (.fork (.leaf 0x66b654b269) (.leaf
      (words [0x9c746482d814608e, 0x99ccc562db11942c, 0x4f9fe4dfb6dc35a1, 0xf74f5a72b17a8bc4,
      0x66bb35971aa]))) (.leaf 0x202cdbe5b328e8fc40d4))) (.fork (.fork (.fork (.leaf 0x3acd8b6c33)
      (.leaf
      (words [0x8c44431f80f7c7aa, 0x470a3651a285d1ea, 0x635ad2cc5646b0a1, 0x8e3c69d78e946de3,
      0x2988dc052024fea7, 0xad26a93449322851, 0x7ae395eeaf653027, 0x19b2ba85c])))
      (.leaf 0x278d3959c74dda6d9247885bfbc146099)) (.fork (.leaf 0x950494248cd7d)
      (.leaf 0x18789c6cdda6d8a2c))))))

/-- A part of `db8_81`. -/
def db8_81_106 : Bank ℕ :=
  .fork db8_81_104 db8_81_105

/-- A part of `db8_81`. -/
def db8_81_107 : Bank ℕ :=
  .fork db8_81_103 db8_81_106

/-- A part of `db8_81`. -/
def db8_81_108 : Bank ℕ :=
  .fork db8_81_100 db8_81_107

/-- A part of `db8_81`. -/
def db8_81_109 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x15e0ad)
      (.leaf 0xba752ca4a12468b9414db1ab2b)) (.leaf 0x27913789b736354087ac)) (.fork (.fork
      (.leaf 0x20a2ccf) (.leaf 0x528a6db129)) (.leaf 0x491dfdeb3f))) (.fork (.fork (.fork
      (.leaf 0x5d2c20e0c1) (.leaf 0x335d9acbaad8aa2f51788a1c46e0a504e82637e8fc6110)) (.leaf
      (words [0x7c03d504241820b7, 0x8a0c48614a9a1430, 0xfd1b78daf6c33305, 0x514db65392368863,
      0x530e9594a5a]))) (.fork (.fork (.leaf 0x52de71736d) (.leaf 0x17559bb49518f0a21))
      (.leaf 0x45c627adbd)))) (.fork (.fork (.fork (.fork (.leaf 0x2237119)
      (.leaf 0x58aebcb4aea51490a23c9c6)) (.leaf 0x4e453e875d)) (.fork (.fork (.leaf 0x4405faafcb)
      (.leaf 0x5d329453c8899447a2291007f9ba793dc8c2)) (.leaf 0x40252028b8))) (.fork (.fork (.fork
      (.leaf 0x5d5528a8f5) (.leaf 0xa60d2c2729377894bfa0f900c0))
      (.leaf 0x5c42c514ac9c64db64ad13488f3f2dd42db163831b98cec2950c1f00f6a0b7)) (.fork (.fork
      (.leaf 0x18489364501b787df) (.leaf 0xa60cdb1ae608e)) (.leaf 0x5c4671b380))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x186ac33) (.leaf
      (words [0x9c747502b414608e, 0x2670087efbb198dc, 0xe2a70124c925490a, 0x88587ebb14bca5d4,
      0xb]))) (.leaf 0x1f8eba84a81e3a940)) (.fork (.fork (.leaf 0x4955b4ad7d) (.leaf 0x447e202c6f))
      (.leaf 0x271523688536198b47b0))) (.fork (.fork (.fork (.leaf 0x587d01e7bf) (.leaf
      (words [0xa7151728594088ea, 0xb0cc82632b1698a0, 0x97e4ab2519234429, 0x514f4a7a13959bbc,
      0x42baa57babd15e4a, 0x308d8])))
      (.leaf 0x1878aedd29679536d92545c2204c5d624a99d41e8113e0042416e0a5)) (.fork (.fork
      (.leaf 0x66c6c5b5f3) (.leaf 0x495016e08f)) (.leaf 0x587a08aff2)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2c4161e) (.leaf 0x44a623cfda7ea830016e0a3)) (.leaf 0x6fb3699afc8a6)) (.fork
      (.fork (.leaf 0x58ae2f7121) (.leaf 0x19a2a604e566ef36d7ef3b95b7ec5a614ad9946878d))
      (.leaf 0x48e4144098))) (.fork (.fork (.fork (.leaf 0x587d4cea17)
      (.leaf 0x13779b6c8e223d1017593621ae6c6e62882dc15a08e)) (.leaf
      (words [0xc2b50202e4146099, 0xffeec675a32158b8, 0x8da26712a886c401, 0x524e026f136f9264,
      0xb885c3abc95daa]))) (.fork (.fork (.leaf 0x31f98e8af3) (.leaf 0x1237))
      (.leaf 0x611ddc8edd)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x120a8ff)
      (.leaf 0x66bae354c0a5c44599189c7)) (.leaf 0x104c7fe3f51d2a8b8)) (.fork (.fork
      (.leaf 0x5885982c71) (.leaf 0x2c5924d880b1bd3dc08e)) (.leaf 0x19a588f27b815c0a4))) (.fork
      (.fork (.fork (.leaf 0x1bf281f) (.leaf 0x2947377894ba781820b6)) (.leaf
      (words [0xd7c510a40902209b, 0x46d1708904409ffa, 0xa964d5256926490a, 0x8cd88672138a9bcc,
      0x1878b]))) (.fork (.fork (.leaf 0x58869eb4a5) (.leaf 0x2c3ea17)) (.leaf 0x4025b5c901))))
      (.fork (.fork (.fork (.fork (.leaf 0x2705380) (.leaf
      (words [0x7ac088030016e0a3, 0x8b6a044e323b0f7c, 0x479fbefda6d73329, 0xa75c42bb324c899c,
      0xb]))) (.leaf 0x8263ff1fa88b8)) (.fork (.fork (.leaf 0x5d5609affd)
      (.leaf 0xaecd2ba4a917188f44522027ca)) (.leaf 0x5c45b5cda7))) (.fork (.fork (.fork
      (.leaf 0x442d4069ef) (.leaf 0x17509e645d2090b98)) (.leaf 0xcd653f27a0cc8)) (.fork (.fork
      (.leaf 0x937491a4788cf) (.leaf 0x4405fe60a2)) (.leaf 0x61e653b25e))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1d68eb2)
      (.leaf 0xc3f4f5a2651297ed3b19b4cc71518a88538e94447aa3101820a3)) (.leaf 0x14a39bcbb1dd6a0ad))
      (.fork (.fork (.leaf 0x410de2ee95) (.leaf 0xc3ddd3ee2170e)) (.leaf 0x2c5ec7e))) (.fork (.fork
      (.fork (.leaf 0x36c52028a7) (.leaf 0x2965377894c46dfd00b6))
      (.leaf 0x30f15dba79c95a2e11036d3299c15a0a5)) (.fork (.fork (.leaf 0x2411190753)
      (.leaf 0x9c0cdb1faca20)) (.leaf 0x53ca79336c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44cc19608f) (.leaf 0x44a5fb4c7b632a7e138e0c0)) (.leaf 0x61e30ed6218b845b98e2811))
      (.fork (.fork (.leaf 0x4f4654b237) (.leaf 0x44018f2c46)) (.leaf 0x2c18f04764))) (.fork (.fork
      (.fork (.leaf 0x490d676b27) (.leaf 0x2bb117a894bac988c9f9)) (.leaf 0xcd753fa7a4cca)) (.fork
      (.leaf 0x2e9561e9e345ba084b99) (.leaf 0x9b6445a216fdf7e5311c14608e))))))

/-- A part of `db8_81`. -/
def db8_81_110 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf9e7c9) (.leaf 0x2e215e4899c429f96d89))
      (.leaf 0x3f11628a7e37dd4e0818)) (.fork (.fork (.leaf 0x4a95992c51) (.leaf
      (words [0x9f440e03541940ad, 0xb4ac5a623b0a1744, 0x401dcadf46de36e1, 0x28c91a2f1116885c,
      0xd09ca4e0654926a9, 0x1883b17d7babd93]))) (.leaf 0x8a14469d488c8))) (.fork (.fork (.fork
      (.leaf 0x23d4f92751) (.leaf
      (words [0xa044811f80f9e0a3, 0xb10c8362db141852, 0x4a5fbeedc6de36e1, 0xe8cdb24dd26891d4,
      0xa4c2257ba9834b89, 0x66cb35d9]))) (.leaf 0x3fcdd8e7bf)) (.fork (.fork (.leaf 0x61de78f38b)
      (.leaf 0x16e0ad)) (.leaf 0x19a678d363598493b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x248f241) (.leaf 0x899bf69f94c47)) (.leaf 0x7fea3d51767c9)) (.fork (.fork
      (.leaf 0x4e0dffefe1) (.leaf 0x14f2a56528a6d92557f9316d88e08f)) (.leaf 0x10427f93fa1ad078c)))
      (.fork (.fork (.fork (.leaf 0x311d3de9c7) (.leaf
      (words [0x7ac3ad028813208f, 0x42ea044fca5111d4, 0x401fb6dbc595a999, 0x1d48e22f11708a04,
      0xec9ca4e066ef23c9, 0x5c6ebdd5]))) (.leaf 0x52954327c1)) (.fork (.fork
      (.leaf 0xb6259d2c215e8891) (.leaf 0x2e1d5e29c544c9ae4d69)) (.leaf 0x279ad8c))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1ac0d5e) (.leaf
      (words [0xcb060828c13208e, 0x8b69f14e3a335192, 0xa7db54d886beb20d, 0xbc44cdfbefda7643,
      0x5e92a492a48d23a8, 0x1715b8857627152]))) (.leaf 0x8043b71b60c845ac28b12000cb)) (.fork (.fork
      (.leaf 0x5d55beada5) (.leaf 0xb0f53ce960f1a75eb1bd8c8c5a579288127488740ca03cf560d5))
      (.leaf 0xa584e2a48f129881830016e0a5))) (.fork (.fork (.fork (.leaf 0x26fd126889)
      (.leaf 0xa514dde252c5b628311d42c0b6))
      (.leaf 0x1f8cfc3576e9e74ac9eb4f4a78d23d8ba333d8dca67088030015a0a5)) (.fork (.fork
      (.leaf 0x66a6e9f71d) (.leaf 0x5d56c3ec5b)) (.leaf 0x4f4d996c5a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x187cc3d61e30ed874) (.leaf 0x175492aa7e4f927bf)) (.leaf 0x894b1ed88e9ef))
      (.fork (.fork (.leaf 0x669e2e7143) (.leaf 0xa51316988e9c7)) (.leaf 0x27913779b6b6354087ac)))
      (.fork (.fork (.fork (.leaf 0x320d6aeaf3) (.leaf 0x5c6294538092649098b4c50623288416e098))
      (.leaf 0xb8853066df13c894b1914080d5)) (.fork (.fork (.leaf 0x2e1d5e29c544ca00cb57)
      (.leaf 0x15e5)) (.leaf 0xba845d2090d8c)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1462a2f) (.leaf 0x1875)) (.leaf 0x2c555da9263b254308ec)) (.fork (.fork
      (.leaf 0x3ad5b12d61) (.leaf 0x92ac4058dea17)) (.leaf 0x2bb726a92ac91e253103502a724186099)))
      (.fork (.fork (.fork (.leaf 0x22fa81f) (.leaf
      (words [0x93e49d232510e7b5, 0x23eff253327d138e, 0x2b294536c926491a, 0x895c3ac3f5d8a59d,
      0xb]))) (.leaf 0x63c31b98b4c46)) (.fork (.fork (.leaf 0x5d2ec3f5d9)
      (.leaf 0xb87cdde4a924e510a3d110e110)) (.leaf 0x413dbeed68)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29674b1) (.leaf 0x44ce2531017eaa7e518408e)) (.leaf 0x1f8ab1553f94e481f)) (.fork
      (.fork (.leaf 0x4e0e25710d) (.leaf 0x92ac9324711327eb3f2dd409f0)) (.leaf 0x94e49324849f9)))
      (.fork (.fork (.fork (.leaf 0x4a9d4e69fb)
      (.leaf 0x2bb14a29c04dde4a924a899c47a2291007ef3f6df94ec6750b6181820a2))
      (.leaf 0x5d32e957189b7c4f226712988a3f81d68c6562e2864f7e7ac06082e4146091)) (.fork (.fork
      (.leaf 0x33494f49e43c6198093d)
      (.leaf 0x174aa60d2be70117478d3b85d8cc7f5d12cad41a9c74661ef816c0a3)) (.leaf 0x3ac98b4c32)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x806402a011006)
      (.leaf 0xc3d587e79b38e9c64dde48d23d88f31b820c0b7)) (.leaf 0x26fd11275d)) (.fork (.fork
      (.leaf 0x530ddceebf) (.leaf 0x44c98de7be)) (.leaf 0x61fdbf6dae))) (.fork (.fork (.fork
      (.leaf 0x45d52828c9) (.leaf 0x31012a48bc37d199081c))
      (.leaf 0x61e2e9b36f8b8447a206fef624a99d440a16507a044f907ac3ad82dc15e0a3)) (.fork (.fork
      (.leaf 0x9c848f1b187ad) (.leaf 0x26d92557ebb11c16c08f)) (.leaf 0x4e3626510a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4e541aa0a3) (.leaf 0x44a5fb40c0)) (.leaf 0x2dc14608f)) (.fork (.fork
      (.leaf 0x5d3653b257) (.leaf 0x880b1453f29f1))
      (.leaf 0x1754b89cf524ab0508273f51af8c504662294222098))) (.fork (.fork (.fork
      (.leaf 0x7e2573ab93) (.leaf 0x15d89b6c956252eb2)) (.leaf 0x51b28394089c8)) (.fork
      (.leaf 0xf167633af1abe782) (.leaf 0xaec4dd816c0a3))))))

/-- A part of `db8_81`. -/
def db8_81_111 : Bank ℕ :=
  .fork db8_81_109 db8_81_110

/-- A part of `db8_81`. -/
def db8_81_112 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeba75b) (.leaf 0x4dda6d87ad))
      (.leaf 0x1876af152d9b62a2a)) (.fork (.fork (.leaf 0x45bd97ec47)
      (.leaf 0x2e333d39c0c45a2171006fdb6f1b4ad7c623a8d93e80d5))
      (.leaf 0x15029c54de247116f894c46588ea044e3030c15a0a5))) (.fork (.fork (.fork
      (.leaf 0x668420e0d7) (.leaf 0x8093fa9fbee95))
      (.leaf 0xc3c5886bb536c930c5c2202ff56bab1214ce8113ad82e415e0a3)) (.fork (.fork
      (.leaf 0x58a67a3377) (.leaf 0x4e5671937791c442dd92d88638032c16c0ad))
      (.leaf 0xcc063831958529c7)))) (.fork (.fork (.fork (.fork (.leaf 0x22e716f)
      (.leaf 0x45ea25311e880b1bd8a28c4)) (.leaf 0x44ae21afcd)) (.fork (.fork (.leaf 0x48ddfbefd5)
      (.leaf 0x587e94538f9bbc5f2200fe87ef3f2dae4c47533a858eb40c1)) (.leaf 0x2c9d198890))) (.fork
      (.fork (.fork (.leaf 0x7e2528a93b) (.leaf 0x14c19ca4dde2520c0)) (.leaf
      (words [0x11105b829413608f, 0x3dc8fe3f01f28f6a, 0xa96b0b2b533a809, 0x6dbaf5ac2c6e633b,
      0x5692345c2254fde7, 0x714ae9bc4dde6dd2, 0x4ee1d5eca7a52ea9, 0x3359878ba75c]))) (.fork (.fork
      (.leaf 0x31052a68bd37d999481b) (.leaf 0x2c514fc92a37e9b18cca5ae27b938c93e475207d01e75b))
      (.leaf 0x36258b4c28))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x18fec7b)
      (.leaf 0x5d36c5561f9c04dde4a92368bd4139ffada663d285cf940c1))
      (.leaf 0x3f51af8c5059227e119809b)) (.fork (.fork (.leaf 0x4f5dbf6d8d)
      (.leaf 0x1394637b19138e0b7)) (.leaf 0x52c271524789fc4a41800b7))) (.fork (.fork (.fork
      (.leaf 0x30ea80f) (.leaf 0x4dde26712988ab6198b6c5050b2334f580b6)) (.leaf 0x576e242ff5))
      (.fork (.fork (.leaf 0x61eeea3713) (.leaf 0x5d562651176322cfd4180b7)) (.leaf 0x332d4e09c6))))
      (.fork (.fork (.fork (.fork (.leaf 0x2e37719) (.leaf 0x49562671298043f541800a2))
      (.leaf 0x935490a470c52)) (.fork (.fork (.leaf 0x61de2df133)
      (.leaf 0xc43620ac5b5e94a2a4092008f1)) (.leaf 0x3f2918a8b8))) (.fork (.fork (.fork
      (.leaf 0x620d4e6a2d) (.leaf 0x94fc8e246cd8c)) (.leaf 0x2e214c19b7c4f226b129633a8101aa0cd))
      (.fork (.fork (.leaf 0x24a924a91b4401fa8b25) (.leaf 0x899b2356560d5))
      (.leaf 0xaec4dddff80a3)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x13f49f8)
      (.leaf 0x5c424ab1297fe31e94427cf)) (.leaf 0x13d29c148e1d66a04)) (.fork (.fork
      (.leaf 0x61dd97ec83) (.leaf 0x249ac6f)) (.leaf 0xa584e2a7032a0923c4a6084b2a50127181860a3)))
      (.fork (.fork (.fork (.leaf 0x3fa4f6a78d)
      (.leaf 0x335d5d8a59d28a7a53909b6493248d11f88b3fc94e09c74669ed41820b6))
      (.leaf 0xb8958b271f05076eae8945c902)) (.fork (.fork (.leaf 0x61e69eb4b9) (.leaf 0x11e88c5))
      (.leaf 0xb15d761442a16)))) (.fork (.fork (.fork (.fork (.leaf 0x279b3cb)
      (.leaf 0x5d3ac3d5d99264502252fdf7ed316988c9c64a21ef82200b7)) (.leaf 0x13cb5caa03ceca751))
      (.fork (.fork (.leaf 0x4936243103) (.leaf 0x14a29b649522151018043ff5fd4fcb632a83538c7b5))
      (.leaf 0x20a4dfa6672e8903c110))) (.fork (.fork (.fork (.leaf 0x45ed4e69f1)
      (.leaf 0x5d42e994fea7e4e4647517a8bc44a623d11b88a4401afac4751628253f28cd))
      (.leaf 0x1710af2576a95d4ac92348da2dd14189e44d2252fea632b17014608f)) (.fork (.fork
      (.leaf 0x30894b69c53b699048ff) (.leaf 0x111e)) (.leaf 0x66be7a7394))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x1e3af19) (.leaf
      (words [0x94448104401820a3, 0x852b3f510a80938e, 0x14ddb8ec87633191, 0xbec502253114880c,
      0x4eaf14e4271525e8, 0x620eeab7]))) (.leaf 0x14109f4)) (.fork (.fork (.leaf 0x253ef1d)
      (.leaf 0x161e89931bd1987ab)) (.leaf 0x4e2a4851298813fb96549c606082b414609a))) (.fork (.fork
      (.fork (.leaf 0x40252028bb) (.leaf 0xfc45c42e1d62db1453f296711a7edb7e1be8a70))
      (.leaf 0x24ab129881bff18f0a204439f20186099)) (.fork (.fork (.leaf 0xeda74f3579864785)
      (.leaf 0x2bb138192ac405fac08f)) (.leaf 0x53fe549243)))) (.fork (.fork (.fork (.fork
      (.leaf 0x497c196099) (.leaf 0x1132894bf698ca0c0))
      (.leaf 0x2949170880b1218527bf3ad841c158091)) (.fork (.fork (.leaf 0x578e4bf24b)
      (.leaf 0x91cc4058f0c5a)) (.leaf 0x310571092fbb6d458900))) (.fork (.fork (.fork
      (.leaf 0x2e26b5d) (.leaf 0x587a95d4a39b6c459fe6a0d))
      (.leaf 0xaf9c95a499242881410dffac794e4a50127c8cf)) (.fork (.leaf 0x93a475229510c750)
      (.leaf 0x24ab1298803ff18f0a204439f20180099))))))

/-- A part of `db8_81`. -/
def db8_81_113 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x114e8a5)
      (.leaf 0x587a944ff376431911d80b7)) (.leaf 0x2e89654b07)) (.fork (.fork (.leaf 0x528d8dec65)
      (.leaf 0x57666ef255880bf5813008f)) (.leaf 0x9c1c4a621afe1))) (.fork (.fork (.fork
      (.leaf 0x29a502275d) (.leaf 0x335d3909c04db24d524288b320d8cac5b614ad995e49c7))
      (.leaf 0xc3c576a2e1102637b1254cea0f4089f0016e091)) (.fork (.fork (.leaf 0x668679b397)
      (.leaf 0x31e18b4c46)) (.leaf 0x3ff5b4cc7a510a3d4f940c1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x24df269) (.leaf 0x2bb1255894bf69f94c47)) (.leaf 0x7faa3b4f8278d)) (.fork (.fork
      (.leaf 0x540e0a6fef) (.leaf 0x2eab62eb1657641820b6)) (.leaf 0x7e1eea9751))) (.fork (.fork
      (.fork (.leaf 0x32fd4ce9c7) (.leaf 0x9ca4dde2520c0)) (.leaf 0x174fa7abafd01e7b7)) (.fork
      (.fork (.leaf 0x4059fdc8bb) (.leaf 0xba5587a9614ac923c8e22dd101506282128a8c4))
      (.leaf 0x4e52026fde))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1b62daf) (.leaf
      (words [0x107065830416c099, 0x67ea714fc2218f60, 0xfc9fbed7d65f2e61, 0x52c92a265129829b,
      0x86a8052ba72136c9, 0x3f19f]))) (.leaf 0x30cd852af3)) (.fork (.fork (.leaf 0x66bdbeedbb)
      (.leaf 0x33595f19ca31bd850afd57927e420c0c0))
      (.leaf 0xa58495648f1297ea314d656a024e3830c1720ad))) (.fork (.fork (.fork (.leaf 0x2d65202893)
      (.leaf 0x9bbc4ce2520b6)) (.leaf 0x19aebaad3fa7a526a934495e481238881b7e1b10c2b539a83d4109fb))
      (.fork (.fork (.leaf 0x66c710b84b) (.leaf 0x4e066ee0c0)) (.leaf 0x587a9e54a2)))) (.fork
      (.fork (.fork (.fork (.leaf 0x335f9ad) (.leaf
      (words [0x9ee3d61ea814408f, 0xb10c64614a811404, 0x479fbcfda7723af5, 0xa7528a6ef2509234,
      0xb]))) (.leaf 0x15db894c40dffed6b63da3b0f92091)) (.fork (.fork (.leaf 0x7e3e2ff175)
      (.leaf 0x294538188b442dfe6ec763d311d44075b)) (.leaf 0x4db01580a2))) (.fork (.fork (.fork
      (.leaf 0x3b6d6aeb07) (.leaf
      (words [0x9f14de2244f68764, 0xd3ec645332831404, 0x3ce947254894bac9, 0x1757c2bb14fea7e5,
      0x7e2bf11f86b]))) (.leaf
      (words [0xa044751f201720a3, 0xd8ceb46b531b98b8, 0x4d62531017f93f81, 0xe34e2a6df25f89e4,
      0x76ba85d2abb74a39, 0x18]))) (.fork (.fork (.leaf 0x2e355ee9cb44fa024b63) (.leaf 0x14b6))
      (.leaf 0x4e02250c7b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ca964cb24)
      (.leaf 0x8803f55f94d72)) (.leaf 0x31057109303b85458900)) (.fork (.fork (.leaf 0x404db76d6b)
      (.leaf 0x223d10a)) (.leaf 0x296138a9c0492a48f13f894c40d3920c3))) (.fork (.fork (.fork
      (.leaf 0x4f450327ab) (.leaf 0xaecc952496a17))
      (.leaf 0x1878b10d76e6f3170880b1254cea0c408835415e0a5)) (.fork (.fork (.leaf 0x620ec575e5)
      (.leaf 0x61e30ed4b99c74e2a6d8f1d76f3b69d78d8c)) (.leaf 0x44c945a9f1)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2a034ff) (.leaf 0x894bf6822008f)) (.leaf 0x9cacdb415e0a3)) (.fork (.fork
      (.leaf 0x530e27f117) (.leaf 0x14a292ac5c223ceb2632316988e9ee)) (.leaf 0x4e001800a2))) (.fork
      (.fork (.fork (.leaf 0x5295432a0f) (.leaf 0x4dde253100)) (.leaf
      (words [0xc524fa841c1720af, 0x267103646b1b98c8, 0x95e4992368b8c50e, 0x154e026ef29a9344,
      0x2e3162cb]))) (.fork (.fork (.leaf 0x7ca3e01eb0f1c767) (.leaf 0x1101))
      (.leaf 0x7e1c222106))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x209f04d)
      (.leaf 0x138088f830414408e)) (.leaf 0x1757953c9551ea887)) (.fork (.fork (.leaf 0x2ea2f1b)
      (.leaf 0x2c3cc6f)) (.leaf 0x52898e2a16))) (.fork (.fork (.fork (.leaf 0x279693f)
      (.leaf 0x9bbc97a4a92388803fcdfb6a2145c84441800b7)) (.leaf 0x44d6206d75)) (.fork (.fork
      (.leaf 0x2e1d25489436918f07c9) (.leaf 0x136c7703b79d64c29501a7e415808e))
      (.leaf 0x4db18c8c5a)))) (.fork (.fork (.fork (.fork (.leaf 0x53f42220ad) (.leaf
      (words [0x75b088032c1820b6, 0x38e94447f2310f94, 0x1e98f0c5a5b32885, 0x80c119fbedaf6c6b,
      0x468b944fa25311b8, 0xc404db24d52]))) (.leaf 0x533a044f8275d)) (.fork (.fork
      (.leaf 0x669e54326d) (.leaf 0x530272b36c7f93f7dd98c8d)) (.leaf 0x44fc1a808e))) (.fork (.fork
      (.fork (.leaf 0x37d5992c29) (.leaf 0xb0fc5ee252c46)) (.leaf 0x53d541e7b7)) (.fork
      (.leaf 0x11708904459aea9f0) (.leaf 0x298336d7efbac98c8b385061ed01580a3))))))

/-- A part of `db8_81`. -/
def db8_81_114 : Bank ℕ :=
  .fork db8_81_112 db8_81_113

/-- A part of `db8_81`. -/
def db8_81_115 : Bank ℕ :=
  .fork db8_81_111 db8_81_114

/-- A part of `db8_81`. -/
def db8_81_116 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ae0d5)
      (.leaf 0xcd54e5270326b88b442e200dfb6de36e1af8c474fa035414408f)) (.leaf 0x5d3a960da7)) (.fork
      (.fork (.leaf 0x447d8dec47) (.leaf 0x44a62029c6))
      (.leaf 0x14b09c64e2a25312088cc43601afef4640304146091))) (.fork (.fork (.fork
      (.leaf 0x61dc20e0cb) (.leaf
      (words [0xd69638311c2200b6, 0x23f1007efb7e1be8, 0xdb24a924e9264902, 0xd757ba9473d29bbc,
      0xc]))) (.leaf 0xc3c53ce2e11026be31214d075d)) (.fork (.fork (.leaf 0x5766703377) (.leaf
      (words [0x8f4461044014608e, 0xb56d7c6b9a8853e0, 0x94248d17f88dbb31, 0x4162030fd5d99bb4,
      0xc]))) (.leaf 0x44fe026fca)))) (.fork (.fork (.fork (.fork (.leaf 0x227f13d) (.leaf
      (words [0x11006582dc14408e, 0x8b4c514f823d5170, 0x459fe6fda7e531c1, 0xc6cdde4a9242894c,
      0x14ae9]))) (.leaf 0x447e216fcb)) (.fork (.fork (.leaf 0x44a5ffafcb)
      (.leaf 0x29e54a29c7c401ae6c47)) (.leaf 0x92aa9c14409f8))) (.fork (.fork (.fork
      (.leaf 0x61fd28a905) (.leaf 0x53067913949bbc92a48d1294fc1f241940c0)) (.leaf
      (words [0x76505b829413608f, 0x64cb064089eb0f1e, 0x2f98dcc6759c2cad, 0x6e3af5d40e956c43,
      0x29881c021f98f1d7, 0xa124692145c22671, 0xf678d38e9bbcdba4, 0xc5d3ae99713af652, 0xc3])))
      (.fork (.fork (.leaf 0x187c95045d198880f) (.leaf 0xa604db1d6608e)) (.leaf 0x5c6e729380)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x18cec65)
      (.leaf 0x9bbcdb248512988f445a228c4706502d815808f)) (.leaf 0x3f29d3cd7262327b918408f)) (.fork
      (.fork (.leaf 0x4e05b4ad87) (.leaf 0x4e066eec6f)) (.leaf 0x4e0a4d526991c04401800a5))) (.fork
      (.fork (.fork (.leaf 0x5d2d01e7c9) (.leaf 0x576695d12988a316d88ea165011f2818008f))
      (.leaf 0x1878a7a45c2204a68)) (.fork (.fork (.leaf 0x611ee37711) (.leaf 0xbaadd2820e0b7))
      (.leaf 0x2e7d4e09bc)))) (.fork (.fork (.fork (.fork (.leaf 0x2c5f62d)
      (.leaf 0xaf2578a7173779b6a8b1454a043d6032816e0a2)) (.leaf 0x199cc7e)) (.fork (.fork
      (.leaf 0x5d5e2f712b) (.leaf
      (words [0xc5a4e39f28f1a0a2, 0xfd0ee576435c997c, 0x8e226511f8854405, 0x60528a72936d91ec,
      0x2e9970ea]))) (.leaf 0x7e1c220107))) (.fork (.fork (.fork (.leaf 0x5d2d4cea21)
      (.leaf 0x13779b6c4a5b1ac51)) (.leaf
      (words [0x7aa06002e414608f, 0x8dcc485011f3cf7c, 0x4aa242fff7643b19, 0x88529270123689ac,
      0xb]))) (.fork (.fork (.leaf 0xda66c435d1ad4aff) (.leaf 0x1fd6fda766bb18f1a0d4))
      (.leaf 0xa5182d81580a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x137c9bc)
      (.leaf 0x4db5fdcfdf501a7181580a3)) (.leaf 0x22f8e9f)) (.fork (.fork (.leaf 0x5d2d97ec79)
      (.leaf 0xba657669453c89e34a7253525e92ac9362e110163784441960b7)) (.leaf
      (words [0xa0d50127e93920c3, 0xfa8cc463731718a2, 0x92a485236894c459, 0xc74e2a7033769504,
      0xb1658a295d3c69])))) (.fork (.fork (.fork (.leaf 0x3b1cf7e783)
      (.leaf 0xb895c3abb14b3a56528a6d924c923447d8c87b5))
      (.leaf 0x298336d7efbad58c8b385061ed015e0a3)) (.fork (.fork (.leaf 0x5d2e9e74ad)
      (.leaf 0x18008e)) (.leaf 0x52be251117)))) (.fork (.fork (.fork (.fork (.leaf 0x272338f)
      (.leaf 0x8803f55f948c5)) (.leaf 0x5c7a964c7e)) (.fork (.fork (.leaf 0x66ce0a7017)
      (.leaf 0x53c94cc80e)) (.leaf 0x31914189c6))) (.fork (.fork (.fork (.leaf 0x44cd4569ef)
      (.leaf 0x26ef255894b6a98b40c0))
      (.leaf 0x2e215e4a564e024952368a144fa2691297e53a79b12c5162327b9192091)) (.fork (.fork
      (.leaf 0x2bdd4a49bc3b218e08f1) (.leaf 0x9233fccf7e0a2)) (.leaf 0x4f36728dbd))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x1dc2edb)
      (.leaf 0x2e9d4a295045022530536de36358e2c474e3a4e81820a3)) (.leaf 0x16b8b2a)) (.fork (.fork
      (.leaf 0x44d5dbaea1) (.leaf 0xa5131bd8c89bd)) (.leaf 0x9c04dde4a9236881aca942e099))) (.fork
      (.fork (.fork (.leaf 0x3f3518a8bb) (.leaf 0x2e995d9a573ff14420c0))
      (.leaf 0x57629e74ae9bbc95e2531037ffb5d54ce7ca3e41ec415a0a5)) (.fork (.fork
      (.leaf 0xb585932bf95e8765) (.leaf 0xaec4e56499132880bfc9faeec66d235c9ad0c5b50b030416c098))
      (.leaf 0x3a85ae4d5e)))) (.fork (.fork (.fork (.fork (.leaf 0x48dc146099)
      (.leaf 0xaf2576695d255894c402010c7a632a3d018008f))
      (.leaf 0x30f161ea5245c22dd10162430a54cea0f3df841c15e091)) (.fork (.fork (.leaf 0x53064d3241)
      (.leaf 0x335d4a29e931e54428b8)) (.leaf 0x8223c61980b94533a4f101e107))) (.fork (.fork (.fork
      (.leaf 0x2796b99) (.leaf
      (words [0x90245ca0702200cb, 0x462a2a50627e1288, 0x20d8c8c2859c29c1, 0x593a79b70daf6643,
      0x4c8bd44a6202ede7, 0xa13909c64a964d12, 0x2bb1502a7e528e7])))
      (.leaf 0x1718b165886bb74c19b7c4f6266fca4f71f04f1a0d5)) (.fork (.leaf 0x162c9ea45f20a0b9f)
      (.leaf 0x7ef3ac9d2ad89))))))

/-- A part of `db8_81`. -/
def db8_81_117 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1036819) (.leaf 0x11297f982d81580a3))
      (.leaf 0x8183e41e0ceb4750)) (.fork (.fork (.leaf 0x4e2d906c5b)
      (.leaf 0x30f174e94e31d016e08f)) (.leaf 0x15d9a5e4e0248f23689f44a5fdca034e49f281860ac)))
      (.fork (.fork (.fork (.leaf 0x2814f5a75d) (.leaf
      (words [0x9c7083830416c099, 0x852b2451628a9408, 0xa7db10cc065f316d, 0x8dc406014ff27efb,
      0x5191d44fa2671298, 0x5f4b7a51cdb25352, 0x5d42c]))) (.leaf 0x1878aecc9862e116f880a04416e08f))
      (.fork (.fork (.leaf 0x62067a338b) (.leaf 0xf7e7b5)) (.leaf 0x442940a9f1)))) (.fork (.fork
      (.fork (.fork (.leaf 0x24a324f) (.leaf 0x24a9133894bf682200c1)) (.leaf 0x299d42e75b)) (.fork
      (.fork (.leaf 0x528dfe6fe9) (.leaf 0x528a6db255632b14142c9ee)) (.leaf 0xdaf64130a16b8af2)))
      (.fork (.fork (.fork (.leaf 0x31bd42e9c7) (.leaf 0xcd8c5ea2f1141))
      (.leaf 0xcd54e5e70526b88b4432206dfb6de36e1afec484fa035414a08f)) (.fork (.fork
      (.leaf 0xdb86c335798508a7) (.leaf 0x491a265119880c029f948c4))
      (.leaf 0x308d26a89f36e991a7dd))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3631b10d86)
      (.leaf 0x4a953f28cd)) (.leaf 0x8223c61980b9453424f1020107)) (.fork (.fork
      (.leaf 0x6205beadaf) (.leaf 0x88036bdafad73))
      (.leaf 0xa574e2a46d12988fc466202d863d61ea816e0a3))) (.fork (.fork (.fork (.leaf 0x299d276887)
      (.leaf 0x58ba7a337792a3f59afaccc66431d58a2a214e30300146099))
      (.leaf 0x2bb74f39b6ca7a539241881b3054cea34510a33415a0a5)) (.fork (.fork (.leaf 0x7e1eeaf751)
      (.leaf 0x5d5695d36d)) (.leaf 0x490d4189f8)))) (.fork (.fork (.fork (.fork (.leaf 0x3107881)
      (.leaf 0x30c9850af2)) (.leaf 0x646b0cd6ccaf3)) (.fork (.fork (.leaf 0x66ce2ff143)
      (.leaf 0x528a6ef10162d311c14408f)) (.leaf 0x3a8588cc32))) (.fork (.fork (.fork
      (.leaf 0x357d60eafd) (.leaf 0x576294512976331194409f1))
      (.leaf 0x58ae9fd4a49e94de209aff576433298e08ea)) (.fork (.fork (.leaf 0xb5b) (.leaf 0xa2b))
      (.leaf 0x174caecd2b94427ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x14e4a70)
      (.leaf 0x174eba552b294738a9c049022531018033b2188e9c7478a3a81820b6))
      (.leaf 0x1884b893b6d45c902)) (.fork (.fork (.leaf 0x3f5dafed6b)
      (.leaf 0x5d42e9571ab0f53fe78d38093548da23f11662db1181580a3))
      (.leaf 0x52c248f13f894c40938c0c3))) (.fork (.fork (.fork (.leaf 0x4de4f827ad)
      (.leaf 0xb1558a254b2546fc35f5998cc863aa88538c8f4))
      (.leaf 0x1878ba6576e947170880b1254cea0f4089efc15e0a3)) (.fork (.fork (.leaf 0x612ebe35e7)
      (.leaf 0x5d566d92547f93ac942c0b6)) (.leaf 0x175492aa3d119a887)))) (.fork (.fork (.fork (.fork
      (.leaf 0x29854c0) (.leaf 0x1886c4162022fb132)) (.leaf 0x4e5dd6ac5d)) (.fork (.fork
      (.leaf 0x4f4e2f710d) (.leaf
      (words [0x80e3c69d6c1aa0b7, 0x88ec3350ba83138e, 0x479fdeec7646b1f9, 0x1d48e22e116f89fc,
      0x51b8752e278d38e9, 0x33597]))) (.leaf 0x4952200098))) (.fork (.fork (.fork
      (.leaf 0x4e3d45ea09) (.leaf 0x9bbc4a6200c47)) (.leaf 0x298536f89e44a58ca0d5)) (.fork (.fork
      (.leaf 0x19b2a814f5999c945) (.leaf 0x880bfa94400a3)) (.leaf 0xedd6192d7160caf3))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x202f013) (.leaf 0x2ea974eaec4951ffada6638b1901820b6))
      (.leaf 0x5765ffa7c9)) (.fork (.fork (.leaf 0x587de2eec7) (.leaf 0xda5637b1181aa0b7))
      (.leaf 0x5796012ff2))) (.fork (.fork (.fork (.leaf 0x49852028cf) (.leaf
      (words [0x8b9443044420c0c0, 0x990a174fc27b91d8, 0x956265129829ba81, 0xe8cdde6db2a492fc,
      0x2c5b4b39]))) (.leaf 0x1878a5c528e49511e88ba83d3de75b)) (.fork (.fork
      (.leaf 0x14b892144598cc7b7) (.leaf 0x9b64955fac0b6)) (.leaf 0x45edbeed72)))) (.fork (.fork
      (.fork (.fork (.leaf 0x52b41820ad) (.leaf 0x2252fda))
      (.leaf 0xbaa5c4ec513d49e849562f0d7c628233022209b)) (.fork (.fork (.leaf 0x61e653b261) (.leaf
      (words [0x8c945ca0702200b6, 0x458a2a50b2809288, 0x1e18e8c5b62828e9, 0x17cdda54b254641b,
      0x308570eb]))) (.leaf 0x5c45904c7b))) (.fork (.fork (.fork (.leaf 0x35fd8a6c2b)
      (.leaf 0x2bb1129)) (.leaf 0x2e3914080a4041dc8dbf64628d0fb80d7)) (.fork (.leaf 0x4121fdcd69)
      (.leaf 0x88fbfc814408e))))))

/-- A part of `db8_81`. -/
def db8_81_118 : Bank ℕ :=
  .fork db8_81_116 db8_81_117

/-- A part of `db8_81`. -/
def db8_81_119 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xf5a7ab) (.leaf 0x44ca20008e))
      (.leaf 0x19a6af836ed4707e0)) (.fork (.fork (.leaf 0x49558f2c51) (.leaf
      (words [0xba251da7d0f180d5, 0xaf8d6862d311d850, 0xf6ddcadfb6de3695, 0x28c45a2171007fe3,
      0xfca604f427032689, 0xcd157babd94])))
      (.leaf 0x61f6c3f4b99e54f1a72338c9b7c5c2010c494e48424186090))) (.fork (.fork (.fork
      (.leaf 0x221ceb6751) (.leaf 0x294736c89944a62151017f93b198dcc464f8830416c099))
      (.leaf 0x2bb7382885c40588ea165021efc16e0a5)) (.fork (.fork (.leaf 0x5d567a3381)
      (.leaf 0x175592a3b318f2a21)) (.leaf 0x4e51918c5a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x22ff17d) (.leaf 0x26ef36d92a490e2f512988f4451f94a2150ba8141960b7))
      (.leaf 0x1757b89cf524ab0508273f51af8c50466229422209b)) (.fork (.fork (.leaf 0x49be02efdb)
      (.leaf 0x1f9408f)) (.leaf 0x74ab5a517278d))) (.fork (.fork (.fork (.leaf 0x2d5d4569bd)
      (.leaf 0x14fca79d2b22dd116506271820e0ac)) (.leaf 0x137663831b94cea175079f0016e0a5)) (.fork
      (.fork (.leaf 0x1f88f60753) (.leaf 0x26d8ff3)) (.leaf 0x7e367aad8c))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x198acc1) (.leaf 0x2e23254894bf696560a3))
      (.leaf 0x3fa1d78c6459c2830f680af)) (.fork (.fork (.leaf 0x2c5adf9)
      (.leaf 0x528a72adaa6c6b1bd8c80d4)) (.leaf
      (words [0x75d084830c16e08f, 0xd6ad88633a71cf6a, 0x4a623d103824c049, 0xb6c92a48f23889f4,
      0xbca52cf2278d3919, 0xba75c4abc74])))) (.fork (.fork (.fork (.leaf 0x66bd0367df)
      (.leaf 0x26ef133894b6b98b40b6)) (.leaf 0x2bb71036232830f807b506182dc15a0a5)) (.fork (.fork
      (.leaf 0x61feeaf713) (.leaf 0xbaac4041960ac)) (.leaf 0x5d527a7380)))) (.fork (.fork (.fork
      (.fork (.leaf 0x2ea374b) (.leaf 0x5d52e251297ed35c81800b7)) (.leaf 0x588694a7c1)) (.fork
      (.fork (.leaf 0x668e2df13d) (.leaf 0x528a6db11f62d311d38e0a2)) (.leaf 0x4e0225110a))) (.fork
      (.fork (.fork (.leaf 0x7e2d4e6a69) (.leaf 0x9b6bacd8b6c32))
      (.leaf 0xcd14f1a2df11f74fb314f827b5)) (.fork (.fork (.leaf 0x29594a29b64451fd0b39)
      (.leaf 0x15e7)) (.leaf 0x2bc73909c74ddc16e0a2)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1430a16) (.leaf 0xa574dda4ab24a92044fa25311e88b4401d409c73e51f20180099))
      (.leaf 0x14fca564901d7ea0c)) (.fork (.fork (.leaf 0x7e1d99ecbf)
      (.leaf 0x4dda4ab101637a85c1960b7)) (.leaf 0x5c424ab12a7ffb1e94427cf))) (.fork (.fork (.fork
      (.leaf 0x410d01e78d) (.leaf 0x29634aea56528a6d9129880a31016c08e)) (.leaf
      (words [0x75b05b82bc146091, 0x2048c24089efcf60, 0x99d45ca214f7271d, 0x633ad5906c5b6232,
      0x14880bfcdf94ee77, 0x554a39c14de62371, 0x5c4ac]))) (.fork (.fork (.leaf 0x66b69fb4c1)
      (.leaf 0x4dde6d8ec7)) (.leaf 0x2ced4189bc)))) (.fork (.fork (.fork (.fork (.leaf 0x29494a2)
      (.leaf 0x1880c3f5d56c59628af3c8e22f510b7ed36218c8a70510285941a9ee))
      (.leaf 0x14c178c3b21d7c7df)) (.fork (.fork (.leaf 0x4a762e3103) (.leaf 0x53ca944c65))
      (.leaf 0x33054cc9c6))) (.fork (.fork (.fork (.leaf 0x495d4469fb) (.leaf 0x13779b644a5d400c0))
      (.leaf 0x4405ae6c47)) (.fork (.fork (.leaf 0x30894b69c53b69904905) (.leaf 0x880bf69f940a3))
      (.leaf 0x48e5b12d7c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x1fc2fdf)
      (.leaf 0x2e2138b899c02016c0a3)) (.leaf 0x2d996c4b60)) (.fork (.fork (.leaf 0x4e55dcaeb3)
      (.leaf 0x1132637a7e0f687ab)) (.leaf 0x5761440a16))) (.fork (.fork (.fork (.leaf 0x447d1d68c3)
      (.leaf 0x620ae2125f76f3b71458900)) (.leaf 0x4e06252c79)) (.fork (.fork (.leaf 0x4031fb478f)
      (.leaf 0x270336c92abf59d640b6)) (.leaf 0x4978194098)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4db415a0a3) (.leaf 0x13d09c54e026ef36c935497a4ab24a8854401fbed7d62db11c20e0ca))
      (.leaf 0x9c0b1ed8b6a03)) (.fork (.fork (.leaf 0x588653b24d)
      (.leaf 0x587a7a53d09bb495247b17188b3fcdfbcfd4510a80814408e)) (.leaf 0x33495eea60b6e546c7de)))
      (.fork (.fork (.fork (.leaf 0x61f5732b5d) (.leaf 0x2e2125f92ac4a5dbcdae6b4a8b02200ca))
      (.leaf 0x530a6de0d5)) (.fork (.leaf 0xb9259c2bfd378764)
      (.leaf 0x29fd4fc8bec46e0a104c7f7a07103078c))))))

/-- A part of `db8_81`. -/
def db8_81_120 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x119e8cd)
      (.leaf 0xaf857ba982db951c28d8fc07de)) (.leaf 0xcca63d314986a9c8)) (.fork (.fork
      (.leaf 0x53d5982c67) (.leaf 0x125f926c4058de9ee))
      (.leaf 0x19a4aecce0248513e894c435fdcc5c595280938c0c0))) (.fork (.fork (.fork
      (.leaf 0x2e4d01e765) (.leaf
      (words [0xa2a502032c146098, 0xad2c8362db0a5458, 0xb79d7adbc6c435f5, 0xbec029fe4fdf7723,
      0x6c92f49524992428, 0xb8757c69713]))) (.leaf 0x61e2bb517088131254cea0f4089f0016e091)) (.fork
      (.fork (.leaf 0x7e367ab3cd) (.leaf 0x2bb313262302b014608f)) (.leaf 0x900466a31114a750))))
      (.fork (.fork (.fork (.fork (.leaf 0x254329d) (.leaf 0x5c42bb124a899c4a623d0087fe316cf7c0ca))
      (.leaf 0x8b8448222c9f0)) (.fork (.fork (.leaf 0x58a609aff3) (.leaf 0x2bb34f2a514db5f96c46))
      (.leaf 0x5762701376))) (.fork (.fork (.fork (.leaf 0x2016a2f)
      (.leaf 0x335d71aa7e3af58ca9c73e49d681a80ad)) (.leaf 0x4de66de7ad)) (.fork (.fork
      (.leaf 0x8a14469d488c5) (.leaf 0x14ae880bf5d42e0a2)) (.leaf 0x620d288901))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1bf6df5) (.leaf
      (words [0x81c3f19ef8f5a0b6, 0x980c6e538a8593f0, 0x451fe4fda78d3b19, 0xb64a9653913288b4,
      0xa5b528e7ad3d29, 0x19aec3d61dae995]))) (.leaf 0x1dc0ea4)) (.fork (.fork (.leaf 0x3fa5d7ae95)
      (.leaf 0x52898dec6451027e13dc0ca)) (.leaf 0xaed4e2a48f12988a3f6d42c9c7462830c14608f))) (.fork
      (.fork (.fork (.leaf 0x35ad1768a7) (.leaf
      (words [0xa0946204441800b6, 0x8e0b3f538a8b142e, 0x149fd0fdf7e5b1e9, 0x99447a2311168804,
      0x8a9bbc95648d1788, 0x5880ba74f4a7193, 0x31]))) (.leaf
      (words [0xa675021f242220ad, 0x2f111e88a440d88e, 0xf2a6d925691c45ea, 0x88576e9fd4f39e84,
      0xb]))) (.fork (.fork (.leaf 0x7e3f3679a9) (.leaf 0x92ac8e6202c5a)) (.leaf 0x587820c0b6))))
      (.fork (.fork (.fork (.fork (.leaf 0x442c14608f) (.leaf
      (words [0x81f40e02dc14408f, 0x3f09ee4a223b119a, 0xfcdfb4d7d6643191, 0x2345ea2f114188f3,
      0x949c8ca924bf24a9, 0x754b8a514f3278d3, 0x56bd15e4af1d3f69, 0xcd65d])))
      (.leaf 0x27913789b736214087ac)) (.fork (.fork (.leaf 0x4e364c3239) (.leaf 0x2944c47))
      (.leaf 0x26f1120886))) (.fork (.fork (.fork (.leaf 0x208eb99) (.leaf 0xeb2632b16c1580a3))
      (.leaf 0x66b6e357189cbc5022551027f03ad1b78db86d5b5fd8b89f03d60354146091)) (.fork
      (.leaf 0x2e996209e445c2088b93) (.leaf 0xaec528a23cd7262382b414408e)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x16ceb61) (.leaf 0x4e2a48f1297ed2cac1580a3))
      (.leaf 0x1f8cba74a79e2e93e)) (.fork (.fork (.leaf 0x44cdb5ed73)
      (.leaf 0x4dda49511f50b02dc13008e)) (.leaf
      (words [0xeb2664b1694040a5, 0x48f10a7ef3b19d7e, 0x2b294b3d69cace2a, 0x1457babd94c3a575,
      0xb])))) (.fork (.fork (.fork (.leaf 0x530cfbe7b7) (.leaf 0x57664a91007ea285c1800a3))
      (.leaf 0xba752ca79525092345ca0a6b2b)) (.fork (.fork (.leaf 0x668ec3f5ed)
      (.leaf 0x175592a3fc942c0b6)) (.leaf 0x30eadae)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2bd35e3) (.leaf 0x1710aecd2b24a924a8a144fa26712988f4021ff8fd56d735cdad28c4))
      (.leaf 0x8033f51f94d68)) (.fork (.fork (.leaf 0x576e257121)
      (.leaf 0x52b29453c89e34e066ed23d91c4405ffaff375936198b4a0c3d5030416e0a2))
      (.leaf 0x88f82d814408e))) (.fork (.fork (.fork (.leaf 0x53d54d2a0f)
      (.leaf 0x1377894ba518dec51)) (.leaf 0x44a623e9ef)) (.fork (.fork (.leaf 0xa2050b28093dc9bd)
      (.leaf 0x1239)) (.leaf 0x49ad46e9f8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x221910a)
      (.leaf 0x187894dc5c13f29c6)) (.leaf 0x44a623efcb)) (.fork (.fork (.leaf 0x61f5e3aee1)
      (.leaf 0x14f2a514e5271d38c9bbc95626711e6beb11c1940a2)) (.leaf 0x174e8b94119b1ab95))) (.fork
      (.fork (.fork (.leaf 0x57a520a8f1)
      (.leaf 0x57c2bd95d8a514e064a924c925442a200ffc7ef3f6dd8cc5a502828813208f)) (.leaf
      (words [0xd505b829413608f, 0x18a8113e51f00222, 0x8c14189f04e3a335, 0x3831b9890b2b533a,
      0xf47e5b699b48c786, 0xad1748b844a9ff8f, 0xce94b3c69bc4dba4, 0x1878b8752]))) (.fork (.fork
      (.leaf 0x2e1d25489436918f07cf) (.leaf 0x17139b635c815808e)) (.leaf 0x63d31c18b6c47)))) (.fork
      (.fork (.fork (.fork (.leaf 0x587c20e0b7) (.leaf
      (words [0x8b844320701820b6, 0x906c716372e616ac, 0xfc9fbef1a76f3b19, 0xbc44ca25311b88b3,
      0x8c9c54db254b25e8, 0x995e3a80528e7213, 0xc3e61eae]))) (.leaf 0x170eaf14e2a265006)) (.fork
      (.fork (.leaf 0x7e1e54b29d)
      (.leaf 0x2ea174e9ca4dda49511f65f316d670a2c50b28093f011006a030416c099))
      (.leaf 0xb6259d2c1d5e6891))) (.fork (.fork (.fork (.leaf 0x3b1d8dec33)
      (.leaf 0x2c3f4a29b6c4a6200c32)) (.leaf
      (words [0xb9056828c136091, 0x3dc9c84662070f7e, 0xad58f4c4659227e1, 0x2148ea202fd47e53,
      0xaea51cf466ed36c9, 0x14]))) (.fork (.leaf 0x278d3769b6361d4047aa)
      (.leaf 0x171388035f5ad0c6e62302dc14408f))))))

/-- A part of `db8_81`. -/
def db8_81_121 : Bank ℕ :=
  .fork db8_81_119 db8_81_120

/-- A part of `db8_81`. -/
def db8_81_122 : Bank ℕ :=
  .fork db8_81_118 db8_81_121

/-- A part of `db8_81`. -/
def db8_81_123 : Bank ℕ :=
  .fork db8_81_115 db8_81_122

/-- A part of `db8_81`. -/
def db8_81_124 : Bank ℕ :=
  .fork db8_81_108 db8_81_123

/-- A part of `db8_81`. -/
def db8_81_125 : Bank ℕ :=
  .fork db8_81_93 db8_81_124

/-- A part of `db8_81`. -/
def db8_81_126 : Bank ℕ :=
  .fork db8_81_62 db8_81_125

/-- The clauses of the refutation of the board 8_81. -/
def db8_81 : Bank ℕ :=
  db8_81_126

end RACatalog.S4N0.RA2997
